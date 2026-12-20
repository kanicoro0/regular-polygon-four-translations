#!/usr/bin/env python3
"""Recheck the proof terms with nanoda. Run after lake build.

Pass paths to lean4export and nanoda_bin. A third argument, if supplied,
must name a new directory for retaining the export and diagnostics.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import resource
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
THEOREMS = [
    "FourTranslations.Article.classification",
    "FourTranslations.Article.minimum",
    "FourTranslations.Article.possible_iff",
    "FourTranslations.classification",
    "FourTranslations.Vanishes.square_side",
    "FourTranslations.Cert.Example.square_to_hexagon",
    "FourTranslations.Cert.Example.table_unique",
    "FourTranslations.Cert.Example.printed",
]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def altered(original, changed):
    """Give the main theorem the proof of a different proposition.

    The type and every other record are left unchanged. Lean export 3.1
    encodes each hierarchical name as a series of numbered prefixes.
    """
    names = {0: ""}
    donor = "FourTranslations.Article.possible_iff"
    target = THEOREMS[0]
    replacements = 0
    value = None
    with original.open("rb") as inp, changed.open("xb") as out:
        for line in inp:
            if line.startswith(b'{"str":'):
                ob = json.loads(line)
                prefix = names.get(ob["str"]["pre"])
                if prefix is not None:
                    name = (prefix+"." if prefix else "") + ob["str"]["str"]
                    if donor.startswith(name) or target.startswith(name):
                        names[ob["in"]] = name
            elif line.startswith(b'{"thm":'):
                ob = json.loads(line)
                thm = ob["thm"]
                if names.get(thm["name"]) == donor:
                    value = thm["value"]
                if names.get(thm["name"]) == target:
                    if value is None or thm["value"] == value:
                        raise ValueError("expected a different, earlier proof")
                    thm["value"] = value
                    line = (json.dumps(ob, separators=(",", ":"))+"\n").encode()
                    replacements += 1
            out.write(line)
    if replacements != 1:
        raise ValueError("expected exactly one altered proof")


def run(exporter, checker, work):
    export, types = work/"proof.ndjson", work/"types.txt"
    with export.open("xb") as f:
        subprocess.run(["lake", "env", exporter, "FourTranslations", "--", *THEOREMS],
                       cwd=ROOT, stdout=f, check=True)
    digest = hashlib.sha256()
    with export.open("rb") as f:
        for block in iter(lambda: f.read(1048576), b""):
            digest.update(block)
    print("Export SHA-256", digest.hexdigest(), flush=True)
    types.touch()
    config = dict(export_file_path=str(export), use_stdin=False, num_threads=3,
                  stack_size_bytes=536870912, permitted_axioms=AXIOMS,
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  pp_declars=THEOREMS, pp_to_stdout=False, pp_output_path=str(types),
                  print_success_message=True, declar_sep="\n\n",
                  pp_options=dict(all=False, explicit=False, universes=False, notation=True,
                                  proofs=False, indent=2, width=120))

    def check(label, params, rejection=None):
        path = work/(label+".json")
        path.write_text(json.dumps(params, indent=2))
        p = subprocess.run([checker, path], cwd=work, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        (work/(label+".log")).write_text(p.stdout)
        if rejection is None:
            if p.returncode or not re.search(r"Checked [1-9]\d* declarations with no errors", p.stdout):
                raise RuntimeError(p.stdout)
            print(p.stdout.strip(), flush=True)
        else:
            if not p.returncode or rejection not in p.stdout:
                raise RuntimeError("unexpected checker result for "+label+"\n"+p.stdout)
            print("Rejected", label, "as expected", flush=True)

    check("valid", config)
    result = types.read_text()
    for t in THEOREMS:
        if "theorem "+t+" :" not in result:
            raise ValueError("missing reconstructed type for "+t)
    if result != (HERE/"external-types.txt").read_text():
        raise ValueError("reconstructed types differ")
    config.pop("pp_output_path")
    config["pp_declars"] = []
    check("missing-choice", dict(config, permitted_axioms=["propext", "Quot.sound"]),
          'unpermitted axiom "Classical.choice"')
    invalid = work/"invalid.ndjson"
    altered(export, invalid)
    check("altered-proof", dict(config, export_file_path=str(invalid)), "self.def_eq(u, v)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean4export", type=Path)
    parser.add_argument("nanoda_bin", type=Path)
    parser.add_argument("output", nargs="?", type=Path)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    tools = (args.lean4export.resolve(strict=True), args.nanoda_bin.resolve(strict=True))
    if args.output is None:
        with tempfile.TemporaryDirectory() as temp:
            run(*tools, Path(temp).resolve())
    else:
        args.output.mkdir()
        run(*tools, args.output.resolve())


if __name__ == "__main__":
    main()
