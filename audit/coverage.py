"""Inventory check for the original Lean 4.37.1 export. No proof checking here."""
import json
from pathlib import Path
import sys

def require(test, explanation):
    if not test:
        raise ValueError(explanation)

def inspect(path):
    names = {0: ""}
    results = set()
    declarations = set()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms = set()
    with Path(path).open(encoding="utf-8") as f:
        for line in f:
            entry = json.loads(line)
            if "in" in entry:
                index = entry["in"]
                data = entry.get("str", entry.get("num"))
                base = names[data["pre"]]
                suffix = data["str"] if "str" in data else str(data["i"])
                names[index] = (base + "." if base else "") + suffix
            if "axiom" in entry:
                axioms.add(names[entry["axiom"]["name"]])
            for kind in ("thm","def","opaque"):
                if kind in entry:
                    require("value" in entry[kind], "Missing declaration value")
                    declarations.add(names[entry[kind]["name"]])
            if "thm" in entry:
                proof = entry["thm"]
                require("value" in proof, "Missing proof term")
                results.add(names[proof["name"]])
    listing = Path(__file__).with_name("Axioms.lean").read_text(encoding="utf-8")
    targets = {line.split()[2] for line in listing.splitlines() if line.startswith("#print axioms ")}
    require(len(targets) == 1227, "Unexpected number of public results")
    require(targets <= results, "Missing theorems " + str(targets - results))
    require(axioms == allowed, "Unexpected axiom inventory " + str(axioms))
    extras=set(Path(__file__).with_name("Definitions.txt").read_text(encoding="utf-8").split())
    require(extras <= declarations, "Missing definitions " + str(extras - declarations))
    print("Found the",len(extras),"explicitly requested constructions and instances.")
    print("Found all", len(targets), "requested proof terms and only the three permitted axioms.")
    print("This inventory alone does not check the proofs.")

if __name__ == "__main__":
    inspect(sys.argv[1])
