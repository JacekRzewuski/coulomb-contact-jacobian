"""Exercise the audit's two rejection paths without changing project sources."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Review the changed audit marker {old!r}")
    return text.replace(old, new)


def reject(text, expected):
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=text.encode("utf-8"),
                          cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = proc.stdout.decode("utf-8", "replace")
    if proc.returncode != 1 or log.count("error:") != 1 or any(s not in log for s in expected):
        raise ValueError(f"Unexpected negative control outcome\n{log[-1800:]}")
    print("Rejected as expected", expected[0])


def main():
    source = (ROOT/"Audit.lean").read_text(encoding="utf-8")
    marker = "/- Check every safe declaration"
    if source.count(marker) != 1:
        raise ValueError("Check the audit boundary")
    header = "import ContactJacobian\nimport Lean.Util.CollectAxioms\n"
    gate = source[source.index(marker):]
    bad = replace_once(gate, "let (_, deps) :=",
                       "roots := roots.push ``Control.untrusted\n  let (_, deps) :=")
    reject(header+"axiom Control.untrusted : True\n"+bad,
           ["Unreviewed axioms", "Control.untrusted"])
    cycle = replace_once(gate, "let generators := #[",
                         "let generators := #[``Photon.Contact.Frozen.Guided.TiedBest.bestEuclid, ")
    reject(header+cycle, ["Generator refers to original contact definitions"])


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as err:
        sys.exit(str(err))
