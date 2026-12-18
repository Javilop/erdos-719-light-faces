"""Recheck the theorem signatures, then require a proof failure in each
altered declaration. These are sensitivity tests, not disproofs of the edits."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
header = """import LightObstruction

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Light
open Small Switches
variable {α : Type*} [DecidableEq α]
variable {k r d : ℕ} {F X B P C H : Family α} {U V A : Finset α}
"""
cases = [
    ("move light hypothesis to another family","LightException","one_light","OneLight k F","OneLight k X"),
    ("cover also the reference","LightException","one_light","Covers (F \\ P) C","Covers F C"),
    ("strict exception budget","LightException","one_light","C.card ≤","C.card <"),
    ("wrong schedule size","LightPlan","erdos_719_light","Lit r","Lit (r+1)"),
    ("wrong simplex order","LightPlan","erdos_719_light","simplices H r","simplices H (r+1)"),
    ("strict decomposition bound","LightPlan","erdos_719_light","D.card ≤","D.card <"),
    ("wrong uniformity","LightPlan","erdos_719_light","H.IsUniform r","H.IsUniform (r+1)"),
    ("allow one extra unit","LightPlan","erdos_719_dark","(simplices H r) 0","(simplices H r) 1"),
    ("wrong forbidden order","LightPlan","erdos_719_dark","n r (r + 1)","n r (r + 2)"),
    ("wrong input for residual","LightException","Deficit.except","Deficit k F d","Deficit k H d"),
    ("ignore additive defect","LightPlan","erdos_719_with_defect","(r+1) + d","(r+1)"),
    ("change subset in obstruction","LightObstruction","obstruction","X ⊆ core A F","X ⊆ core A H")
]


def run(path, change):
    text = header
    regions = []
    for i, (label, module, name, old, new) in enumerate(cases):
        source = (formal / (module + ".lean")).read_text()
        block = source.split("theorem " + name + " ", 1)[1].split("\n\n", 1)[0]
        if block.count(old) != 1:
            raise ValueError(f"{label} changed upstream")
        body = block.replace(old, new) if change else block
        text += f"\ntheorem control_{i} " + body + "\n"
        last = text.count("\n")
        start = last - body.split(":= by\n", 1)[1].count("\n") - 1
        anchor = text.splitlines()[start - 1].rindex("by")
        regions.append((label, (start, anchor), (last + 1, 0)))
    path.write_text(text + "\nend Sauer.Light\n")
    cmd = ["lake", "env", "lean", "-j1", str(path.relative_to(formal))]
    result = sp.run(cmd, cwd=formal, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if not change:
        if result.returncode:
            raise RuntimeError(log)
        print(f"Accepted {len(regions)} unchanged copies.", flush=True)
        return
    if result.returncode != 1 or any(term in log.lower() for term in
            ["unknown module", "unknown identifier", "unexpected token", "unexpected end",
             "invalid field", "maximum recursion", "maximum number of heartbeats", "out of memory"]):
        raise RuntimeError(log)
    errors = [(int(x), int(y)) for x, y in re.findall(r"Negative.lean:(\d+):(\d+): error", log)]
    for label, first, last in regions:
        if not any(first <= x < last for x in errors):
            raise RuntimeError(f"No proof error for {label}.\n{log}")
        print(f"Rejected edit to {label} as expected.", flush=True)
    if any(not any(first <= x < last for _, first, last in regions) for x in errors):
        raise RuntimeError(log)


with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    run(file, False)
    run(file, True)
