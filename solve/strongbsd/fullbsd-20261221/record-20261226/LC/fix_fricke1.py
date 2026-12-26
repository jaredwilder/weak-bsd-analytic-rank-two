"""fix_fricke1.py - repair LC/LCFricke1.lean after the kernel's "Unknown identifier `w_times`" (79:14): the library
lemma is Newform.w_times in Modular/Calibration.lean, stated under `variable [GaloisTheory]`; import that module and
give the theorem the same instance.      usage: python -u LC/fix_fricke1.py"""
import io
import os

P = os.path.join(os.path.dirname(os.path.abspath(__file__)), "LCFricke1.lean")
EDITS = [
    ("import OAI.NumberTheory.Transcendence.Proofs.JointPeriods\n",
     "import OAI.NumberTheory.Transcendence.Proofs.JointPeriods\n"
     "import OAI.NumberTheory.Transcendence.MixedTate.Modular.Calibration\n"),
    ("theorem w_eq_one_or_neg_one [FrickeTheory] (f : Newform)",
     "theorem w_eq_one_or_neg_one [GaloisTheory] [FrickeTheory] (f : Newform)"),
]
s = io.open(P, encoding="utf-8").read()
for old, new in EDITS:
    if s.count(old) != 1:
        raise SystemExit("REFUSED: %r found %d times" % (old[:50], s.count(old)))
    s = s.replace(old, new)
io.open(P, "w", encoding="utf-8", newline="\n").write(s)
print("FIXED LCFricke1.lean")
