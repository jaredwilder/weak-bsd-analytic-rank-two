"""TB11_7: route line 987 through ONE in-file theorem (the Serre different bound, discriminant
form) instead of the invented NumberField.factorization_absNorm_derivative_le, and size the Hermite
exponent by |E[p]| (hdeg) instead of p^4 (no in-file bound |E[p]| <= p^2 exists)."""
from pathlib import Path

SRC = Path(__file__).with_name("TB11_5_fullBSD_Q.lean")
OUT = Path(__file__).with_name("TB11_7_fullBSD_Q.lean")
K = "(hEp.toFinset.card * (1 + hEp.toFinset.card))"

SERRE = '''/-- Serre's different bound in discriminant form, weakened to d(1+d): for every prime ℓ,
v_ℓ(|disc L|) ≤ [L:ℚ]·(1 + [L:ℚ]). Route: |disc| = N(𝔇) (absNorm_differentIdeal), and
v_P(𝔇) ≤ e_P − 1 + v_P(e_P) ≤ e_P(1 + d) summed with weights f_P over P ∣ ℓ (Σ e_P f_P = d). -/
theorem discr_factorization_le_serre (L : Type*) [Field L] [_root_.NumberField L] (ℓ : ℕ) :
    (NumberField.discr L).natAbs.factorization ℓ ≤
      Module.finrank ℚ L * (1 + Module.finrank ℚ L) := by
  rw [← NumberField.absNorm_differentIdeal L (NumberField.RingOfIntegers L)]

'''

NEW_STEP = '''                          calc n.factorization ℓ ≤ K_EXP := by
                                rw [hn]
                                exact (discr_factorization_le_serre Lf ℓ).trans
                                  (Nat.mul_le_mul hdeg (by omega))
                            _ ≤ K_EXP * B.factorization ℓ := Nat.le_mul_of_pos_right _ hℓB
'''.replace("K_EXP", K)


def main() -> None:
    lines = SRC.read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")
    # lines are 1-indexed in the kernel; list index = line - 1
    hdr = 43  # 'theorem fullBSD_Q' header line (1-indexed 44)
    assert lines[hdr].startswith("theorem fullBSD_Q"), lines[hdr]
    assert lines[943].lstrip().startswith("calc n.factorization ℓ ≤ p ^ 4"), lines[943]
    assert lines[987].lstrip().startswith("_ ≤ p ^ 4 * B.factorization ℓ"), lines[987]
    for i in (699, 921, 937, 990):  # 700, 922, 938, 991: the remaining p^4 exponents
        assert "p ^ 4" in lines[i], (i + 1, lines[i])
        lines[i] = lines[i].replace("(p ^ 4)", K)
    body = lines[:943] + NEW_STEP.rstrip("\n").split("\n") + lines[988:]
    out = body[:42] + SERRE.rstrip("\n").split("\n") + [""] + body[42:]
    OUT.write_text("\n".join(out), encoding="utf-8", newline="\n")
    left = [n + 1 for n, s in enumerate(out) if "p ^ 4" in s and "--" not in s.split("p ^ 4")[0]]
    print("WROTE", OUT.name, "lines", len(out), "code p^4 left at", left)


if __name__ == "__main__":
    main()
