"""Codegen GAP A piece 11: one theorem S_all over all 400 residue pairs (r1, r2) < 20, from the term table T."""
exec(open("gen_S.py", encoding="utf-8").read().split("z = cmath.exp")[0])
lines = []
A = lines.append
A("import Mathlib")
A("/-! GAP A piece 11: the dual character sum S(r1,r2) = Σ_t c_t ζ^((p r1 + q r2) mod 20), evaluated for ALL 400")
A("residue pairs (certificates mod Φ₂₀). -/")
A("open Complex")
A("noncomputable def ζ20 : ℂ := cexp (2 * Real.pi * I / 20)")
A(open("ga10.lean", encoding="utf-8").read().split("noncomputable def ζ20 : ℂ := cexp (2 * Real.pi * I / 20)")[1].split("#print")[0])
A("def T : List (ℤ × ℤ × ℤ) := [" + ", ".join("(%d, %d, %d)" % t for t in T) + "]")
A("noncomputable def S (r1 r2 : ℤ) : ℂ := (T.map (fun t => (t.1 : ℂ) * ζ20 ^ ((t.2.1 * r1 + t.2.2 * r2) % 20).toNat)).sum")
A("def chi5i (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1")
A("def chi4i (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0")
A("noncomputable def R (r1 r2 : ℤ) : ℂ :=")
A("  if r1 % 2 = 1 ∧ r2 % 2 = 1 then ((-10 * chi4i r2 * chi5i ((r1 ^ 2 + r2 ^ 2) / 2) : ℤ) : ℂ) * ζ20 ^ 5")
A("  else if r1 % 2 = 0 ∧ r2 % 2 = 0 then ((-10 * chi5i ((r1 ^ 2 + r2 ^ 2) / 2) * (-1) ^ (r2 / 2).toNat : ℤ) : ℂ)")
A("  else 0")
A("set_option maxHeartbeats 0 in")
A("theorem S_all (r1 r2 : ℤ) (h1 : 0 ≤ r1) (h1' : r1 < 20) (h2 : 0 ≤ r2) (h2' : r2 < 20) : S r1 r2 = R r1 r2 := by")
A("  have hΦ := ζ20_phi")
A("  interval_cases r1 <;> interval_cases r2")
for r1 in range(20):
    for r2 in range(20):
        L = lhs_poly(r1, r2); Rp = rhs_poly(r1, r2)
        D = [a - b for a, b in zip(L, Rp)]
        Q, rem = divmod_poly(D, PHI)
        qs = " + ".join("(%d) * ζ20 ^ %d" % (c, k) for k, c in enumerate(Q) if c != 0) or "0"
        A("  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]")
        if qs == "0":
            A("    ring")
        else:
            A("    linear_combination (%s) * hΦ" % qs)
A("#print axioms S_all")
open("ga11.lean", "w", encoding="utf-8").write("\n".join(lines) + "\n")
print("wrote ga11.lean", len(lines))
