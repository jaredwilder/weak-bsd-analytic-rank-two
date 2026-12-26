"""LC/probe_conj2.lean = probe_conj.lean's theorems + G_conj, lattice_conj_of_real, wp_conj, wp_real_on_reals.
The chain: real invariants => the lattice equals its own conjugate => the Weierstrass function commutes with
conjugation => it is real on the real line.
usage (from solve-strongbsd-20261221): python -u LC/mk_probe14.py"""
import io

EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
new = """
/-- LC14: the lattice sums of the conjugate lattice are the conjugates of the lattice sums. -/
theorem G_conj (L Lc : PeriodPair) (h : ∀ z : ℂ, z ∈ Lc.lattice ↔ (starRingEnd ℂ) z ∈ L.lattice) (n : ℕ) :
    Lc.G n = (starRingEnd ℂ) (L.G n) := by
  unfold PeriodPair.G
  rw [Complex.conj_tsum]
  let e : Lc.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (h l).mp l.2⟩
      invFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (h _).mpr (by simpa using l.2)⟩
      left_inv := fun l => by ext; simp
      right_inv := fun l => by ext; simp }
  rw [← e.tsum_eq]
  refine tsum_congr (fun l => ?_)
  simp [e]

/-- LC14: a lattice whose invariants g₂, g₃ are real equals its own complex conjugate. -/
theorem lattice_conj_of_real (L : PeriodPair) (h2 : (starRingEnd ℂ) L.g₂ = L.g₂)
    (h3 : (starRingEnd ℂ) L.g₃ = L.g₃) (z : ℂ) :
    (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice := by
  obtain ⟨Lc, -, -, hmem⟩ := conj_pair_exists L
  have e2 : Lc.g₂ = L.g₂ := by
    have h2' : (starRingEnd ℂ) (L.G 4) = L.G 4 := by
      have h := h2
      unfold PeriodPair.g₂ at h
      rw [map_mul, map_ofNat] at h
      exact mul_left_cancel₀ (by norm_num) h
    unfold PeriodPair.g₂
    rw [G_conj L Lc hmem, h2']
  have e3 : Lc.g₃ = L.g₃ := by
    have h3' : (starRingEnd ℂ) (L.G 6) = L.G 6 := by
      have h := h3
      unfold PeriodPair.g₃ at h
      rw [map_mul, map_ofNat] at h
      exact mul_left_cancel₀ (by norm_num) h
    unfold PeriodPair.g₃
    rw [G_conj L Lc hmem, h3']
  have hl := %(EL)s.lattice_ext e2 e3
  rw [← hmem z, hl]

/-- LC14: on a lattice that equals its own conjugate, the Weierstrass function commutes with conjugation. -/
theorem wp_conj (L : PeriodPair) (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP ((starRingEnd ℂ) z) = (starRingEnd ℂ) (L.weierstrassP z) := by
  unfold PeriodPair.weierstrassP
  rw [Complex.conj_tsum]
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (hL l).mpr l.2⟩
      invFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (hL l).mpr l.2⟩
      left_inv := fun l => by ext; simp
      right_inv := fun l => by ext; simp }
  rw [← e.tsum_eq]
  refine tsum_congr (fun l => ?_)
  simp [e]

/-- LC14: so the Weierstrass function of such a lattice is real on the real line. -/
theorem wp_real_on_reals (L : PeriodPair) (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice)
    (s : ℝ) : (L.weierstrassP (s : ℂ)).im = 0 := by
  have h := wp_conj L hL (s : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm
""" % dict(EL=EL)
t = io.open("LC/probe_conj.lean", encoding="utf-8").read()
i = t.index("end FullBSDQ.LC")
out = (t[:i] + new.lstrip("\n") + "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.lattice_conj_of_real\n"
       "#print axioms FullBSDQ.LC.wp_real_on_reals\n")
io.open("LC/probe_conj2.lean", "w", encoding="utf-8", newline="\n").write(out)
print("WROTE LC/probe_conj2.lean")
