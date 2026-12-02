import PolynomialTransfer
import GraphCompleteness
/-! Multiplication chains are finite polynomial diagrams. Specialization
preserves the branch and inverse witnesses, yielding division over the
algebraically closed base field whenever it is available over an extension. -/
namespace GPT62Null
open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
abbrev Idx (n : ℕ) := (Option (Fin (n+1)) × Bool) ⊕ (Fin n × Bool)
noncomputable def pc {k : Type*} [CommRing k] {n : ℕ} (j : Option (Fin (n+1))) :
    MvPolynomial (Idx n) k × MvPolynomial (Idx n) k :=
  (X (.inl (j,false)), X (.inl (j,true)))
def ec {K : Type*} {n : ℕ} (v : Idx n → K) (j : Option (Fin (n+1))) : K×K :=
  (v (.inl (j,false)),v (.inl (j,true)))
theorem pc_eval {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (v : Idx n → K) (j : Option (Fin (n+1))) :
    ((aeval v) (pc (k:=k) j).1,(aeval v) (pc (k:=k) j).2) = ec v j := by simp [pc,ec]
theorem eqn_eval {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (v : Idx n → K) (a : k) (j : Option (Fin (n+1))) :
    (aeval v) (eqn (C a) (pc j)) = eqn (algebraMap k K a) (ec v j) := by
  simp [eqn,pc,ec]
theorem graph_eval {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (v : Idx n → K) (a : k) (B : Option (Fin (n+1)) → Bool)
    (t : Bool) (j : Fin n) :
    (equations (C a) (B (some j.castSucc)) (B none) (B (some j.succ)) t
      (pc (some j.castSucc)) (pc none) (pc (some j.succ))
      (X (.inr (j,false))) (X (.inr (j,true)))).map (aeval v).toRingHom =
    equations (algebraMap k K a) (B (some j.castSucc)) (B none) (B (some j.succ)) t
      (ec v (some j.castSucc)) (ec v none) (ec v (some j.succ))
      (v (.inr (j,false))) (v (.inr (j,true))) := by
  rw [equations_map]
  simp [pc,ec]

theorem multiplication_transfer {k K : Type*} [Field k] [Field K] [CharZero k]
    [CharZero K] [DecidableEq k] [DecidableEq K] [IsAlgClosed k] [Algebra k K]
    (a : k) (ha : a≠0) (n : ℕ) (P : (short a).toAffine.Point)
    (Q : (short (algebraMap k K a)).toAffine.Point)
    (hf : flag (algebraMap k K a) (n • Q) = flag a P)
    (hc : coords (algebraMap k K a) (n • Q) =
       (algebraMap k K (coords a P).1,algebraMap k K (coords a P).2)) :
    ∃ R : (short a).toAffine.Point, n • R=P := by
  let A := algebraMap k K a
  let U : Option (Fin (n+1)) → (short A).toAffine.Point :=
    fun j => match j with | none => Q | some j => j.val • Q
  let B : Option (Fin (n+1)) → Bool := fun j => flag A (U j)
  let Cc : Option (Fin (n+1)) → K×K := fun j => coords A (U j)
  have hU (j : Fin n) : U (some j.castSucc) + U none = U (some j.succ) := by
    change j.val • Q + Q = (j.val+1) • Q
    rw [add_nsmul,one_nsmul]
  have hwit (j : Fin n) : ∃ (t : Bool) (m i : K),
      valid (equations A (B (some j.castSucc)) (B none) (B (some j.succ)) t
        (Cc (some j.castSucc)) (Cc none) (Cc (some j.succ)) m i) := by
    simpa only [B,Cc,hU j] using add_complete A (U (some j.castSucc)) (U none)
  choose T M I hW using hwit
  let z : Idx n → K := fun s => match s with
    | .inl (j,false) => (Cc j).1
    | .inl (j,true) => (Cc j).2
    | .inr (j,false) => M j
    | .inr (j,true) => I j
  have hec (j : Option (Fin (n+1))) : ec z j=Cc j := by rfl
  obtain ⟨w,hw⟩ := transfer (k:=k) (K:=K) (ι:=Idx n)
    {p | aeval z p=0} ⟨z,fun _ hp => hp⟩
  have hrel (p : MvPolynomial (Idx n) k) (hp : aeval z p=0) : aeval w p=0 := hw p hp
  have hcurve (j : Option (Fin (n+1))) : eqn a (ec w j)=0 := by
    have hz : aeval z (eqn (MvPolynomial.C a) (pc j))=0 := by
      rw [eqn_eval,hec]
      exact coords_eqn A (U j)
    have h := hrel _ hz
    rw [eqn_eval] at h
    simpa using h
  let R : Option (Fin (n+1)) → (short a).toAffine.Point :=
    fun j => pack a ha (B j) (ec w j) (hcurve j)
  have hstep (j : Fin n) : R (some j.castSucc)+R none=R (some j.succ) := by
    let l : List (MvPolynomial (Idx n) k) :=
      equations (MvPolynomial.C a) (B (some j.castSucc)) (B none) (B (some j.succ)) (T j)
        (pc (some j.castSucc)) (pc none) (pc (some j.succ)) (X (.inr (j,false))) (X (.inr (j,true)))
    have hz : valid (l.map (aeval z).toRingHom) := by
      dsimp only [l]
      rw [graph_eval]
      simp only [hec]
      exact hW j
    have hbase : valid (l.map (aeval w).toRingHom) := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hrel q (hz _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    dsimp only [l] at hbase
    rw [graph_eval] at hbase
    apply pack_add_sound a ha _ _ _ (T j) _ _ _ _ _ _ _ _
    simpa using hbase
  have hzero : R (some (0 : Fin (n+1)))=0 := by
    have hB : B (some (0 : Fin (n+1)))=true := by
      change flag A (0 • Q)=true
      rw [zero_nsmul]
      rfl
    simp [R,pack,hB]
  have hall (j : Fin (n+1)) : j.val • R none=R (some j) := by
    induction j using Fin.induction with
    | zero => simpa using hzero.symm
    | succ j ih =>
      change (j.val+1) • R none=R (some j.succ)
      change j.val • R none = R (some j.castSucc) at ih
      rw [add_nsmul,one_nsmul,ih,hstep j]
  let last : Fin (n+1) := Fin.last n
  have hlastB : B (some last)=flag a P := hf
  have hlastC : Cc (some last)=
      (algebraMap k K (coords a P).1,algebraMap k K (coords a P).2) := hc
  have hx : (ec w (some last)).1=(coords a P).1 := by
    apply sub_eq_zero.mp
    have h := hrel (X (.inl (some last,false))-MvPolynomial.C (coords a P).1) (by
      simp only [map_sub,aeval_X,aeval_C]
      exact sub_eq_zero.mpr (congrArg Prod.fst hlastC))
    simpa [ec] using h
  have hy : (ec w (some last)).2=(coords a P).2 := by
    apply sub_eq_zero.mp
    have h := hrel (X (.inl (some last,true))-MvPolynomial.C (coords a P).2) (by
      simp only [map_sub,aeval_X,aeval_C]
      exact sub_eq_zero.mpr (congrArg Prod.snd hlastC))
    simpa [ec] using h
  have he : ec w (some last)=coords a P := Prod.ext hx hy
  have hlast : R (some last)=P := by
    unfold R
    generalize hcurve (some last) = h
    revert h
    rw [hlastB,he]
    intro h
    exact pack_coords a ha P
  exact ⟨R none,(hall last).trans hlast⟩
#print axioms multiplication_transfer
end GPT62Null
