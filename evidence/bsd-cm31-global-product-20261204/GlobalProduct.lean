import EulerGroup
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial ArithmeticFunction NumberField
open GPT6CM31TrueMaximalOrderBridge
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

theorem rat_place_unique (p:ℕ) (hp:p.Prime) (V:HeightOneSpectrum (RingOfIntegers ℚ))
    (hV:(p:RingOfIntegers ℚ)∈V.asIdeal) : V=ratPlace p hp := by
  apply HeightOneSpectrum.ext
  exact ((ratPlace p hp).isMaximal.eq_of_le V.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hV)).symm

theorem rat_fibre (W:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime) (k:ℕ) :
    W.LFunction (p^k)=localF W (ratPlace p hp) (p^k) := by
  classical
  rw [LFunction_prime_fibre W p hp {ratPlace p hp} (fun V hV=>Finset.mem_singleton.mpr (rat_place_unique p hp V hV)) k,
    Finset.prod_singleton]

theorem rat_nq (p:ℕ) (hp:p.Prime) : nq (ratPlace p hp)=p :=
  (Nat.card_congr (ratResidue p hp).symm.toEquiv).trans (Nat.card_zmod p)

def E := FearlessSquarefreeAnalytic.W 2605
def Et := FearlessSquarefreeAnalytic.W 80755
def EK := E2605_K31_GLOBAL

theorem rat_product_ppow (p:ℕ) (hp:p.Prime) (k:ℕ) :
    (E.LFunction*Et.LFunction) (p^k) =
      (fac p (localP E (ratPlace p hp))*fac p (localP Et (ratPlace p hp))) (p^k) := by
  apply mul_prime_congr hp
  · intro j
    rw [rat_fibre E p hp j,localF_eq,rat_nq]
  · intro j
    rw [rat_fibre Et p hp j,localF_eq,rat_nq]

theorem EK_ppow (p:ℕ) (hp:p.Prime) (k:ℕ) :
    EK.LFunction (p^k) = (E.LFunction*Et.LFunction) (p^k) := by
  classical
  rw [rat_product_ppow p hp k]
  let A:=localP E (ratPlace p hp)
  let B:=localP Et (ratPlace p hp)
  have hA:A.coeff 0=1 := local_coeff_zero _
  have hB:B.coeff 0=1 := local_coeff_zero _
  rcases every_prime_native p hp with h|h|h
  · obtain ⟨V,hV,hn,he⟩:=h
    rw [LFunction_prime_fibre EK p hp {V} (fun w hw=>Finset.mem_singleton.mpr ((hV w).mp hw)) k,
      Finset.prod_singleton,localF_eq,nq_norm,hn]
    have hP:(localP EK V).coeff 0=1 := local_coeff_zero _
    have he' : (localP EK V).comp (X^2)=A*B := he
    rw [fac_inert p _ A B hP hA hB he']
  · obtain ⟨V1,V2,hne,hV,hn1,hn2,he⟩:=h
    rw [LFunction_prime_fibre EK p hp {V1,V2} (fun w hw=>by simpa using (hV w).mp hw) k,
      Finset.prod_insert (by simpa using hne),Finset.prod_singleton,localF_eq,localF_eq,nq_norm,hn1,nq_norm,hn2]
    have hP:(localP EK V1).coeff 0=1 := local_coeff_zero _
    have hQ:(localP EK V2).coeff 0=1 := local_coeff_zero _
    have he' : localP EK V1*localP EK V2=A*B := he
    rw [fac_split p _ _ A B hP hQ hA hB he']
  · obtain ⟨V,hV,hn,he⟩:=h
    rw [LFunction_prime_fibre EK p hp {V} (fun w hw=>Finset.mem_singleton.mpr ((hV w).mp hw)) k,
      Finset.prod_singleton,localF_eq,nq_norm,hn]
    have hP:(localP EK V).coeff 0=1 := local_coeff_zero _
    have he' : localP EK V=A*B := he
    rw [fac_ram p _ A B hP hA hB he']

theorem native_global_LFunction :
    EK.LFunction=E.LFunction*Et.LFunction := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (LFunction_mult EK) _
    ((LFunction_mult E).mul (LFunction_mult Et))).mpr
  intro p k hp
  exact EK_ppow p hp k

#print axioms rat_fibre
#print axioms EK_ppow
#print axioms native_global_LFunction
end
end BSDExcept
