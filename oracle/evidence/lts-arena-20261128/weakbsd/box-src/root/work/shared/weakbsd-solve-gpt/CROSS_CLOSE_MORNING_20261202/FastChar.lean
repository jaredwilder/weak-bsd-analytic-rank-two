import LatticeExact
/-! Fast computable Legendre symbols using Euler's criterion,
instead of repeated kernel reduction of prime-factor lists. -/
namespace CrossCloseLattice
def legFast (p n:ℕ) : ℤ :=
  if n%p=0 then 0 else if (n%p)^(p/2)%p=1 then 1 else -1

theorem legFast_correct (p n:ℕ) [Fact p.Prime] (hp:2<p) :
    legFast p n=jacobiSym n p := by
  rw [←jacobiSym.legendreSym.to_jacobiSym]
  have hcast : ((n:ℤ):ZMod p)=(n:ZMod p) := by norm_cast
  have hval : ((n:ZMod p)).val=n%p := ZMod.val_natCast p n
  have hzero : (n:ZMod p)=0 ↔ n%p=0 := by
    constructor
    · intro h
      rw [←hval,h,ZMod.val_zero]
    · intro h
      apply ZMod.val_injective
      rw [hval,h,ZMod.val_zero]
  unfold legFast
  by_cases hn:n%p=0
  · rw [if_pos hn]
    exact ((legendreSym.eq_zero_iff p (n:ℤ)).mpr (hcast.trans (hzero.mpr hn))).symm
  rw [if_neg hn]
  have hne : ((n:ℤ):ZMod p)≠0 := by rw [hcast]; exact fun h => hn (hzero.mp h)
  have he := legendreSym.eq_pow p (n:ℤ)
  have hnmod : ((n%p:ℕ):ZMod p)=(n:ZMod p) := by
    rw [←hval,ZMod.natCast_zmod_val]
  have heval : (legendreSym p (n:ℤ):ZMod p).val = (n%p)^(p/2)%p := by
    rw [he,hcast,←hnmod,←Nat.cast_pow,ZMod.val_natCast]
  rcases legendreSym.eq_one_or_neg_one p hne with h|h
  · rw [h]
    haveI : Fact (1<p) := ⟨by omega⟩
    have h1 : (1:ZMod p).val=1 := ZMod.val_one p
    rw [h,Int.cast_one,h1] at heval
    rw [if_pos heval.symm]
  · rw [h]
    have h1 : (-1:ZMod p).val=p-1 := by
      cases p with
      | zero => omega
      | succ p => simpa using ZMod.val_neg_one p
    rw [h,Int.cast_neg,Int.cast_one,h1] at heval
    have hn1 : (n%p)^(p/2)%p≠1 := by omega
    rw [if_neg hn1]

#print axioms legFast_correct
end CrossCloseLattice
