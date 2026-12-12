"""Step 28 redo5: the Q != top branch of line 50 needs the trace of an idempotent over Z/l^N.
Piece A: over a LOCAL ring, the trace of an idempotent endomorphism of a finite free module is the
rank of its range (range and kernel are direct summands -> projective -> flat -> free over a local ring).
Piece B: 0 < r < N forces (r : ZMod N) != 0, so a rank r with 0 < r <= n < l^N never vanishes mod l^N."""
src = open("TB15_221_fullBSD_Q.lean", encoding="utf-8").read()
ANCHOR = "theorem discr_factorization_le_serre"
assert src.count(ANCHOR) == 1, src.count(ANCHOR)
LEMMA_A = """theorem trace_idem_local_aux {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (hf : IsIdempotentElem f) :
    LinearMap.trace R M f = (Module.finrank R (LinearMap.range f) : R) := by
  have hs1 : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext (LinearMap.congr_fun hf.eq y)
  let s2 : M →ₗ[R] LinearMap.ker f := (LinearMap.id - f).codRestrict (LinearMap.ker f) (fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply, ← LinearMap.mul_apply,
      hf.eq, sub_self])
  have hs2 : s2.comp (LinearMap.ker f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext (by simp [s2, LinearMap.mem_ker.1 hx])
  haveI : Module.Projective R (LinearMap.range f) := Module.Projective.of_split _ _ hs1
  haveI : Module.Projective R (LinearMap.ker f) := Module.Projective.of_split _ _ hs2
  haveI : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective _ (LinearMap.surjective_rangeRestrict f)
  haveI : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective s2 (fun y => ⟨y, by simpa using congr($hs2 y)⟩)
  haveI : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  haveI : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  exact hf.isProj_range.trace

"""
LEMMA_B = """theorem zmod_rank_ne_zero_aux (N r : ℕ) (h0 : 0 < r) (h1 : r < N) : (r : ZMod N) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod N) N r]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

"""
NEW = {
    "TB15_222_fullBSD_Q.lean": (LEMMA_A,
        "step 28 redo5 idea 1 (thinkbigger): idempotent trace = rank of range over a local ring (Z/l^N)"),
    "TB15_223_fullBSD_Q.lean": (LEMMA_A + LEMMA_B,
        "step 28 redo5 idea 2 (thinkbigger): idempotent trace = rank, and 0 < rank <= n < l^N never vanishes mod l^N"),
}
for name, (pre, tag) in NEW.items():
    out = src.replace(ANCHOR, pre + ANCHOR)
    out = out.replace("step 28 redo4 idea 2", tag, 1)
    open(name, "w", encoding="utf-8", newline="\n").write(out)
    print("wrote", name, tag)
