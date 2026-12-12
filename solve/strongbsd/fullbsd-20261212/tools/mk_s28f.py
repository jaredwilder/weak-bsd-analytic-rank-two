"""Step 28 redo4: the Q = top branch of line 50 (witness 1, trace = [L:Q]).
Argument: l^(1+n) | n with n = finrank >= 1 forces l^(1+n) <= n < 1+n < l^(1+n)."""
src = open("TB15_218_fullBSD_Q.lean", encoding="utf-8").read()
OLD = ("intro hdv; have h1 := Int.le_of_dvd (by positivity) hdv; have h2 := Nat.lt_pow_self "
       "(n := (1 + Module.finrank ℚ L)) hℓ.one_lt; rw [NumberField.RingOfIntegers.rank] at h1; "
       "push_cast at h1 h2 ⊢; omega)")
assert src.count(OLD) == 1, src.count(OLD)
NEW = {
    "TB15_220_fullBSD_Q.lean": (
        "intro hdv; have hdvN : ℓ ^ (1 + Module.finrank ℚ L) ∣ Module.finrank ℤ (NumberField.RingOfIntegers L) := "
        "(by exact_mod_cast hdv); have h1 := Nat.le_of_dvd Module.finrank_pos hdvN; "
        "have h2 := Nat.lt_pow_self (n := (1 + Module.finrank ℚ L)) hℓ.one_lt; "
        "rw [NumberField.RingOfIntegers.rank] at h1; omega)",
        "step 28 redo4 idea 1 (thinkbigger): Q = top, l^(1+n) | n in N, n >= 1, so l^(1+n) <= n < 1+n < l^(1+n)"),
    "TB15_221_fullBSD_Q.lean": (
        "intro hdv; have hpos : (0 : ℤ) < (Module.finrank ℤ (NumberField.RingOfIntegers L) : ℤ) := "
        "(by exact_mod_cast Module.finrank_pos); have h1 := Int.le_of_dvd hpos hdv; "
        "have h2 := Nat.lt_pow_self (n := (1 + Module.finrank ℚ L)) hℓ.one_lt; "
        "rw [NumberField.RingOfIntegers.rank] at h1; "
        "have h3 : ((ℓ ^ (1 + Module.finrank ℚ L) : ℕ) : ℤ) ≤ (Module.finrank ℚ L : ℤ) := (by exact_mod_cast h1); "
        "have h4 : ℓ ^ (1 + Module.finrank ℚ L) ≤ Module.finrank ℚ L := (by exact_mod_cast h3); omega)",
        "step 28 redo4 idea 2 (thinkbigger): Q = top, integer bound |l^(1+n)| <= n from finrank_pos, cast back to N"),
}
for name, (body, tag) in NEW.items():
    out = src.replace(OLD, body)
    out = out.replace("step 28 redo3 idea 2", tag, 1)
    open(name, "w", encoding="utf-8", newline="\n").write(out)
    print("wrote", name, tag)
