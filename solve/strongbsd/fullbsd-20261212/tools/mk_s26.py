"""Step 26 (/thinkbigger): four whole-proof files from TB15_180/181, one idea each.

TB26a 184: PROD route, .mpr -> .mp, explicit p in pow_sub_one_dvd_differentIdeal.
TB26b 185: EMULT route + explicit p.
TB26c 186: 184 + unramified/ramified split (not_dvd_differentIdeal_iff closes the unramified half).
TB26d 187: 186 with the ramified half routed through dvd_differentIdeal_iff + hlow before omega.
"""
import pathlib
import sys

HERE = pathlib.Path(__file__).parent
HLOW_OLD = "have hlow := pow_sub_one_dvd_differentIdeal (A := ℤ) P;"
HLOW_NEW = "have hlow := pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {(ℓ : ℤ)}) P;"
MPR = "Multiset.le_count_iff_replicate_le.mpr le_rfl"
MP = "Multiset.le_count_iff_replicate_le.mp le_rfl"
BODY_OLD = "from by intro hd; have hlow"
SPLIT = ("from by by_cases hram : Algebra.IsUnramifiedAt ℤ P; "
         "· exact fun hd => (not_dvd_differentIdeal_iff.2 hram) (dvd_trans (dvd_pow_self P (by omega)) hd); "
         "intro hd; have hlow")
SPLIT2 = ("from by by_cases hram : Algebra.IsUnramifiedAt ℤ P; "
          "· exact fun hd => (not_dvd_differentIdeal_iff.2 hram) (dvd_trans (dvd_pow_self P (by omega)) hd); "
          "have hram' := (dvd_differentIdeal_iff (A := ℤ) (P := P)).2 hram; intro hd; have hlow")


def build(src: str, dst: str, swaps: list[tuple[str, str]]) -> int:
    text = (HERE / src).read_text(encoding="utf-8")
    for a, b in swaps:
        if a not in text:
            print(f"MISS {dst}: {a[:60]}")
            return 1
        text = text.replace(a, b)
    (HERE / dst).write_text(text, encoding="utf-8")
    print(f"WROTE {dst} ({len(text)} chars)")
    return 0


def main() -> int:
    rc = 0
    rc |= build("TB15_180_fullBSD_Q.lean", "TB15_184_fullBSD_Q.lean", [(MPR, MP), (HLOW_OLD, HLOW_NEW)])
    rc |= build("TB15_181_fullBSD_Q.lean", "TB15_185_fullBSD_Q.lean", [(HLOW_OLD, HLOW_NEW)])
    rc |= build("TB15_180_fullBSD_Q.lean", "TB15_186_fullBSD_Q.lean",
                [(MPR, MP), (HLOW_OLD, HLOW_NEW), (BODY_OLD, SPLIT)])
    rc |= build("TB15_180_fullBSD_Q.lean", "TB15_187_fullBSD_Q.lean",
                [(MPR, MP), (HLOW_OLD, HLOW_NEW), (BODY_OLD, SPLIT2)])
    return rc


if __name__ == "__main__":
    sys.exit(main())
