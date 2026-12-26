"""mk_spec38.py - LC38a spec (step 31, next shot): the two bounds on Sha, with the rank split and rank 0 worked.

LC37a: Sha <= V and V <= Sha for every rank at once. LC36a: at rank 0 the regulator is PROVED 1 and L(1) is the
modular symbol. Here both: at rank 0 the two bounds read on Re {S}_f * torsion^2 / (period * Tamagawa); at positive
rank on the normalized derivative.     usage: python -u LC/mk_spec38.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec33 as z  # noqa: E402
import mk_spec35 as v  # noqa: E402
import mk_spec36 as s  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
R0 = "    refine ?LC_rank_zero_the_order_of_sha_is_the_real_modular_symbol_times_torsion_squared_over_period_times_tamagawa\n"
RP = "  · refine ?LC_positive_rank_the_order_of_sha_is_the_normalized_real_derivative_times_torsion_squared_over_tamagawa\n"
R0_NEW = ("    refine le_antisymm ?LC_rank_zero_the_order_of_sha_is_at_most_the_modular_symbol_side "
          "?LC_rank_zero_the_modular_symbol_side_is_at_most_the_order_of_sha\n")
RP_NEW = ("  · refine le_antisymm ?LC_positive_rank_the_order_of_sha_is_at_most_the_L_side "
          "?LC_positive_rank_the_L_side_is_at_most_the_order_of_sha\n")


def main() -> int:
    tail = s.NEW_TAIL
    if tail.count(R0) != 1 or tail.count(RP) != 1:
        raise SystemExit("REFUSED: the LC36a tail changed under this builder")
    body = v.BODY["e"].replace(s.OLD_TAIL, tail.replace(R0, R0_NEW).replace(RP, RP_NEW))
    thm = z.DOC + "theorem LC_leading_term_formula " + v.BINDERS + " :\n" + z.STMT + v.PRE + body + "\n"
    args = " htors hper hreg "
    call = "LC_leading_term_formula E L hLf" + args + "hR"
    edits = [{"from": z.PPART_FROM_ALL, "to": z.PPART_TO, "keep_to": True,
              "new": "    have hLCq : (0 : ℚ) < q := hRq ▸ hR\n"
                     "    exact LC_leading_term_formula E L hLf" + args + "hLCq\n\n"},
             {"old": z.j.S1_OLD, "new": z.s1(call)}, {"old": z.j.S2_OLD, "new": z.s2(call)},
             {"old": z.ANCHOR_THM, "new": thm + z.ANCHOR_THM}]
    tag = ("LC38a (step 31, next shot; fire with: bash LC/lc_fire.sh --priv LC38a_fullBSD_Q.lean): the two bounds on "
           "the order of Sha with the rank split; at rank 0 they read on the real modular symbol (regulator PROVED 1).")
    out = os.path.join(HERE, "spec_LC38a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
              ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
