"""mk_spec27.py - LC27a/b/c specs (step 21): the one goal left in the rank-0 lattice block is PROVED.

Each LC27 spec is the matching LC26 spec with its named hole replaced by a proof that calls the calibration
theorem of LC/LCLib_cal.lean (the library's ellipticCohomologyCalibration for the curve's short model, carried to the
curve by a rational change of variables). Three routes, one per file:
  LC27a  from LC26c  some adapted frame has its periods in the rational span of the lattice  (LC_curve_calibrated)
  LC27b  from LC26b  some adapted frame is calibrated to the real period                     (+ cal_of_lattice)
  LC27c  from LC26a  every adapted frame is calibrated to the real period                    (LC_curve_calibrated_all)
The LC26 specs and files are kept as they are.     usage: python -u LC/mk_spec27.py
"""
import io
import json
import os

T = "OAI.NumberTheory.Transcendence."
TW = "OAI.NumberTheory.Transcendence.MixedTate.Twists."
EXTRA = [T + "IteratedPeriods.EllipticCohomologyComparison", T + "IteratedPeriods.EllipticCohomologyFrame",
         T + "MixedTate.Twists.Adapted", T + "MumfordTate.Realization.PeriodPull",
         T + "MixedTate.Elliptic.QuasiSpec", T + "Modularity.EC.Iso", T + "Modularity.EC.AV",
         T + "Geo.Deligne.AlgHodge", T + "Geo.Deligne.HD"]

ROUTES = {
    "a": ("c", "?Q2a_some_algebraic_period_frame_of_the_curve_has_its_periods_in_the_rational_span_of_the_curve_lattice",
          "(" + TW + "LC_curve_calibrated C Mc hMg2 hMg3)",
          "LC27a: THE RANK-0 LATTICE BLOCK IS PROVED. Some algebraic period frame of the curve has its periods in the "
          "rational span of the curve lattice: the library's elliptic cohomology calibration for the short model, "
          "carried to the curve by a rational change of variables (LC_curve_calibrated; needs the private build tree; "
          "fire with: bash LC/lc_priv.sh LC27a_fullBSD_Q.lean 520)."),
    "b": ("b", "?Q2a_some_algebraic_period_frame_of_the_curve_is_calibrated_to_its_real_lattice_period",
          "(by obtain ⟨U, hU⟩ := " + TW + "LC_curve_calibrated C Mc hMg2 hMg3; exact ⟨U, fun j hj => by "
          "obtain ⟨d, hd, hmem⟩ := hU j; exact FullBSDQ.LCLib.cal_of_lattice Mc hMconj aR hcyc (U.v j) d hd hmem hj⟩)",
          "LC27b: THE RANK-0 LATTICE BLOCK IS PROVED, second route: some algebraic period frame is calibrated to the "
          "smallest real period (LC_curve_calibrated, then cal_of_lattice; needs the private build tree; fire with: "
          "bash LC/lc_priv.sh LC27b_fullBSD_Q.lean 520)."),
    "c": ("a", "?Q2a_the_real_lattice_period_of_the_curve_is_a_rational_multiple_of_each_plus_period_of_its_algebraic_frames",
          "(fun U j hj => by obtain ⟨d, hd, hmem⟩ := " + TW + "LC_curve_calibrated_all C Mc hMg2 hMg3 U j; "
          "exact FullBSDQ.LCLib.cal_of_lattice Mc hMconj aR hcyc (U.v j) d hd hmem hj)",
          "LC27c: THE RANK-0 LATTICE BLOCK IS PROVED, third route: EVERY algebraic period frame of the curve is "
          "calibrated to the smallest real period (LC_curve_calibrated_all; needs the private build tree; fire with: "
          "bash LC/lc_priv.sh LC27c_fullBSD_Q.lean 520)."),
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    for s, (src, hole, proof, tag) in ROUTES.items():
        spec = json.load(io.open(os.path.join(here, "spec_LC26%s.json" % src), encoding="utf-8"))
        hits = sum(e["new"].count(hole) for e in spec["edits"])
        if hits != 1:
            raise SystemExit("REFUSED: hole of LC26%s found %d times" % (src, hits))
        for e in spec["edits"]:
            e["new"] = e["new"].replace(hole, proof)
        spec["tag"] = tag
        spec["imports"] = spec["imports"] + [m for m in EXTRA if m not in spec["imports"]]
        spec["prepend_file"] = "LC/LCLib_cal.lean"
        out = os.path.join(here, "spec_LC27%s.json" % s)
        if os.path.exists(out):
            raise SystemExit("REFUSED: %s exists" % out)
        json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(spec["imports"]), "imports")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
