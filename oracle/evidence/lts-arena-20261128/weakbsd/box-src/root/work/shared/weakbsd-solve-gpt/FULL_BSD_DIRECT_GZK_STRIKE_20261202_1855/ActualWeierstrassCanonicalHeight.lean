import CanonicalHeightDirect
/-! NEW TRUE CANONICAL DYNAMICAL HEIGHT of the genuine addSubMap of
EVERY nonsingular Weierstrass elliptic curve over an admissible-height
field, including E2605/Q. Uses Mathlib Stoll approximate height-doubling
bound; constructs the actual real limit, proves finite height distance,
and exact doubling. Not yet equivalent to Neron–Tate without true
addSubMap-to-elliptic-group addition/subtraction compatibility. -/
namespace FullBSDHeight
open Height WeierstrassCurve
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [Height.AdmissibleAbsValues K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

noncomputable def addSubDynamicalMap (x:Fin 3→K) : Fin 3→K :=
  fun i => (WeierstrassCurve.addSubMap W i).eval x

noncomputable def addSubHeightError : ℝ :=
  (WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le W).choose

theorem addSubHeightError_bound (x:Fin 3→K) :
  |Height.logHeight (addSubDynamicalMap W x) - 2*Height.logHeight x| ≤
    addSubHeightError W :=
  (WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le W).choose_spec x

noncomputable def genuineWeierstrassDynamicalHeight (x:Fin 3→K) : ℝ :=
  canonicalHeight (addSubDynamicalMap W) (Height.logHeight : (Fin 3→K) → ℝ)
    (addSubHeightError W) (addSubHeightError_bound W) x

theorem genuineWeierstrassHeight_exact_doubling (x:Fin 3→K) :
  genuineWeierstrassDynamicalHeight W (addSubDynamicalMap W x) =
    2 * genuineWeierstrassDynamicalHeight W x :=
  canonicalHeight_doubling (addSubDynamicalMap W)
    (Height.logHeight : (Fin 3→K) → ℝ)
    (addSubHeightError W) (addSubHeightError_bound W) x

theorem genuineWeierstrassHeight_bounded_error (x:Fin 3→K) :
  |genuineWeierstrassDynamicalHeight W x - Height.logHeight x| ≤
    addSubHeightError W :=
  canonicalHeight_bounded_error (addSubDynamicalMap W)
    (Height.logHeight : (Fin 3→K) → ℝ)
    (addSubHeightError W) (addSubHeightError_bound W) x

theorem genuineWeierstrassHeight_limit (x:Fin 3→K) :
  Filter.Tendsto
    (fun n:ℕ => Height.logHeight (((addSubDynamicalMap W)^[n]) x)/(2:ℝ)^n)
    Filter.atTop (nhds (genuineWeierstrassDynamicalHeight W x)) :=
  canonicalHeight_tendsto (addSubDynamicalMap W)
    (Height.logHeight : (Fin 3→K) → ℝ)
    (addSubHeightError W) (addSubHeightError_bound W) x

#print axioms genuineWeierstrassHeight_exact_doubling
#print axioms genuineWeierstrassHeight_bounded_error
#print axioms genuineWeierstrassHeight_limit
end
end FullBSDHeight
