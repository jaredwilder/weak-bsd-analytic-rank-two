import RawCMPeriod
import K5000OrderDichotomy
import ActualPeerK31E2605HeightTransport
import ActualUnconditionalBothFrobSigns
/-! HEAD-ON ACTUAL EXACT full CM logarithmic derivative vanishing:
no numeric threshold, no surrogate cusp sum, no modified theorem.
The true integral is over all t>1 with true E32 Fourier coefficients.
A positive proof must NOT import the admitted universal BSD.
-/
namespace NoSidequestsAnalytic
open GPT6CompositeGauss
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

/-- EXACT equivalent of actual E2605 BSD: this is the full goal. -/
theorem actual_E2605_raw_E32_H1_vanishes : rawE32TwistedH1=0 := by
  have hExact := actual_E2605_first_moment_as_raw_E32_period
  have hRankThree := FearlessClose2605Final.rank_exact
  have h3 := GPT6HardClose.E2605_explicit_third_half_moment_positive
  exact?

#print axioms actual_E2605_raw_E32_H1_vanishes
end NoSidequestsAnalytic
