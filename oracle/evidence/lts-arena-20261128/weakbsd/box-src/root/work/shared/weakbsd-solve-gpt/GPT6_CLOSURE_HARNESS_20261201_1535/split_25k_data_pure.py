from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
s=(D/'CoefficientData25K.lean').read_text()
head=s[:s.index('theorem all_supported_indices_exact')]
(D/'CandidateDataPure.lean').write_text(head+'end GPT6CoeffTableData25K\n')
support=s[s.index('theorem all_supported_indices_exact'):s.index('theorem all_positive_sparse_data_exact')]
support+=s[s.index('theorem candidate_index_nodup'):s.index('#print axioms all_supported_indices_exact')]
(D/'CandidateDataSupport.lean').write_text('''import CandidateDataPure
/-! Independent kernel check that the 4991 proposed nonzero candidates
cover exactly the arithmetic support of the genuine first25000 elliptic
L-function coefficients. This verifies ONLY indices, not values. -/
namespace GPT6CoeffTableData25K
set_option maxHeartbeats 0
set_option maxRecDepth 20000
'''+support+'\n#print axioms all_supported_indices_exact\n#print axioms candidate_index_nodup\nend GPT6CoeffTableData25K\n')
positive=s[s.index('theorem all_positive_sparse_data_exact'):s.index('theorem all_negative_sparse_data_exact')]
(D/'CandidateDataPositive.lean').write_text('''import CandidateDataPure
/-! Independent pure integer DATA check that every supplied positive
candidate entry matches the exact prefix-25000 sparse Horner exponent
and positive coefficient gap encoding. No actual LFunction theorem. -/
namespace GPT6CoeffTableData25K
set_option maxHeartbeats 0
set_option maxRecDepth 20000
'''+positive+'\n#print axioms all_positive_sparse_data_exact\nend GPT6CoeffTableData25K\n')
negative=s[s.index('theorem all_negative_sparse_data_exact'):s.index('theorem candidate_index_nodup')]
(D/'CandidateDataNegative.lean').write_text('''import CandidateDataPure
/-! Independent pure integer DATA check that every supplied negative
candidate entry matches the exact prefix-25000 sparse Horner exponent
and negative coefficient gap encoding. No actual LFunction theorem. -/
namespace GPT6CoeffTableData25K
set_option maxHeartbeats 0
set_option maxRecDepth 20000
'''+negative+'\n#print axioms all_negative_sparse_data_exact\nend GPT6CoeffTableData25K\n')
(D/'CandidateDataRelease.lean').write_text('''import CandidateDataSupport
import CandidateDataPositive
import CandidateDataNegative
/-! Three independently checked pure-data certificates over all 4991
allowed exponents and both signed sparse Horner integer receipts. -/
#print axioms GPT6CoeffTableData25K.all_supported_indices_exact
#print axioms GPT6CoeffTableData25K.all_positive_sparse_data_exact
#print axioms GPT6CoeffTableData25K.all_negative_sparse_data_exact
''')
print('SPLIT',[(p.name,p.stat().st_size) for p in (D/f).glob('*') for f in []])
for f in ['CandidateDataPure','CandidateDataSupport','CandidateDataPositive','CandidateDataNegative','CandidateDataRelease']:
 print(f,(D/(f+'.lean')).stat().st_size)
