from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535');s=(D/'CoeffMasterAll25K.lean').read_text()
core=s[:s.index('/-- Purely computable residue-support enumeration')]
(D/'CoeffMasterCore25K.lean').write_text(core+'\n#print axioms all_4991_executable_CM_coefficients_verified\n#print axioms all_positive_pairs_from_verified_coefficients\n#print axioms all_negative_pairs_from_verified_coefficients\nend GPT6CoeffCertified25K\n')
ind=s[s.index('/-- Purely computable residue-support enumeration'):s.index('/-- Pure integer data check that EVERY positive entry')]
nd=s[s.index('/-- The arithmetic-support index List'):s.index('#print axioms all_4991_executable_CM_coefficients_verified')]
header='namespace GPT6CoeffCertified25K\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
(D/'CoeffMasterIndex25K.lean').write_text('''import CoeffMasterCore25K
/-! Independent exact candidate index-support check, 4991 entries. -/
'''+header+ind+nd+'\n#print axioms all_4991_indices_cover_every_supported_coefficient\n#print axioms allIndices_nodup\nend GPT6CoeffCertified25K\n')
pos=s[s.index('/-- Pure integer data check that EVERY positive entry'):s.index('/-- Independent check of EVERY negative')]
(D/'CoeffMasterPos25K.lean').write_text('''import CoeffMasterCore25K
import CMHorner25KData
/-! Independent exact positive Fourier coefficient sparse-data check. -/
'''+header+pos+'\n#print axioms complete_positive_list_matches_horner_certificate\nend GPT6CoeffCertified25K\n')
neg=s[s.index('/-- Independent check of EVERY negative'):s.index('/-- The arithmetic-support index List')]
(D/'CoeffMasterNeg25K.lean').write_text('''import CoeffMasterCore25K
import CMHorner25KData
/-! Independent exact negative Fourier coefficient sparse-data check. -/
'''+header+neg+'\n#print axioms complete_negative_list_matches_horner_certificate\nend GPT6CoeffCertified25K\n')
release='''import CoeffMasterIndex25K
import CoeffMasterPos25K
import CoeffMasterNeg25K
/-! PRODUCTION exact full 4991 actual CM integer coefficient table,
separately verified sparse positive/negative data Lists and residue
support. No untrusted values or numeric axioms are admitted. -/
#print axioms GPT6CoeffCertified25K.all_4991_executable_CM_coefficients_verified
#print axioms GPT6CoeffCertified25K.all_4991_indices_cover_every_supported_coefficient
#print axioms GPT6CoeffCertified25K.complete_positive_list_matches_horner_certificate
#print axioms GPT6CoeffCertified25K.complete_negative_list_matches_horner_certificate
'''
(D/'CoeffMasterAll25K.lean').write_text(release)
for name in ['CoeffMasterCore25K','CoeffMasterIndex25K','CoeffMasterPos25K','CoeffMasterNeg25K','CoeffMasterAll25K']:
 print('GENERATED',name,(D/(name+'.lean')).stat().st_size)
