import re,json,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
J=json.load(open(D/'coarse_grid_candidate.json'))
R=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201')
S='100000000000000000000000000000000000'
res=[]
for i in J['nodes']:
    src=(R/f'RealNodePair_{i//8:03}.lean').read_text()
    m=re.search(r'theorem real_node_pair_'+str(i).zfill(3)+r'\s*:\s*(.*?)\s*:= by',src,flags=re.S)
    if not m:raise RuntimeError(('node_theorem_not_found',i))
    z=m.group(1)
    matches=re.findall(r'\(\(\((\d+)/'+S+r':ℚ\):ℝ\)\)',z)
    if len(matches)!=2:
        print('FAIL',i,'len',len(matches),'excerpt',z[-500:]);raise SystemExit(1)
    res.append([i,int(matches[0]),int(matches[1])])
for k in range(21):
    src=(pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_SHORT_GRID_20261201_1526')/f'CoarseHorner_{k:02}.lean').read_text()
    ql=int(re.search(r'sparseNodeLower\s+CertificateS\s+(\d+)',src).group(1))
    qh=int(re.search(r'sparseNodeUpper\s+CertificateS\s+(\d+)',src).group(1))
    assert ql==res[k+1][1],(k,'positive',ql,res[k+1][1])
    assert qh==res[k][2],(k,'negative',qh,res[k][2])
print('Q_BRACKETS_PARSED_AND_42_HORNER_NUMBERS_MATCH',len(res),'distinct_nodes')
print('SAMPLE',res[0],res[1],res[-1])
(D/'coarse_q_nodes.json').write_text(json.dumps(res,indent=2))
