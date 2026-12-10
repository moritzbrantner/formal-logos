import re,sys,os
root=os.getcwd()  # run from the repository root
def imps(m):
    p=os.path.join(root,m.replace('.','/')+'.lean')
    if not os.path.exists(p): return []
    return re.findall(r'^(?:public )?import (TruthCore\.\S+)',open(p).read(),re.M)
prog=set('TruthCore.Causality.'+x for x in 'RootPerfectionExclusion RootPerfectionIntellect GoodFavouring ImpersonalFoundationJoint RootClosure AxiarchicFoundation PurityCriteria AxiarchicGuidance PossibiliaContent AppetiteStandard SimpleUnityCarriage ImitabilityGrounding ImitabilityPlurality SemanticGrounding IntentionalUnity'.split())|{'TruthCore.Modal.MirrorCollapse','TruthCore.Explanation.InquiryClosure'}
for start in sys.argv[1:]:
    seen=set();st=[start]
    while st:
        m=st.pop()
        for i in imps(m):
            if i not in seen: seen.add(i); st.append(i)
    print(start, len(seen), sorted(seen&prog))
