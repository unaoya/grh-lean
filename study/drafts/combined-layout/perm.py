import sys, pickle, itertools
M = pickle.load(open(f"matrix_{sys.argv[1]}.pkl","rb"))
for grp in sys.argv[2:]:
    ts=grp.split(",")
    res=[]
    for p in itertools.permutations(ts):
        b=sum(M[(p[i],p[j])] for i in range(len(p)) for j in range(i+1,len(p)))
        res.append((b,p))
    res.sort(); print(grp, "now", [x for x in res if x[1]==tuple(ts)][0][0], "best", res[:3])
