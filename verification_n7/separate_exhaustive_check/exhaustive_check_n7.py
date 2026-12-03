# A separate exhaustive check of the size-7 instance, written from the definition only (no code shared with the other programs).
import sys, itertools, time
import numpy as np
def read(path):
    L={'man':{}, 'woman':{}, 'dog':{}}
    for line in open(path, encoding='utf-8'):
        line=line.strip()
        if not line or line.startswith('#'): continue
        head, rest = line.split(':')
        kind, idx = head.split()
        L[kind][int(idx)] = [int(x) for x in rest.split()]
    return L
def check(L, n=7):
    for kind in L:
        assert sorted(L[kind])==list(range(n))
        for i in range(n): assert sorted(L[kind][i])==list(range(n)), (kind,i)
    rm=np.zeros((n,n),int); rw=np.zeros((n,n),int); rd=np.zeros((n,n),int)
    for i in range(n):
        for pos,x in enumerate(L['man'][i]): rm[i][x]=pos      # man i ranks woman x
        for pos,x in enumerate(L['woman'][i]): rw[i][x]=pos    # woman i ranks dog x
        for pos,x in enumerate(L['dog'][i]): rd[i][x]=pos      # dog i ranks man x
    perms=np.array(list(itertools.permutations(range(n))))    # tau[t][w] = dog of woman w
    T=len(perms)
    tinv=np.argsort(perms,axis=1)                              # tinv[t][d] = woman holding dog d
    # woman w strictly prefers dog d to her own dog, for every tau
    Wp=[[rw[w][d] < rw[w][perms[:,w]] for d in range(n)] for w in range(n)]
    stable=0; total=0
    for sigma in itertools.permutations(range(n)):             # sigma[m] = woman of man m
        sinv=[0]*n
        for m,w in enumerate(sigma): sinv[w]=m
        sinv=np.array(sinv)
        blocked=np.zeros(T,bool)
        manof=[sinv[tinv[:,d]] for d in range(n)]              # man of dog d, for every tau
        for m in range(n):
            better=[w for w in range(n) if rm[m][w] < rm[m][sigma[m]]]
            if not better: continue
            for d in range(n):
                dp = rd[d][m] < rd[d][manof[d]]                # dog d strictly prefers m to its man
                if not dp.any(): continue
                for w in better:
                    blocked |= (Wp[w][d] & dp)
        stable += int((~blocked).sum()); total += T
    return total, stable
if __name__=='__main__':
    L=read(sys.argv[1]); t=time.time()
    tot,st=check(L); print('instance: matchings',tot,'weakly stable',st,'time %.0fs'%(time.time()-t))
    L2={k:{i:list(v) for i,v in L[k].items()} for k in L}
    L2['man'][0][0],L2['man'][0][1]=L2['man'][0][1],L2['man'][0][0]
    t=time.time(); tot,st=check(L2); print('control (man 0 first two swapped): matchings',tot,'weakly stable',st,'time %.0fs'%(time.time()-t))
