# Check of Section 11 (4-regular planar graphs) on simple 4-regular plane graphs: antiprisms and medial graphs of polyhedra.
# Multigraphs are covered by fourreg_check_multigraph.py.
import numpy as np, networkx as nx, math, sympy as sp
L27=math.log(27/8)
def logtau_exact(G):
    L=nx.laplacian_matrix(G,nodelist=sorted(G)).toarray()
    M=sp.Matrix(L[1:,1:].tolist()); return math.log(int(M.det(method='bareiss')))
def faces(G):
    ok,emb=nx.check_planarity(G); assert ok
    seen=set(); F=[]
    for u,v in emb.edges():
        if (u,v) in seen: continue
        f=emb.traverse_face(u,v,mark_half_edges=seen); F.append(len(f))
    return F
def nb_traces(G,K):
    darts=[(u,v) for u,v in G.edges()]+[(v,u) for u,v in G.edges()]
    idx={d:i for i,d in enumerate(darts)}; B=np.zeros((len(darts),)*2)
    for (u,v) in darts:
        for w in G[v]:
            if w!=u: B[idx[(u,v)],idx[(v,w)]]=1
    out=[];P=np.eye(len(darts))
    for k in range(1,K+1): P=P@B; out.append(np.trace(P))
    return out
def antiprism(k):
    G=nx.Graph()
    for i in range(k):
        G.add_edge(('a',i),('a',(i+1)%k)); G.add_edge(('b',i),('b',(i+1)%k))
        G.add_edge(('a',i),('b',i)); G.add_edge(('a',i),('b',(i+1)%k))
    return nx.convert_node_labels_to_integers(G)
def medial(P):
    ok,emb=nx.check_planarity(P); M=nx.Graph(); E=[tuple(sorted(e)) for e in P.edges()]
    seen=set()
    for u,v in emb.edges():
        if (u,v) in seen: continue
        f=emb.traverse_face(u,v,mark_half_edges=seen)
        for i in range(len(f)):
            e1=tuple(sorted((f[i],f[(i+1)%len(f)]))); e2=tuple(sorted((f[(i+1)%len(f)],f[(i+2)%len(f)])))
            M.add_edge(e1,e2)
    return nx.convert_node_labels_to_integers(M)
tests=[('octahedron',nx.octahedral_graph())]+[('antiprism%d'%k,antiprism(k)) for k in (4,5,8,12,20)]
tests+=[('medial(icosahedron)',medial(nx.icosahedral_graph())),('medial(dodecahedron)',medial(nx.dodecahedral_graph()))]
for name,G in tests:
    n=G.number_of_nodes(); assert all(d==4 for _,d in G.degree()) and nx.is_connected(G)
    F=faces(G); assert len(F)==n+2 and sum(F)==4*n
    lt=logtau_exact(G); face=sum(2*3.0**(-l) for l in F)
    bound=n*L27-face+3*math.log(n)+2
    # Ihara-Bass trace identity check and NB_k >= 2k f_k
    K=min(10,max(F)+2); NB=nb_traces(G,K)
    lam=np.linalg.eigvalsh(nx.to_numpy_array(G))
    ok_ib=all(abs(NB[k-1]-(n*(1+(-1)**k)+sum((complex(l/2+np.sqrt(complex(l*l/4-3))))**k+(complex(l/2-np.sqrt(complex(l*l/4-3))))**k for l in lam).real))<1e-6*max(1,NB[k-1]) for k in range(1,K+1))
    ok_face=all(NB[k-1]>=2*k*F.count(k)-1e-9 for k in range(1,K+1))
    print(f"{name:22s} n={n:4d} logtau={lt:9.4f} boundA={bound:9.4f} holds={lt<=bound} | per-vertex logtau/n={lt/n:.5f} vs bound-without-log/n={(n*L27-face)/n:.5f} | IharaBass={ok_ib} NB>=2kf_k={ok_face}")
print('constants: per-edge Lemma A', math.exp((L27-2/81)/2), 'general', math.exp(L27/2), 'conjectured', math.exp(2*0.915965594177219/math.pi))
