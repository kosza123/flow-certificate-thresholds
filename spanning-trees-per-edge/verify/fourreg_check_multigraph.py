# Referee check for v2.2, Proposition prop:fourreg, on MULTIGRAPHS (digons, cut vertices, bipartite case),
# plus the constants quoted in Remark rem:fourreg and the medial-of-square-grid sentence.
# Multigraph = list of edges (u,v); planar rotation system obtained by subdividing every edge.
import math, sys, itertools
import numpy as np, networkx as nx, sympy as sp
from mpmath import mp, mpf, catalan, log as mlog, exp as mexp, sqrt as msqrt, pi as mpi
import scipy.sparse as sps, scipy.sparse.linalg as spl

mp.dps = 30
C = catalan
L27 = mlog(mpf(27)/8)
print("== constants ==")
print("sqrt(27/8)          =", mp.nstr(msqrt(mpf(27)/8), 12))
print("exp(2C/pi)          =", mp.nstr(mexp(2*C/mpi), 12))
base = mexp((L27 - mpf(2)/81)/2)
print("exp((log(27/8)-2/81)/2) =", mp.nstr(base, 12))
print("fraction of gap, bases:", mp.nstr((msqrt(mpf(27)/8)-base)/(msqrt(mpf(27)/8)-mexp(2*C/mpi)), 6),
      " logs:", mp.nstr((mpf(1)/81)/(L27/2-2*C/mpi), 6))
print("4C/pi               =", mp.nstr(4*C/mpi, 12))
print("log(27/8)-2/81      =", mp.nstr(L27-mpf(2)/81, 12), " difference to 4C/pi =", mp.nstr(L27-mpf(2)/81-4*C/mpi, 6))
# tail-sum claim: 2(n-1)*max(2n^2 e^{-(K+1)/(2n^2)}, 2.4, 1)/(K+1) <= 1 with K=n^4
worst = max(2*(n-1)*max(2*n*n*math.exp(-(n**4+1)/(2*n*n)), 2.4, 1.0)/(n**4+1) for n in range(2, 2000))
print("max over 2<=n<2000 of the tail-sum bound:", round(worst, 4))

def rotation(edges, nv):
    """planar rotation system of a loopless multigraph via subdivision; darts are (edge, 0|1), 0 = u->v."""
    H = nx.Graph()
    for i, (u, v) in enumerate(edges):
        H.add_edge(('v', u), ('e', i)); H.add_edge(('v', v), ('e', i))
    ok, emb = nx.check_planarity(H); assert ok
    rot = {}
    for x in range(nv):
        order = [w[1] for w in emb.neighbors_cw_order(('v', x))]
        outs = []
        for i in order:
            u, v = edges[i]
            outs.append((i, 0) if u == x else (i, 1))
        for j, d in enumerate(outs):
            rot[d] = outs[(j+1) % len(outs)]
    return rot

def faces(edges, nv):
    rot = rotation(edges, nv)
    darts = [(i, s) for i in range(len(edges)) for s in (0, 1)]
    seen, F = set(), []
    for d in darts:
        if d in seen: continue
        L, x = 0, d
        while x not in seen:
            seen.add(x); L += 1
            x = rot[(x[0], 1-x[1])]
        F.append(L)
    return F

def head(edges, d): u, v = edges[d[0]]; return v if d[1] == 0 else u
def tail(edges, d): u, v = edges[d[0]]; return u if d[1] == 0 else v

def nbB(edges):
    darts = [(i, s) for i in range(len(edges)) for s in (0, 1)]
    idx = {d: j for j, d in enumerate(darts)}
    B = np.zeros((len(darts),)*2)
    for d in darts:
        for e in darts:
            if tail(edges, e) == head(edges, d) and e != (d[0], 1-d[1]): B[idx[d], idx[e]] = 1
    return B

def adj(edges, nv):
    A = np.zeros((nv, nv))
    for u, v in edges: A[u, v] += 1; A[v, u] += 1
    return A

def logtau(edges, nv, exact):
    A = adj(edges, nv); Lp = np.diag(A.sum(1)) - A
    if exact:
        return math.log(int(sp.Matrix(Lp[1:, 1:].astype(int).tolist()).det(method='bareiss')))
    M = sps.csc_matrix(Lp[1:, 1:]); lu = spl.splu(M)
    return float(np.sum(np.log(np.abs(lu.U.diagonal()))))

def test(name, edges, nv, exact=True, first_ineq=True, kmax=10):
    A = adj(edges, nv)
    assert all(A.sum(1) == 4), name
    assert nx.is_connected(nx.MultiGraph(edges)), name
    n = nv; F = faces(edges, nv)
    assert len(F) == n+2 and sum(F) == 4*n, (name, len(F), sum(F))
    lt = logtau(edges, nv, exact)
    face = sum(2*3.0**(-l) for l in F)
    b2 = n*math.log(27/8) - face + 3*math.log(n) + 2
    b3 = n*(math.log(27/8) - 2/81) + 3*math.log(n) + 2
    lam = np.linalg.eigvalsh(A)
    roots = []
    for l in lam:
        s = np.sqrt(complex(l*l-12)); roots += [(l+s)/2, (l-s)/2]
    ok_tr, ok_face = True, True
    if kmax:
        B = nbB(edges); P = np.eye(len(B))
        for k in range(1, kmax+1):
            P = P @ B; Nk = np.trace(P)
            pred = n*(1+(-1)**k) + sum(r**k for r in roots).real
            ok_tr &= abs(Nk-pred) < 1e-6*max(1, Nk)
            ok_face &= Nk >= 2*k*F.count(k) - 1e-9
    b1 = None
    if first_ineq:   # first inequality with K=n^4, sum of N_k/(k 3^k) via the trace formula
        K = n**4; k = np.arange(1, K+1)
        S = np.sum(n*(1+(-1.0)**k)/(k*3.0**k))
        for r in roots:
            z = r/3
            S += np.sum((z**k/k)).real if abs(z) < 1 else (np.sum(1.0/k) if abs(z-1) < 1e-12 else np.sum(z**k/k).real)
        b1 = n*math.log(27/8) - S + 3*math.log(n) + 2
    bip = min(lam) < -4+1e-9
    print(f"{name:26s} n={n:4d} faces={sorted(set(F))} logtau={lt:10.4f} b1={'-' if b1 is None else f'{b1:10.4f}'}"
          f" b2={b2:10.4f} b3={b3:10.4f} ok={(b1 is None or lt <= b1) and lt <= b2 <= b3} bip={bip}"
          f" trace={ok_tr if kmax else '-'} Nk>=2kf_k={ok_face if kmax else '-'}")
    return lt, face, n

print("== multigraph tests (rotation system from subdivision; Euler checked) ==")
test("dipole (4 parallel edges)", [(0, 1)]*4, 2)
for n in (3, 4, 5, 6, 7):
    test(f"doubled cycle C{n}", [(i, (i+1) % n) for i in range(n)]*2, n)
# triangle with doubled edges plus ... : 'doubled path closed' variants; cut vertex example:
def subdiv_glue(e1, n1, e2, n2):
    """subdivide edge 0 of G1 and of G2 by new vertices, identify them -> 4-regular, cut vertex"""
    (a, b) = e1[0]; (c, d) = e2[0]
    w = n1 + n2
    E = [(a, w), (w, b)] + list(e1[1:]) + [(c+n1, w), (w, d+n1)] + [(x+n1, y+n1) for x, y in e2[1:]]
    return E, n1+n2+1
octa = list(nx.octahedral_graph().edges())
E, nv = subdiv_glue(octa, 6, octa, 6); test("two octahedra, cut vertex", E, nv)
E, nv = subdiv_glue([(0, 1)]*4, 2, octa, 6); test("dipole+octa, cut vertex", E, nv)
def medial_multi(P):
    ok, emb = nx.check_planarity(P); idx = {}
    for u, v in P.edges(): idx[frozenset((u, v))] = len(idx)
    seen, E = set(), []
    for u, v in emb.edges():
        if (u, v) in seen: continue
        f = emb.traverse_face(u, v, mark_half_edges=seen)
        for i in range(len(f)):
            e1 = idx[frozenset((f[i], f[(i+1) % len(f)]))]; e2 = idx[frozenset((f[(i+1) % len(f)], f[(i+2) % len(f)]))]
            E.append((e1, e2))
    return E, len(idx)
for L in (2, 3, 4):
    E, nv = medial_multi(nx.convert_node_labels_to_integers(nx.grid_2d_graph(L, L)))
    test(f"medial(grid {L}x{L}) multigraph", E, nv)
E, nv = medial_multi(nx.icosahedral_graph()); test("medial(icosahedron)", E, nv, first_ineq=False)

print("== medial graphs of L x L square grids (planar multigraphs with 4 corner digons) ==")
print("   L      n   logtau/n   face-bound/n(no log)   4C/pi=", mp.nstr(4*C/mpi, 8), " log(27/8)-2/81=", mp.nstr(L27-mpf(2)/81, 8))
rows = []
for L in (10, 20, 40, 80, 160):
    E, nv = medial_multi(nx.convert_node_labels_to_integers(nx.grid_2d_graph(L, L)))
    A = sps.lil_matrix((nv, nv))
    for u, v in E: A[u, v] += 1; A[v, u] += 1
    A = A.tocsr(); deg = np.asarray(A.sum(1)).ravel(); assert np.all(deg == 4)
    Lp = (sps.diags(deg) - A).tocsc()[1:, 1:]
    lu = spl.splu(Lp, permc_spec='COLAMD')
    lt = float(np.sum(np.log(np.abs(lu.U.diagonal()))))
    F = faces(E, nv) if L <= 40 else None
    if F is None:  # face lengths known in closed form: (L-1)^2+(L-2)^2 squares, 4(L-2) triangles, 4 digons, one 4(L-1)-gon
        F = [4]*((L-1)**2+(L-2)**2) + [3]*(4*(L-2)) + [2]*4 + [4*(L-1)]
    assert len(F) == nv+2 and sum(F) == 4*nv
    fb = math.log(27/8) - sum(2*3.0**(-l) for l in F)/nv
    rows.append((L, nv, lt/nv, fb)); print(f"{L:4d} {nv:6d}   {lt/nv:.6f}   {fb:.6f}")
# Richardson in 1/L (boundary correction ~ 1/L)
(L1, _, a1, _), (L2, _, a2, _) = rows[-2], rows[-1]
print("Richardson extrapolation of logtau/n in 1/L from L=80,160:", round((L2*a2-L1*a1)/(L2-L1), 6))
