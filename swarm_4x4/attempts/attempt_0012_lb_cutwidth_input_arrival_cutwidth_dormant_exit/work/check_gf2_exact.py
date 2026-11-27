import random
import numpy as np

# Exact GF(2) test of min_{K_cl <= V_clean} (dim(K_cl) + dim(C_clean / Lambda^2(K_cl)))
# for pcl = 1 (8 vars, 16 outputs a_i ^ b_j) and pcl = 2 (16 vars, 16 outputs a_{i,0}^b_{0,j} + a_{i,1}^b_{1,j})!

def gf2_rank(rows_int, nbits):
    basis = []
    for x in rows_int:
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis), basis

def in_gf2_span(x, basis):
    for b in basis:
        if (x ^ b) < x:
            x ^= b
    return x == 0

# Build wedge map on nvars (pairs (u, v) with u < v -> bit index)
def test_pcl(pcl, trials=5000):
    nvars = 8 * pcl
    pair_idx = {}
    cnt = 0
    for u in range(nvars):
        for v in range(u + 1, nvars):
            pair_idx[(u, v)] = cnt
            cnt += 1
    def wedge_vec(x, y):
        ans = 0
        for u in range(nvars):
            bu = (x >> u) & 1
            yu = (y >> u) & 1
            if not (bu or yu): continue
            for v in range(u + 1, nvars):
                bv = (x >> v) & 1
                yv = (y >> v) & 1
                if (bu & yv) ^ (bv & yu):
                    ans |= (1 << pair_idx[(u, v)])
        return ans

    # C_clean basis (16 forms):
    # Panel p in 0..pcl-1 has A_{i,p} = 8*p + i, B_{p,j} = 8*p + 4 + j
    C_vecs = []
    for i in range(4):
        for j in range(4):
            q = 0
            for p in range(pcl):
                u = 8 * p + i
                v = 8 * p + 4 + j
                q |= (1 << pair_idx[(u, v)])
            C_vecs.append(q)
    _, C_basis = gf2_rank(C_vecs, cnt)
    assert len(C_basis) == 16

    best_sum = 999
    by_k = {}
    for k in range(0, nvars + 1):
        by_k[k] = 999
        for t in range(trials if 0 < k < nvars else 1):
            if k == 0:
                vecs = []
            elif k == nvars:
                vecs = [1 << i for i in range(nvars)]
            else:
                # mix structured + random subspaces!
                if t % 3 == 0:
                    # structured A+B pairs + pure A/B
                    pool = [(1 << i) ^ (1 << (4 + i)) for i in range(4)] + [1 << i for i in range(nvars)]
                    random.shuffle(pool)
                    vecs = pool[:k]
                else:
                    vecs = [random.getrandbits(nvars) for _ in range(k)]
            rk, K_basis = gf2_rank(vecs, nvars)
            # Build Lambda^2(K_basis):
            wedges = []
            for a in range(len(K_basis)):
                for b in range(a + 1, len(K_basis)):
                    wedges.append(wedge_vec(K_basis[a], K_basis[b]))
            w_rk, W_basis = gf2_rank(wedges, cnt)
            # Quotient dim of C modulo W = rk(C + W) - rk(W)
            cw_rk, _ = gf2_rank(W_basis + C_basis, cnt)
            q_dim = cw_rk - w_rk
            tot = rk + q_dim
            if tot < by_k[rk]:
                by_k[rk] = tot
            if tot < best_sum:
                best_sum = tot
    print(f"pcl={pcl}: overall min (k + dim(C / Lambda^2(K))) = {best_sum}")
    print("  by k:", {k: v for k, v in sorted(by_k.items()) if v < 999})

test_pcl(1, 5000)
test_pcl(2, 3000)
