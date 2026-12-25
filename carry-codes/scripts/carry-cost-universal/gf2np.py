import numpy as np
# GF(2) linear algebra on packed uint64 rows (numpy)
def pack(bits_rows, nbits):
    """bits_rows: uint8 array (R, nbits) of 0/1 -> (R, W) uint64"""
    R = bits_rows.shape[0]
    W = (nbits + 63) // 64
    pad = np.zeros((R, W * 64), dtype=np.uint8)
    pad[:, :nbits] = bits_rows
    b = np.packbits(pad, axis=1, bitorder='little')
    return np.ascontiguousarray(b).view('<u8').reshape(R, W).astype(np.uint64)

def echelon(M, nbits):
    """In-place reduced echelon; returns (M_reduced_rows, pivots list)."""
    M = M.copy()
    R, W = M.shape
    r = 0
    piv = []
    for col in range(nbits):
        if r >= R: break
        w, b = divmod(col, 64)
        bit = np.uint64(1) << np.uint64(b)
        colv = (M[r:, w] & bit) != 0
        idx = np.nonzero(colv)[0]
        if idx.size == 0: continue
        p = r + idx[0]
        if p != r:
            M[[r, p]] = M[[p, r]]
        rows = np.nonzero((M[:, w] & bit) != 0)[0]
        rows = rows[rows != r]
        if rows.size:
            M[rows] ^= M[r]
        piv.append(col)
        r += 1
    return M[:r], piv

def reduce_vec(Mred, piv, v):
    v = v.copy()
    for i, col in enumerate(piv):
        w, b = divmod(col, 64)
        if (int(v[w]) >> b) & 1:
            v ^= Mred[i]
    return v
