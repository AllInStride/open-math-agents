#!/usr/bin/env python3
"""Find the state-wise linear recurrence of a finite transfer system (the core of a family generator).

Technique (seen in @jleguina's OEIS proofs, re-implemented here): count objects row by row with a state
(last row, extra data). If v_n is the vector of counts W(n, state), then v_{n+1} = T v_n. The minimal
polynomial p of v_0 under T (smallest p with p(T) v_0 = 0) gives a recurrence that holds for EVERY state
at once, which is what makes the Lean induction go through: tables W(1), ..., W(d-1) are checked with
`decide +kernel`, one finite check shows the recurrence for the first window, and induction on n does the
rest. The sequence a(n) = sum of selected states then satisfies the same recurrence, and a conjectured
g.f. can be compared against it before writing any Lean.

Usage as a library:
    from transfer import System, hardin
    sysm = hardin(cols=2, K=3, block_ok=lambda a,b,c,d: len({a,b,c,d}) in (1,3), row_major_new=True)
    rec = sysm.recurrence()      # coefficients [c_0..c_d] with sum c_i v_{n+i} = 0, monic in c_d
CLI demo:  tools/lts/transfer.py demo      (OEIS A210100: expects x^3 - 6x^2 + 7x - 2)
"""
import itertools, sys
from fractions import Fraction


class System:
    def __init__(self, states, init, step, select):
        """states: list; init(s) -> count for n = 0; step(s) -> list of (s', multiplicity) reachable by
        adding one row in front; select(s) -> weight of s in a(n)."""
        self.states, self.init, self.step, self.select = states, init, step, select
        self.idx = {s: i for i, s in enumerate(states)}

    def vectors(self, upto):
        v = [Fraction(self.init(s)) for s in self.states]
        out = [v]
        for _ in range(upto):
            w = [sum(m * v[self.idx[t]] for t, m in self.step(s)) for s in self.states]
            out.append(w)
            v = w
        return out

    def a(self, upto):
        return [int(sum(self.select(s) * x for s, x in zip(self.states, v))) for v in self.vectors(upto)]

    def recurrence(self, max_order=None):
        """Smallest d and monic c with sum_i c_i v_{n+i} = 0 (Krylov dependence)."""
        N = len(self.states)
        max_order = max_order or N
        vs = self.vectors(max_order)
        basis = []   # rows in reduced form: (vector, combination over v_0..v_k)
        for k, v in enumerate(vs):
            vec, comb = list(v), [Fraction(0)] * (k + 1)
            comb[k] = Fraction(1)
            for bv, bc, piv in basis:
                if vec[piv] != 0:
                    f = vec[piv] / bv[piv]
                    vec = [x - f * y for x, y in zip(vec, bv)]
                    comb = [x - f * (bc[i] if i < len(bc) else 0) for i, x in enumerate(comb)]
            nz = next((i for i, x in enumerate(vec) if x != 0), None)
            if nz is None:
                return comb          # sum comb_i v_i = 0, comb_k = 1
            basis.append((vec, comb, nz))
        return None


def hardin(cols, K, block_ok, row_major_new=False, row_ok=lambda r: True):
    """(n+1) X cols arrays over 0..K-1 whose 2 X 2 blocks (a b / c d), rows i, i+1, satisfy block_ok.
    State = (top row, number of values introduced before it) when row_major_new, else (top row, 0).
    W(n, state) counts the n rows below the top row."""
    rows = [r for r in itertools.product(range(K), repeat=cols) if row_ok(r)]

    def compat(r, s):
        return all(block_ok(r[j], r[j + 1], s[j], s[j + 1]) for j in range(cols - 1))

    def rgs(c, r):  # row r keeps values introduced in row major order, c values already introduced
        seen = c
        for x in r:
            if x > seen:
                return None
            seen = max(seen, x + 1)
        return seen

    if row_major_new:
        states = [(r, c) for r in rows for c in range(K + 1) if rgs(c, r) is not None]

        def step(st):
            r, c = st
            c2 = rgs(c, r)
            return [((s, c2), 1) for s in rows if compat(r, s) and rgs(c2, s) is not None]
        return System(states, lambda st: 1, step, lambda st: 1 if st[1] == 0 else 0)
    states = [(r, 0) for r in rows]
    return System(states, lambda st: 1,
                  lambda st: [((s, 0), 1) for s in rows if compat(st[0], s)], lambda st: 1)


def poly_str(c):
    d = len(c) - 1
    terms = []
    for i in range(d, -1, -1):
        if c[i]:
            terms.append(f"{c[i]}*x^{i}" if i else f"{c[i]}")
    return " + ".join(terms)


if __name__ == "__main__":
    if sys.argv[1:] == ["demo"]:
        s = hardin(2, 3, lambda a, b, c, d: len({a, b, c, d}) in (1, 3), row_major_new=True)
        print("A210100 a(0..10):", s.a(10))
        rec = s.recurrence()
        print("state-wise recurrence:", poly_str(rec))
        assert s.a(10)[1:] == [7, 30, 135, 614, 2799, 12766, 58231, 265622, 1211647, 5526990]
        assert [int(x) for x in rec] == [-2, 7, -6, 1]
        print("ok: matches the OEIS data and (1 - x)(1 - 5x + 2x^2)")
    else:
        print(__doc__)
