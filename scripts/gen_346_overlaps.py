#!/usr/bin/env python3
"""Generate the explicit reduction certificate for the 47 overlaps of the 346 rewriting system.

Reads the pinned certificates/id204.json, rebuilds the 29 monic rules exactly as the upstream
verifier does, and for every overlap records the reduction steps (rule, left, right, coefficient).
The output is Lean data; Lean re-checks every identity and every order bound in the kernel,
so this script is an untrusted search oracle only.
"""
import json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
spec = json.loads((ROOT / 'upstream/manifest.json').read_text())
data = json.loads((ROOT / '.cache/upstream' / spec['commit'] / 'certificates/id204.json').read_text())
P = lambda s: tuple(s.split())
A = [[f'{a}{i}' for i in range(n)] for a, n in zip('xyz', (3, 4, 6))]
arrows = sum(A, [])
idx = {a: i for i, a in enumerate(arrows)}
W = [P(w) for w in data['potential']]
rank = {a: i for i, a in enumerate(data['order_increasing'])}
def key(w): return len(w), tuple(rank[a] for a in reversed(w))
def add(p, f, c=1, left=(), right=()):
    for w, b in f.items():
        v = left + w + right
        p[v] = p.get(v, 0) + c * b
        if not p[v]: del p[v]
G, H = [], []
for i, h, s, sign, corr, _ in data['rows']:
    h = P(h); p = {}
    if i <= len(arrows):
        from collections import Counter
        p = dict(Counter(w[j+1:] + w[:j] for w in W for j in range(3) if w[j] == s))
    else:
        j, k, l = s
        a, b = H[j-1], H[k-1]
        add(p, G[j-1], right=b[l:]); add(p, G[k-1], -1, left=a[:-l])
        for c, u, jj, v in corr:
            add(p, G[jj-1], c, P(u), P(v))
    assert max(p, key=key) == h and p[h] == sign
    H.append(h); G.append({w: sign * c for w, c in p.items()})

def reduce_steps(p):
    p = dict(p); steps = []
    while p:
        w = max(p, key=key); c = p[w]
        for i, h in enumerate(H):
            pos = next((j for j in range(len(w) - len(h) + 1) if w[j:j+len(h)] == h), None)
            if pos is not None:
                add(p, G[i], -c, w[:pos], w[pos+len(h):])
                steps.append((i, w[:pos], w[pos+len(h):], c))
                break
        else:
            raise SystemExit('overlap does not reduce to zero')
    return steps

def enc(w): return '[' + ','.join(str(idx[a]) for a in w) + ']'
out = []
count = 0
for i, a in enumerate(H):
    for j, b in enumerate(H):
        for t in range(len(a)):
            k, hk0 = a[:t], a[t:]
            if not (len(hk0) < len(b) and b[:len(hk0)] == hk0 and hk0): continue
            hk1 = b[len(hk0):]
            # rhs(r1)*hk1 - k*rhs(r2), with rhs = h - G
            p = {}
            rhs1 = {w: -c for w, c in G[i].items() if w != a}
            rhs2 = {w: -c for w, c in G[j].items() if w != b}
            add(p, rhs1, right=hk1); add(p, rhs2, -1, left=k)
            steps = reduce_steps(p)
            count += 1
            body = ', '.join(f'({n}, {enc(l)}, {enc(r)}, {c})' for n, l, r, c in steps)
            out.append(f'  (({i}, {j}, {t}), [{body}])')
print(f'-- {count} overlaps', file=sys.stderr)
print('def overlapCert346 : List ((ℕ × ℕ × ℕ) × List (ℕ × List ℕ × List ℕ × ℤ)) := [')
print(',\n'.join(out))
print(']')

# Expansion of every rule relation in terms of the 13 cyclic derivatives (generator = arrow index).
from collections import defaultdict
EXP = []
for n, (i, h, s, sign, corr, _) in enumerate(data['rows']):
    e = defaultdict(int)
    if i <= len(arrows):
        e[(idx[s], (), ())] += 1
    else:
        j, k, l = s
        a, b = H[j-1], H[k-1]
        for (g, L, R), c in EXP[j-1].items(): e[(g, L, R + b[l:])] += c
        for (g, L, R), c in EXP[k-1].items(): e[(g, a[:-l] + L, R)] -= c
        for c0, u, jj, v in corr:
            for (g, L, R), c in EXP[jj-1].items(): e[(g, P(u) + L, R + P(v))] += c0 * c
        e = defaultdict(int, {key_: sign * c for key_, c in e.items()})
    EXP.append({k_: c for k_, c in e.items() if c})
# sanity check against G
for n in range(29):
    p = {}
    for (g, L, R), c in EXP[n].items():
        a = arrows[g]
        d = {}
        from collections import Counter
        d = dict(Counter(w[j+1:] + w[:j] for w in W for j in range(3) if w[j] == a))
        add(p, d, c, L, R)
    assert p == G[n], n
print('def ruleCert346 : List (List (ℕ × List ℕ × List ℕ × ℤ)) := [')
print(',\n'.join('  [' + ', '.join(f'({g}, {enc(L)}, {enc(R)}, {c})' for (g, L, R), c in EXP[n].items()) + ']' for n in range(29)))
print(']')
