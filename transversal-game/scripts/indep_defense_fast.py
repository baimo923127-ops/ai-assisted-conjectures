"""Claude 独立实现：只依据 证明.md 第 2 节的文字描述实现 O 策略（未参考 verify_defense.py），
枚举 X 的全部走法直到 X 的第 n+1 子，统计 X 获胜次数（应为 0）。用法: python indep_defense.py n"""
import sys, itertools, time
n = int(sys.argv[1])
cells = [(r, c) for r in range(n) for c in range(n)]          # 行优先、列次之
PERMS = [frozenset((i, p[i]) for i in range(n)) for p in itertools.permutations(range(n))]
PM = [sum(1 << (r*n+c) for r, c in T) for T in PERMS]
def has_T(S):
    return any(T <= S for T in PERMS)
def completions(S, occ):
    """S 的空完成格（未被任何一方占有）"""
    if has_T(S): return []
    return [f for f in cells if f not in occ and has_T(S | {f})]
def H(S):
    rs = {r for r, _ in S}; cs = {c for _, c in S}
    return [(r, c) for r in range(n) if r not in rs for c in range(n) if c not in cs]
def is_partial_T(S):
    return len({r for r, _ in S}) == len(S) == len({c for _, c in S})

def o_move(X, O, last_x):
    occ = X | O
    k = len(O) + 1                                  # O 将下第 k 枚
    if k <= n - 2:
        blk = H(O)
        assert not any(x in X for x in blk if x != last_x), "引理1不变量破坏"
        if last_x in blk:
            cand = [x for x in blk if x[0] == last_x[0] and x not in occ]
        else:
            cand = [x for x in blk if x not in occ]
        assert cand, "第1条无落点"
        return cand[0]
    if k == n - 1:
        if is_partial_T(X):
            rs = {r for r, _ in X}; cs = {c for _, c in X}
            d = (next(r for r in range(n) if r not in rs), next(c for c in range(n) if c not in cs))
            if d not in occ: return d
            assert d in O
            return next(x for x in cells if x not in occ)
        blk = H(O); assert len(blk) == 4
        hx = set(H(X))
        pairs = []
        for f in blk:
            g = next(x for x in blk if x[0] != f[0] and x[1] != f[1])
            if f not in occ and g not in occ:
                pairs.append(((f in hx), f, g))
        assert pairs, "第2条无对角空格对"
        pairs.sort()
        return pairs[0][2]
    if k == n:
        th = completions(X, occ)
        assert len(th) <= 2
        if not th: return next(x for x in cells if x not in occ)
        if len(th) == 1: return th[0]
        own = completions(O, occ)
        assert own, "两个威胁但 O 没有空完成格"
        return own[0]
    raise RuntimeError

stats = {"x_win": 0, "o_win": 0, "x_full": 0}
def dfs(X, O, last_x):
    # X 刚落子
    if has_T(X):
        stats["x_win"] += 1; return
    if len(X) == n + 1:
        stats["x_full"] += 1; return
    o = o_move(X, O, last_x)
    O2 = O | {o}
    if has_T(O2):
        stats["o_win"] += 1; return
    occ = X | O2
    if len(X) == n:
        xm = sum(1 << (r*n+c) for r, c in X); om = sum(1 << (r*n+c) for r, c in occ)
        for pm in PM:
            miss = pm & ~xm
            if miss and (miss & (miss - 1)) == 0 and not (miss & om):
                stats["x_win"] += 1; return
        stats["x_full"] += 1; return
    for x in cells:
        if x not in occ:
            dfs(X | {x}, O2, x)

t = time.time()
for x in cells:
    dfs(frozenset({x}), frozenset(), x)
print(f"n={n}: {stats}  {time.time()-t:.1f}s")
