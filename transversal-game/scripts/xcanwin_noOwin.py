# 变体：O 成横截不结束游戏（用于核对证明.md 第7节命题）
"""方格横截游戏（Guan, arXiv:2608.13501）：X 能否在至多 k 枚 X 子内强制获胜。
规则：X 先手，双方轮流占空格；先占满一个横截（每行每列恰一格的 n 个格）者胜；O 也可以赢。
XCanWin 按 Guan 的 Lean 定义（Game.lean）逐字翻译：
  XCanWin(0,p)   = HasT(p.X)
  XCanWin(k+1,p) = HasT(p.X) or ∃c 空: HasT(X+c) or (存在空格 and ∀c' 空: not HasT(O+c') and XCanWin(k, X+c, O+c'))
用法: python xcanwin.py n k
"""
import sys, itertools, time
sys.setrecursionlimit(10000)

def solve(n, K):
    N = n * n
    perms = [sum(1 << (i * n + p[i]) for i in range(n)) for p in itertools.permutations(range(n))]
    full = (1 << N) - 1
    def hasT(m):
        for pm in perms:
            if pm & m == pm:
                return True
        return False
    memo = {}
    def xcw(k, X, O):
        key = (X, O, k)
        if key in memo:
            return memo[key]
        if hasT(X):
            memo[key] = True; return True
        if k == 0:
            memo[key] = False; return False
        res = False
        free = full & ~(X | O)
        c_bits = free
        while c_bits and not res:
            c = c_bits & -c_bits; c_bits ^= c
            X2 = X | c
            if hasT(X2):
                res = True; break
            free2 = free & ~c
            if not free2:
                continue
            ok = True
            d_bits = free2
            while d_bits:
                d = d_bits & -d_bits; d_bits ^= d
                O2 = O | d
                if not xcw(k - 1, X2, O2):
                    ok = False; break
            if ok:
                res = True
        memo[key] = res
        return res
    t = time.time()
    r = xcw(K, 0, 0)
    return r, len(memo), time.time() - t

if __name__ == "__main__":
    n, K = int(sys.argv[1]), int(sys.argv[2])
    r, m, dt = solve(n, K)
    print(f"n={n} k={K} (ply {2*K-1}): XCanWin={r}  memo={m}  {dt:.1f}s", flush=True)
