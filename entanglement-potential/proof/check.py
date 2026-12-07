"""复跑：python check.py。仅依赖 NumPy、mpmath，日志写回脚本同目录。"""
from collections import defaultdict
from pathlib import Path

import mpmath as mp
import numpy as np


SEED = 230710386
COUNT = 120
TOL = 1e-10
rng = np.random.default_rng(SEED)
worst = defaultdict(float)
counts = defaultdict(int)
eye = np.eye
eig = np.linalg.eigvalsh
J = np.array([[0., 1.], [-1., 0.]])
B = np.block([[eye(2), eye(2)], [-eye(2), eye(2)]]) / np.sqrt(2)
PT = np.diag([1., 1., 1., -1.])
omega = np.kron(eye(2), J)


def check(label, value):
    err = float(np.max(np.abs(value)))
    if not np.isfinite(err) or err >= TOL:
        raise AssertionError(f"{label} 误差 {err:.16g}")
    worst[label] = max(worst[label], err)
    counts[label] += 1


def leq(label, x, y):
    check(label, np.maximum(np.asarray(x) - y, 0))


def realify(m):
    return np.kron(m.real, eye(2)) - np.kron(m.imag, J)


def unitary(n):
    z = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
    return np.linalg.qr(z)[0]


def pure(n):
    r = rng.uniform(0, .8, n)
    d = np.exp(np.column_stack((-2*r, 2*r)).ravel())
    k = realify(unitary(n))
    return (k*d) @ k.T


def cayley(v):
    i = eye(len(v))
    return i - 2*np.linalg.inv(v+i)


def uncayley(z):
    i = eye(len(z))
    return 2*np.linalg.inv(i-z)-i


def sof(v):
    return np.log(eig(v)[len(v)//2:]).sum()/2


def pt_nu(v):
    return min(abs(np.linalg.eigvals(omega @ PT @ v @ PT)))


def s2(r):
    d = np.exp([r, -r, -r, r])
    return (B*d) @ B.T


def uv(alpha):
    return np.array([[alpha, 0], [0, 1], [1, 0], [0, alpha]])


def common_tests():
    v = pure(4)
    a, b, d = v[:4, :4], v[:4, 4:], v[4:, 4:]
    vc = a-b @ np.linalg.solve(d+eye(4), b.T)
    check("Cayley 主块与纯性", cayley(vc)-cayley(v)[:4, :4])
    check("Cayley 主块与纯性", vc @ omega @ vc-omega)
    check("Cayley 逆与谱代价", uncayley(cayley(v))-v)
    check("Cayley 逆与谱代价", sof(v)-np.arctanh(np.abs(eig(cayley(v)))).sum()/2)
    leq("约化 SOF 与纯态纠缠上界", sof(vc), sof(v))
    leq("约化 SOF 与纯态纠缠上界", -np.log(pt_nu(vc)), sof(vc))
    check("纯态局域熵参数", np.sqrt(np.linalg.det(vc[:2, :2]))-np.cosh(np.log(pt_nu(vc))))
    k = unitary(6)
    t = k[:2, :2]
    f = realify(k)[:4]
    full = eye(12)
    full[:4, :4] = vc
    out = eye(4)+realify(t) @ (vc-eye(4)) @ realify(t).T
    check("任意辅助模与两辅助模", f @ full @ f.T-out)
    e, u = np.linalg.eigh(eye(2)-t @ t.conj().T)
    r = (u*np.sqrt(e)) @ u.conj().T
    rows = realify(np.column_stack((t, r)))
    check("任意辅助模与两辅助模", rows @ rows.T-eye(4))
    full = eye(8)
    full[:4, :4] = vc
    check("任意辅助模与两辅助模", rows @ full @ rows.T-out)

    m = rng.normal(scale=.45, size=(2, 2))
    x = m @ m.T+.6*eye(2)
    y = rng.normal(size=(2, 2))
    y = (y+y.T)/2
    inv = np.linalg.inv(x)
    v = np.block([[x, x@y], [y@x, inv+y@x@y]])
    ind = [0, 2]
    local = v[np.ix_(ind, ind)]
    check("去剪切的局域行列式", np.linalg.det(local)-x[0, 0]*inv[0, 0]-np.linalg.det(x)*y[0, 1]**2)
    r = np.arctanh(2*x[0, 1]/np.trace(x))/2
    pos = s2(r)[np.ix_(ind, ind)]
    check("纯态解纠缠参数", (pos @ x @ pos.T)[0, 1])
    leq("纯态解纠缠参数", 2*abs(r), np.arctanh(abs(x[0, 1])/np.sqrt(x[0, 0]*x[1, 1])))
    lo, hi = eig(x)
    leq("附录 C 谱排序", np.arccosh(np.sqrt(x[0, 0]*inv[0, 0])), np.log(hi/lo)/2)
    check("附录 C 谱排序", sof(np.block([[x, 0*x], [0*x, inv]]))-(abs(np.log(lo))+abs(np.log(hi)))/2)


def family_tests(index):
    r1, r2 = rng.uniform(0, .75, 2)
    a, b = np.exp([-2*r1, -2*r2])
    alpha = np.sqrt(a*b) * (1 if index % 5 == 0 else rng.uniform(-1, 1))
    lam = 0 if index % 7 == 0 else rng.uniform(.05, 1)
    z0 = 1/(a*b)
    aa = (a+lam*alpha**2)*(b+lam*alpha**2)
    z1 = (1+a*lam)*(1+b*lam)/aa
    check("式 (16) 根序恒等式", a*b*(1+a*lam)*(1+b*lam)-aa
          -lam*(a*b-alpha**2)*(a+b+lam*(a*b+alpha**2)))
    v = uv(alpha)
    theta = rng.uniform(-np.pi, np.pi)
    c, s = np.cos(theta), np.sin(theta)
    p = v @ np.array([[c, s], [s, -c]])
    check("G 的向量与等噪声补全", p @ p.T-v @ v.T)
    check("G 的向量与等噪声补全", p.T @ p-(1+alpha**2)*eye(2))
    pi = np.diag([a, 1/a, 1/b, b])
    check("纯态平衡分束输出", pt_nu(B@pi@B.T)-np.exp(-r1-r2))
    sig = B @ (pi+lam*v@v.T) @ B.T
    for z in [z0, z1, (z0+z1)/2, np.exp(rng.uniform(-1, 3))]:
        r = np.log(z)/4
        transform = s2(r)
        var = transform @ sig @ transform.T
        pre = B.T @ PT @ var @ PT @ B
        q = pre[np.ix_([0, 2], [0, 2])]
        p = pre[np.ix_([1, 3], [1, 3])]
        vec = np.array([alpha, 1])
        scale = np.diag(np.exp([r, -r]))
        for block, diag in [(q, [a, 1/b]), (p, [b, 1/a])]:
            check("部分转置两块", block-scale@(np.diag(diag)+lam*np.outer(vec, vec))@scale)
        check("式 (16) 二次因式", np.linalg.det(q@p-eye(2))+aa/z*(z-z0)*(z-z1))
        check("部分转置辛谱", pt_nu(var)**2-min(np.linalg.eigvals(q@p)).real)
        if z in (z0, z1):
            check("PPT 端点", pt_nu(var)-1)


def rot(theta):
    c, s = np.cos(theta), np.sin(theta)
    return np.array([[c, s], [-s, c]])


def multiplier_tests(index):
    # 在乘子的不同核维数上独立组成 M 和噪声，再作无源基变换。
    single = index % 2 == 0
    k = rng.uniform(.05, 1) if single else 1
    d1 = rng.uniform(.02, .7)
    d2 = d1 if index % 3 else d1+rng.uniform(.1, .6)
    t = rng.choice([-1, 1])*np.sqrt(d1*(1+d2))
    o = rot(rng.uniform(-3, 3))
    h = o @ np.diag([d1, d2]) @ o.T
    mpair = np.block([[h+eye(2), t*J], [-t*J, h]])
    beta = -t/(1+d2)
    p = rng.normal(size=(2, 3))
    if d1 != d2:
        p[1] = 0
    p = o @ p
    fprime = np.vstack([beta*J@p, p])
    check("Schur 核平面", mpair@fprime)
    scale = np.diag([1, np.sqrt(k), 1, np.sqrt(k)])
    m = scale @ mpair @ scale
    f = np.linalg.solve(scale, fprime)
    n = f @ f.T
    check("损耗前后互补", m@n)
    check("损耗前后互补", m[:2, :2]-m[2:, 2:]-np.diag([1, k]))
    r1 = rng.uniform(.1, .75)
    r2 = 0 if single else (r1 if index % 5 == 0 else rng.uniform(.04, r1))
    d = np.diag(np.exp([-r1, -r2, r1, r2]))
    pi = d@d
    sig = pi+d@n@d
    gd = d @ np.linalg.inv(eye(4)+pi)
    y = np.linalg.solve(gd, m) @ np.linalg.inv(gd)/4
    slack = cayley(sig)-cayley(pi)
    check("Cayley 松弛与乘子", slack-2*np.linalg.solve(eye(4)+pi, sig-pi)@np.linalg.inv(eye(4)+sig))
    check("Cayley 松弛与乘子", y@slack)
    check("Cayley 松弛与乘子", y[:2, :2]-y[2:, 2:]-np.diag([np.cosh(r1)**2, k*np.cosh(r2)**2]))
    out = scale@sig@scale+eye(4)-scale@scale
    check("真空损耗保持最优纯部分", out-pi-d@fprime@fprime.T@d)
    physical = d @ fprime
    lab = np.stack([physical[0], physical[2], -physical[3], physical[1]])
    alpha = -beta*np.exp(-r1-r2)
    check("归一化核到物理噪声平面", lab[[0, 3]]-alpha*lab[[2, 1]])

    # k=0 时 h22>0 与 h22=0 两种 Schur 端点。
    h22 = rng.uniform(.2, .9) if index % 2 else 0.
    cross = rng.normal(scale=.3, size=2) if h22 else np.zeros(2)
    coupling = cross[0]*eye(2)+cross[1]*J
    h11 = cross@cross/h22 if h22 else 0.
    m0 = np.block([[np.diag([1+h11, h11]), coupling], [coupling.T, h22*eye(2)]])
    val, vec = np.linalg.eigh(m0)
    kernel = vec[:, np.abs(val)<1e-12]
    check("零透射率核的压缩分量", kernel[0])


def reconstruction(index):
    r = rng.uniform(.1, .7)
    alpha = rng.uniform(.15, .95)*np.exp(-r)
    theta = rng.uniform(-3, 3)
    k = rng.uniform(.12, 1)
    # 构造输入后只向反解公式提供其噪声因子，不提供原旋转或透射率。
    a = rng.normal(size=(2, 2 if index % 2 else 1))
    rotated = uv(alpha) @ a
    rotated[2:] /= np.sqrt(k)
    f = rotated.copy()
    f[2:] = rot(theta).T @ rotated[2:]
    x, p, y, z = f
    if np.linalg.matrix_rank(f[2:]) == 2:
        U, V = np.linalg.solve(f[2:].T, x)
        s = ((-V*y+U*z)@p)/(p@p)
        u, v = np.array([U, V])/np.sqrt(s)
        pre = eye(2)
    else:
        pre = rot(np.arctan2(z[0], y[0]))
        y, z = pre @ f[2:]
        xx, pp = (x@y)/(y@y), (p@y)/(y@y)
        s = min(np.exp(-2*r), abs(xx/pp)) if pp != 0 else np.exp(-2*r)
        u, v = xx/np.sqrt(s), -pp*np.sqrt(s)
    tau = u*u+v*v
    leq("反解透射率及支撑", tau, 1.)
    leq("反解透射率及支撑", s, np.exp(-2*r))
    local = rot(np.arctan2(v, u)) @ pre
    rotate = np.block([[eye(2), np.zeros((2, 2))], [np.zeros((2, 2)), local]])
    loss = np.diag([1, 1, np.sqrt(tau), np.sqrt(tau)])
    out = loss@rotate@f
    check("反解透射率及支撑", out[[0, 3]]-np.sqrt(s)*out[[2, 1]])
    # 补噪后，直接检查去交叉关联和加噪方向。
    basis = rotate.T @ np.linalg.solve(loss, uv(np.sqrt(s)))
    orth = np.linalg.qr(basis)[0]
    noise = f@f.T
    padded = eig(noise)[-1]*orth@orth.T
    leq("补噪去交叉关联", 0, eig(padded-noise)[0])
    after = rotate@padded@rotate.T
    check("补噪去交叉关联", after[np.ix_([0, 2], [1, 3])])


def derivative_tests():
    # 普通双精度差商不足以核对不可微点，改用 65 位算术的右差商。
    mp.mp.dps = 65
    step = mp.mpf("1e-22")
    for r2 in ("0", "0.35", "0.62"):
        r1 = mp.mpf("0.62")
        c1, c2 = mp.tanh(r1), mp.tanh(mp.mpf(r2))
        z = mp.diag([-c1, -c2, c1, c2])
        for _ in range(8):
            a, b, c, d, e, f = map(float, rng.uniform(-1, 1, 6))
            h = mp.matrix([[a,b,d,e], [b,c,e,f], [d,e,-a,-b], [e,f,-b,-c]])
            def cost(m):
                return sum(mp.atanh(abs(w)) for w in mp.eigsy(m, eigvals_only=True))/2
            pred = -a/(1-c1*c1)
            pred += mp.sqrt(mp.mpf(c)**2+mp.mpf(f)**2) if c2 == 0 else -c/(1-c2*c2)
            check("方向导数及简并谱簇", (cost(z+step*h)-cost(z))/step-pred)


def fixed_axis_tests():
    h = np.array([[99, 20], [20, -99]])/101
    sig = np.block([[2.5*eye(2), 2*h], [2*h, 2.5*eye(2)]])
    pi = np.block([[1.25*eye(2), .75*h], [.75*h, 1.25*eye(2)]])
    check("有限 r₀ 反例", pi@omega@pi-omega)
    leq("有限 r₀ 反例", 0, eig(sig-pi)[0])
    check("有限 r₀ 反例", pt_nu(pi)-.5)
    for r in [*rng.uniform(-.4, .8, 15), np.log(2)/2, np.log(3)/2]:
        v = s2(r)@sig@s2(r).T
        a = 2.5*np.cosh(2*r)-198/101*np.sinh(2*r)
        check("有限 r₀ 反例", v[:2, :2]-a*eye(2))
        check("有限 r₀ 反例", pt_nu(v)-(a-np.sqrt(a*a-2.25)))
        if r == np.log(2)/2:
            assert pt_nu(v) < 1
        if r == np.log(3)/2:
            assert pt_nu(v) > 1
        cross = np.array([[0, .75], [.75, 0]])
        vp = np.block([[1.25*eye(2), cross], [cross, 1.25*eye(2)]])
        check("固定轴无解纯态", (s2(r)@vp@s2(r).T)[0, 3]-.75)


def main():
    for index in range(COUNT):
        common_tests()
        family_tests(index)
        multiplier_tests(index)
        reconstruction(index)
    derivative_tests()
    fixed_axis_tests()
    lines = [f"数值抽查通过。随机种子 {SEED}，主体各 {COUNT} 组，绝对误差阈值 {TOL:g}。",
             f"NumPy {np.__version__}，mpmath {mp.__version__}。不等式记录最大正向违例。",
             "项目 | 检查次数 | 最大绝对误差或违例"]
    lines.extend(f"{name} | {counts[name]} | {err:.4e}" for name, err in worst.items())
    lines.append(f"总检查 {sum(counts.values())}，最大误差 {max(worst.values()):.6e}。")
    result = "\n".join(lines)+"\n"
    Path(__file__).with_name("抽查.log").write_text(result, encoding="utf-8")
    print(result, end="")


if __name__ == "__main__":
    main()
