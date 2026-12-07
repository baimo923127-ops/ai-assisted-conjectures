# 纠缠势猜想证明的 Lean 4 形式化（有限维代数部分）

2026-11-27，Claude 编写。Lean 4.28.0 + Mathlib v4.28.0。共 43 条定理和引理，约 700 行，**没有 `sorry`**，所有主定理只依赖 Lean 的三条标准公理（propext、Classical.choice、Quot.sound）。

本工程对应 `../proof/proof_zh.md`，即 Li 等人猜想 P(σ) = h₀[S(σ)] 的证明。

## 范围：形式化了什么，没形式化什么

**这不是整条定理的完整形式化。** Mathlib 目前没有辛本征值、Williamson 分解、高斯态与高斯 EoF 的定义，也没有半定规划的 KKT 对偶理论。把这些从零搭起来是以月计的工程。本工程形式化的是证明中**全部的有限维代数步骤**，也就是最容易算错、审稿人最想核对的部分。

| proof_zh.md 中的位置 | Lean 定理 | 内容 |
|---|---|---|
| 第 4 节（族 G） | `S2x_eq`，`S2p_eq` | 原文式 (28) 的展开矩阵等于 B·diag(e^r, e^{−r})·Bᵀ（dsh 指出的约定问题） |
| 第 4 节 | `Xr_eq`，`Pr_eq`，`XrPr_eq` | 从物理构造出发（族 G 补噪后的态 → 两模压缩 S₂(r) → 部分转置），证明 x 块与 p 块之积与 Q′P′ 正交相似 |
| 第 4 节 | `omega_sigma_sq` | (Ωσ)² = −(PX ⊕ XP)，即部分转置辛本征值的平方就是 XP 的本征值 |
| 第 4 节 | `det_QP_sub_one`，`root_order_identity`，`z0_le_z1` | det(Q′P′−I) = −(A/z)(z−z₀)(z−z₁)；根序恒等式；α² ≤ ab 时 z₀ ≤ z₁ |
| 第 4 节 | **`G_separable_iff`** | PPT（两本征值都 ≥ 1）⇔ 1/(ab) ≤ e^{4r} ≤ z₁。由此 r₀ = (r₁+r₂)/2 |
| 第 3 节（引理 4） | `det_local_block`，`tanh_sq_re`，`S2_offdiag`，`amgm_tanh` | det V₁ 恒等式；tanh²(2rₑ) = w²/(uv)；S₂ 作用后的非对角元；AM-GM 推出 \|r\| ≤ rₑ |
| 第 2 节（引理 3） | `omega_le_wedge` | (aᵀΩb)² ≤ ‖a‖²‖b‖² − (a·b)²（Lagrange 恒等式加 Plücker 关系） |
| 第 5 节（引理 6） | `multiplier_blocks` | 一阶条件 ⇒ Y_qq − Y_pp = diag(c)，Y_qp + Y_qpᵀ = 0 |
| 第 5 节 | `unit_disk` | r₂ = 0 时，√(a²+b²) + κ₁a + κ₂b ≥ 0 对所有 a、b 成立 ⇒ κ₁² + κ₂² ≤ 1 |
| 第 6 节（引理 7） | **`kernel_in_plane`** | M = [[H+I, tJ], [−tJ, H]] 半正定（Mathlib 的 `PosSemidef`）⇒ 存在 \|β\| < 1，使 ker M ⊆ {q = βJp}。证明不需要把 H 对角化 |
| 第 6 节（情形 I） | `caseI_plane` | 平面 q = βJp 换回物理坐标就是原文的 U_α，且 α² ≤ ab |
| 第 6 节（情形 II，k = 0） | `caseII_k0` | M₀ 半正定 ⇒ 核向量的 q₁ 分量为 0 |
| 第 6 节（情形 II，k > 0） | `rescale_eq`，**`caseII_kpos`** | L·M_k·Lᴴ 恰好是引理 7 的形式；加损耗后噪声落在 q = βJp 内 |

**没有形式化的部分**（仍以人工证明为准，Claude 和 dsh 已分别逐行审过）：
- 高斯态、辛本征值、PPT 判据（Simon）、Werner–Wolf 可分判据等**物理定义与经典定理**。
- 引理 1（辅助模个数）、引理 2（Cayley 变换、Schur 补、交错不等式推出偏迹不增 SOF）、引理 3 中外积算子范数那一步。
- 引理 4 中"参数化覆盖所有纯态"以及"积态加噪声可分"。
- 引理 5（严格凸性与唯一性），以及引理 6 的分析部分：Slater 条件下 KKT 乘子的存在性、谱函数的方向导数。
- 第 7 节的边界极限论证；最后把各引理拼成 P = h₀∘S 的整体逻辑。

**注意（形式化陷阱）**：Lean 只保证证明与写进去的命题相符。上表每条 Lean 命题是否忠实于proof_zh.md，还需要另一方独立核对。

## 构建

```
lake exe cache get      # 下载 Mathlib 缓存
lake build              # 构建全部模块，约 1 分钟
lake env lean Check.lean   # 打印每条主定理依赖的公理
```

## 文件

- `EntPot/FamilyG.lean`：第 4 节（族 G 的可分区间）
- `EntPot/Lemma7.lean`：引理 7
- `EntPot/Algebra.lean`：引理 3、4、6 的代数部分，情形 I，情形 II k = 0
- `EntPot/CaseII.lean`：情形 II k > 0
- `Check.lean`：公理检查
