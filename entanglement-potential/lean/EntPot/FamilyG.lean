import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Matrix

namespace EntPot

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-! ## A. 族 G 的可分区间（证明.md 第 4 节）

坐标次序 (x₁,x₂,p₁,p₂)。族 G 的态 σ_c、两模压缩 S₂(r)、部分转置都不混合 x 与 p，
所以全部计算在 2×2 的 x 块与 p 块上进行。记 w = e^r，a = e^{-2r₁}，b = e^{-2r₂}。 -/

/-- 平衡分束器在 x（或 p）分量上的矩阵 (1/√2)[[1,1],[-1,1]]。 -/
noncomputable def Bx : M2 := !![1/√2, 1/√2; -1/√2, 1/√2]
/-- 两模互换。 -/
def Sw : M2 := !![0, 1; 1, 0]
/-- 部分转置在 p 块上的作用 p₂ ↦ -p₂。 -/
def Fp : M2 := !![1, 0; 0, -1]
/-- L = diag(w, 1/w)。 -/
noncomputable def Lw (w : ℝ) : M2 := !![w, 0; 0, 1/w]

/-- 原文式 (28) 展开矩阵 S₂(r) 的 x 块：[[cosh r, −sinh r],[−sinh r, cosh r]]，w = e^r。 -/
noncomputable def S2x (w : ℝ) : M2 := !![(w + 1/w)/2, -(w - 1/w)/2; -(w - 1/w)/2, (w + 1/w)/2]
/-- S₂(r) 的 p 块：[[cosh r, sinh r],[sinh r, cosh r]]。 -/
noncomputable def S2p (w : ℝ) : M2 := !![(w + 1/w)/2, (w - 1/w)/2; (w - 1/w)/2, (w + 1/w)/2]

/-- 族 G 补噪后（λ₁ = λ₂ = λ）在分束器之前的 x 块：diag(a, 1/b) + λ(α,1)(α,1)ᵀ。 -/
noncomputable def Xd (a b lam al : ℝ) : M2 := !![a + lam*al^2, lam*al; lam*al, 1/b + lam]
/-- 同一态的 p 块：diag(1/a, b) + λ(1,α)(1,α)ᵀ（原文 π_d 的 p 分量与噪声向量 (0,1,0,α)）。 -/
noncomputable def Pd (a b lam al : ℝ) : M2 := !![1/a + lam, lam*al; lam*al, b + lam*al^2]

/-- 证明.md 第 4 节的 Q′ = L[diag(a,1/b)+λvvᵀ]L，v=(α,1)。-/
noncomputable def Qp (a b lam al w : ℝ) : M2 :=
  !![(a + lam*al^2)*w^2, lam*al; lam*al, (1/b + lam)/w^2]
/-- P′ = L[diag(b,1/a)+λvvᵀ]L。-/
noncomputable def Pp (a b lam al w : ℝ) : M2 :=
  !![(b + lam*al^2)*w^2, lam*al; lam*al, (1/a + lam)/w^2]

lemma sqrt2_sq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma BxT_Bx : Bxᵀ * Bx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Bx, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> simp [sqrt2_sq] <;> norm_num

/-- 原文式 (28) 的展开矩阵就是 B·diag(e^r,e^{-r})·Bᵀ（x 块）。 -/
lemma S2x_eq (w : ℝ) (hw : w ≠ 0) : S2x w = Bx * Lw w * Bxᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S2x, Bx, Lw, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    ring_nf <;> simp [sqrt2_sq] <;> ring

/-- p 块：B·diag(e^{-r},e^r)·Bᵀ。 -/
lemma S2p_eq (w : ℝ) (hw : w ≠ 0) : S2p w = Bx * Lw (1/w) * Bxᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S2p, Bx, Lw, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    ring_nf <;> simp [sqrt2_sq] <;> ring

lemma Fp_Bx : Fp * Bx = Bx * Sw := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fp, Bx, Sw, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma BxT_Fp : Bxᵀ * Fpᵀ = Sw * Bxᵀ := by
  have h := congrArg Matrix.transpose Fp_Bx
  have hS : Swᵀ = Sw := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sw]
  simpa [Matrix.transpose_mul, hS] using h

lemma Lw_T (w : ℝ) : (Lw w)ᵀ = Lw w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lw]

/-- S₂(r) 作用并做部分转置后的 x 块。 -/
noncomputable def Xr (a b lam al w : ℝ) : M2 := S2x w * (Bx * Xd a b lam al * Bxᵀ) * (S2x w)ᵀ
/-- S₂(r) 作用并做部分转置后的 p 块。 -/
noncomputable def Pr (a b lam al w : ℝ) : M2 :=
  Fp * (S2p w * (Bx * Pd a b lam al * Bxᵀ) * (S2p w)ᵀ) * Fpᵀ

lemma Xr_eq (a b lam al w : ℝ) (hw : w ≠ 0) :
    Xr a b lam al w = Bx * Qp a b lam al w * Bxᵀ := by
  have hQ : Lw w * Xd a b lam al * Lw w = Qp a b lam al w := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Lw, Xd, Qp, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  unfold Xr
  rw [S2x_eq w hw, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Lw_T]
  calc Bx * Lw w * Bxᵀ * (Bx * Xd a b lam al * Bxᵀ) * (Bx * (Lw w * Bxᵀ))
      = Bx * Lw w * (Bxᵀ * Bx) * Xd a b lam al * (Bxᵀ * Bx) * Lw w * Bxᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Bx * (Lw w * Xd a b lam al * Lw w) * Bxᵀ := by
        rw [BxT_Bx]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Bx * Qp a b lam al w * Bxᵀ := by rw [hQ]

lemma Pr_eq (a b lam al w : ℝ) (hw : w ≠ 0) :
    Pr a b lam al w = Bx * Pp a b lam al w * Bxᵀ := by
  have hP : Sw * Lw (1/w) * Pd a b lam al * Lw (1/w) * Sw = Pp a b lam al w := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sw, Lw, Pd, Pp, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  unfold Pr
  rw [S2p_eq w hw, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Lw_T]
  calc Fp * (Bx * Lw (1/w) * Bxᵀ * (Bx * Pd a b lam al * Bxᵀ) * (Bx * (Lw (1/w) * Bxᵀ))) * Fpᵀ
      = (Fp * Bx) * Lw (1/w) * (Bxᵀ * Bx) * Pd a b lam al * (Bxᵀ * Bx) * Lw (1/w)
          * (Bxᵀ * Fpᵀ) := by simp only [Matrix.mul_assoc]
    _ = Bx * (Sw * Lw (1/w) * Pd a b lam al * Lw (1/w) * Sw) * Bxᵀ := by
        rw [Fp_Bx, BxT_Bx, BxT_Fp]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Bx * Pp a b lam al w * Bxᵀ := by rw [hP]

/-- 部分转置后 x 块与 p 块之积与 Q′P′ 正交相似。 -/
lemma XrPr_eq (a b lam al w : ℝ) (hw : w ≠ 0) :
    Xr a b lam al w * Pr a b lam al w = Bx * (Qp a b lam al w * Pp a b lam al w) * Bxᵀ := by
  rw [Xr_eq _ _ _ _ _ hw, Pr_eq _ _ _ _ _ hw]
  calc Bx * Qp a b lam al w * Bxᵀ * (Bx * Pp a b lam al w * Bxᵀ)
      = Bx * Qp a b lam al w * (Bxᵀ * Bx) * Pp a b lam al w * Bxᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [BxT_Bx]; simp only [Matrix.mul_one, Matrix.mul_assoc]

lemma det_Bx : Bx.det = 1 := by
  rw [Matrix.det_fin_two]; simp [Bx]; field_simp; simp [sqrt2_sq]; norm_num

lemma det_conj (M : M2) : (Bx * M * Bxᵀ).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_Bx]; ring

lemma trace_conj (M : M2) : (Bx * M * Bxᵀ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, BxT_Bx, Matrix.one_mul]

/-- 2×2 矩阵：det(M − 1) = det M − tr M + 1。 -/
lemma det_sub_one_fin_two (M : M2) : (M - 1).det = M.det - M.trace + 1 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [Matrix.sub_apply, Matrix.one_apply]; ring

/-- 第 4 节的因式分解：det(Q′P′−I) = −(A/z)(z−z₀)(z−z₁)，z = w⁴。 -/
theorem det_QP_sub_one (a b lam al w : ℝ) (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (hw : 0 < w) :
    (Qp a b lam al w * Pp a b lam al w - 1).det
      = -((a+lam*al^2)*(b+lam*al^2)/w^4) * (w^4 - 1/(a*b))
          * (w^4 - (1+a*lam)*(1+b*lam)/((a+lam*al^2)*(b+lam*al^2))) := by
  have hA : 0 < a + lam*al^2 := by positivity
  have hB : 0 < b + lam*al^2 := by positivity
  rw [Matrix.det_fin_two]
  simp [Qp, Pp]
  field_simp
  ring

/-- 根序恒等式：ab(1+aλ)(1+bλ) − A = λ(ab−α²)[a+b+λ(ab+α²)]。 -/
theorem root_order_identity (a b lam al : ℝ) :
    a*b*(1+a*lam)*(1+b*lam) - (a+lam*al^2)*(b+lam*al^2)
      = lam*(a*b - al^2)*(a + b + lam*(a*b + al^2)) := by ring

/-- 在 α² ≤ ab、λ ≥ 0 下 z₀ ≤ z₁。 -/
theorem z0_le_z1 (a b lam al : ℝ) (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (hal : al^2 ≤ a*b) :
    1/(a*b) ≤ (1+a*lam)*(1+b*lam)/((a+lam*al^2)*(b+lam*al^2)) := by
  have hA : 0 < (a+lam*al^2)*(b+lam*al^2) := by positivity
  rw [div_le_div_iff₀ (by positivity) hA]
  have := root_order_identity a b lam al
  have h2 : 0 ≤ lam*(a*b - al^2)*(a + b + lam*(a*b + al^2)) := by
    apply mul_nonneg (mul_nonneg hlam (by linarith)); positivity
  nlinarith

/-- det(Q′P′) ≥ 1。 -/
theorem one_le_det_QP (a b lam al w : ℝ) (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (hw : 0 < w) :
    1 ≤ (Qp a b lam al w * Pp a b lam al w).det := by
  rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Qp, Pp]
  have e1 : (a + lam*al^2)*w^2*((b⁻¹ + lam)/w^2) - lam*al*(lam*al)
      = a/b + a*lam + lam*al^2/b := by field_simp; ring
  have e2 : (b + lam*al^2)*w^2*((a⁻¹ + lam)/w^2) - lam*al*(lam*al)
      = b/a + b*lam + lam*al^2/a := by field_simp; ring
  rw [e1, e2]
  have h1 : 0 ≤ a*lam + lam*al^2/b := by positivity
  have h2 : 0 ≤ b*lam + lam*al^2/a := by positivity
  have h3 : a/b * (b/a) = 1 := by field_simp
  nlinarith [mul_nonneg h1 h2, mul_nonneg (div_nonneg ha.le hb.le) h2,
    mul_nonneg h1 (div_nonneg hb.le ha.le)]

/-- tr(Q′P′) > 0。 -/
theorem trace_QP_pos (a b lam al w : ℝ) (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam) (hw : 0 < w) :
    0 < (Qp a b lam al w * Pp a b lam al w).trace := by
  have e : (Qp a b lam al w * Pp a b lam al w).trace
      = (a + lam*al^2)*(b + lam*al^2)*w^4 + 2*(lam*al)^2 + (1/b+lam)*(1/a+lam)/w^4 := by
    rw [Matrix.trace_fin_two]; simp [Qp, Pp, Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring
  rw [e]; positivity

/-- 两个实数 μ₁,μ₂：积 ≥ 1 且和 > 0 时，两者都 ≥ 1 ⇔ (μ₁−1)(μ₂−1) ≥ 0。 -/
lemma both_ge_one_iff (m1 m2 : ℝ) (hprod : 1 ≤ m1*m2) (hsum : 0 < m1 + m2) :
    (1 ≤ m1 ∧ 1 ≤ m2) ↔ 0 ≤ (m1 - 1)*(m2 - 1) := by
  have hpos1 : 0 < m1 := by
    by_contra hc; push_neg at hc
    rcases le_or_gt m2 0 with h' | h'
    · linarith
    · nlinarith
  have hpos2 : 0 < m2 := by nlinarith
  constructor
  · rintro ⟨h1, h2⟩; exact mul_nonneg (by linarith) (by linarith)
  · intro h
    by_contra hc
    rcases not_and_or.mp hc with h1 | h2
    · push_neg at h1
      have : m2 ≤ 1 := by nlinarith
      nlinarith
    · push_neg at h2
      have : m1 ≤ 1 := by nlinarith
      nlinarith

/-- **第 4 节主结论（代数部分）。** 设 a,b>0，λ≥0，α²≤ab，w>0。
μ₁,μ₂ 为部分转置后 x 块与 p 块之积 XᵣPᵣ 的两个实本征值（和 = 迹、积 = 行列式），
即部分转置辛本征值的平方。则"两者都 ≥ 1"（PPT）当且仅当 z₀ = 1/(ab) ≤ w⁴ ≤ z₁。 -/
theorem G_separable_iff (a b lam al w m1 m2 : ℝ) (ha : 0 < a) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hal : al^2 ≤ a*b) (hw : 0 < w)
    (hsum : m1 + m2 = (Xr a b lam al w * Pr a b lam al w).trace)
    (hprod : m1 * m2 = (Xr a b lam al w * Pr a b lam al w).det) :
    (1 ≤ m1 ∧ 1 ≤ m2) ↔
      (1/(a*b) ≤ w^4 ∧ w^4 ≤ (1+a*lam)*(1+b*lam)/((a+lam*al^2)*(b+lam*al^2))) := by
  rw [XrPr_eq _ _ _ _ _ hw.ne', trace_conj] at hsum
  rw [XrPr_eq _ _ _ _ _ hw.ne', det_conj] at hprod
  have hdet := one_le_det_QP a b lam al w ha hb hlam hw
  have htr := trace_QP_pos a b lam al w ha hb hlam hw
  rw [both_ge_one_iff m1 m2 (by rw [hprod]; exact hdet) (by rw [hsum]; exact htr)]
  have key : (m1 - 1)*(m2 - 1) = (Qp a b lam al w * Pp a b lam al w - 1).det := by
    rw [det_sub_one_fin_two, ← hsum, ← hprod]; ring
  rw [key, det_QP_sub_one a b lam al w ha hb hlam hw]
  have hz := z0_le_z1 a b lam al ha hb hlam hal
  have hc : 0 < (a+lam*al^2)*(b+lam*al^2)/w^4 := by positivity
  set z0 := 1/(a*b)
  set z1 := (1+a*lam)*(1+b*lam)/((a+lam*al^2)*(b+lam*al^2))
  set c := (a+lam*al^2)*(b+lam*al^2)/w^4
  constructor
  · intro h
    have h' : (w^4 - z0)*(w^4 - z1) ≤ 0 := by nlinarith
    constructor
    · by_contra hc'; push_neg at hc'; nlinarith
    · by_contra hc'; push_neg at hc'; nlinarith
  · rintro ⟨h1, h2⟩
    have : (w^4 - z0)*(w^4 - z1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith

/-- x/p 分块对角的协方差 σ = X ⊕ P（次序 x₁,x₂,p₁,p₂，Ω = [[0,I],[−I,0]]）满足
(Ωσ)² = −(PX ⊕ XP)。iΩσ 的本征值为 ±ν（辛本征值），所以 ν² 恰为 XP（与 PX 同谱）的本征值。
这就是 `G_separable_iff` 中"XᵣPᵣ 的本征值 = 部分转置辛本征值的平方"的依据。 -/
theorem omega_sigma_sq (X P : M2) :
    (fromBlocks 0 1 (-1) 0 * fromBlocks X 0 0 P) * (fromBlocks 0 1 (-1) 0 * fromBlocks X 0 0 P)
      = fromBlocks (-(P * X)) 0 0 (-(X * P)) := by
  simp [Matrix.fromBlocks_multiply]

end EntPot
