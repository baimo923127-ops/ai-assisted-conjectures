import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Matrix

namespace EntPot

/-! ## B. 引理 4（r₀ 引理，x/p 分块版本）的代数部分（证明.md 第 3 节） -/

/-- 纯态 V = [[X, XY],[YX, X⁻¹+YXY]]（次序 x₁,x₂,p₁,p₂）中第一模局域块的行列式：
det V₁ = X₁₁(X⁻¹+YXY)₁₁ − ((XY)₁₁)² = X₁₁(X⁻¹)₁₁ + det X · Y₁₂²。
X = [[u,w],[w,v]]，Y = [[y₁,y₁₂],[y₁₂,y₂]]，X⁻¹ = [[v,−w],[−w,u]]/det X。 -/
theorem det_local_block (u v w y1 y12 y2 : ℝ) (hX : u*v - w^2 ≠ 0) :
    let Xi11 := v/(u*v - w^2)
    let XY11 := u*y1 + w*y12
    let YXY11 := y1*(u*y1 + w*y12) + y12*(w*y1 + v*y12)
    u*(Xi11 + YXY11) - XY11^2 = u*Xi11 + (u*v - w^2)*y12^2 := by
  intro Xi11 XY11 YXY11
  simp only [Xi11, XY11, YXY11]
  ring

/-- 无交叉关联纯态 X ⊕ X⁻¹ 的纠缠参数：cosh²(2rₑ) = det V₁ = uv/(uv−w²)，
从而 tanh²(2rₑ) = 1 − 1/cosh² = w²/(uv)。 -/
theorem tanh_sq_re (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hX : 0 < u*v - w^2) :
    1 - 1/(u*v/(u*v - w^2)) = w^2/(u*v) := by
  field_simp; ring

/-- S₂(r) 的 x 块 C = [[c,−s],[−s,c]]（c = cosh r，s = sinh r，c² − s² = 1）对
X = [[u,w],[w,v]] 作合同后的非对角元：w·cosh 2r − (u+v)·sinh(2r)/2，
其中 cosh 2r = c² + s²，sinh 2r = 2cs。 -/
theorem S2_offdiag (u v w c s : ℝ) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; -s, c]
    (C * !![u, w; w, v] * Cᵀ) 0 1 = w*(c^2 + s^2) - (u + v)*(2*c*s)/2 := by
  intro C
  simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- AM-GM：去纠缠所需的 |tanh 2r| = 2|w|/(u+v) 不超过 tanh 2rₑ = |w|/√(uv)。 -/
theorem amgm_tanh (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2*|w|/(u + v) ≤ |w|/√(u*v) := by
  have hs : 0 < √(u*v) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(u*v)^2 = u*v := Real.sq_sqrt (by positivity)
  rw [div_le_div_iff₀ (by positivity) hs]
  have h2s : 2*√(u*v) ≤ u + v := by
    by_contra hc; push_neg at hc
    have hp : 0 < 2*√(u*v) + (u + v) := by positivity
    have : (u + v)^2 < (2*√(u*v))^2 := by nlinarith
    nlinarith [sq_nonneg (u - v)]
  have := mul_le_mul_of_nonneg_left h2s (abs_nonneg w)
  nlinarith

/-! ## D. 引理 3 的核心不等式（证明.md 第 2 节）

Ω = J ⊕ J（次序 x₁,p₁,x₂,p₂）时 aᵀΩb = a₀b₁ − a₁b₀ + a₂b₃ − a₃b₂。
不等式 |aᵀΩb| ≤ ‖a∧b‖，即 (aᵀΩb)² ≤ ‖a‖²‖b‖² − (a·b)²。 -/
theorem omega_le_wedge (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (a0*b1 - a1*b0 + a2*b3 - a3*b2)^2
      ≤ (a0^2 + a1^2 + a2^2 + a3^2)*(b0^2 + b1^2 + b2^2 + b3^2)
        - (a0*b0 + a1*b1 + a2*b2 + a3*b3)^2 := by
  -- Plücker 坐标 m_ij = a_i b_j − a_j b_i
  set m01 := a0*b1 - a1*b0; set m02 := a0*b2 - a2*b0; set m03 := a0*b3 - a3*b0
  set m12 := a1*b2 - a2*b1; set m13 := a1*b3 - a3*b1; set m23 := a2*b3 - a3*b2
  -- Lagrange 恒等式
  have lag : (a0^2 + a1^2 + a2^2 + a3^2)*(b0^2 + b1^2 + b2^2 + b3^2)
      - (a0*b0 + a1*b1 + a2*b2 + a3*b3)^2
      = m01^2 + m02^2 + m03^2 + m12^2 + m13^2 + m23^2 := by
    simp only [m01, m02, m03, m12, m13, m23]; ring
  -- Plücker 关系
  have pl : m01*m23 - m02*m13 + m03*m12 = 0 := by
    simp only [m01, m02, m03, m12, m13, m23]; ring
  rw [lag]
  nlinarith [sq_nonneg (m02 - m13), sq_nonneg (m03 + m12)]

/-! ## E. 引理 6：由一阶条件读出乘子的块结构（证明.md 第 5 节） -/

/-- 两模都压缩时，一阶条件对所有对称 A、B₀ 给出
tr(P A) + tr(Q B₀) = c₁A₁₁ + c₂A₂₂，其中 P = Y_qq − Y_pp、Q = Y_qp + Y_qpᵀ（均对称）。
由此 P = diag(c₁,c₂)，Q = 0。 -/
theorem multiplier_blocks (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : Pᵀ = P) (hQ : Qᵀ = Q)
    (c1 c2 : ℝ)
    (h : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A → Bᵀ = B →
      (P * A).trace + (Q * B).trace = c1 * A 0 0 + c2 * A 1 1) :
    P = !![c1, 0; 0, c2] ∧ Q = 0 := by
  have sP : P 1 0 = P 0 1 := by have := congrFun (congrFun hP 0) 1; simpa using this
  have sQ : Q 1 0 = Q 0 1 := by have := congrFun (congrFun hQ 0) 1; simpa using this
  have E00 := h !![1, 0; 0, 0] 0 (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp)
  have E11 := h !![0, 0; 0, 1] 0 (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp)
  have E01 := h !![0, 1; 1, 0] 0 (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp)
  have F00 := h 0 !![1, 0; 0, 0] (by simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have F11 := h 0 !![0, 0; 0, 1] (by simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have F01 := h 0 !![0, 1; 1, 0] (by simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at E00 E11 E01 F00 F11 F01
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- r₂ = 0 时真空模给出 √(a²+b²) + κ₁a + κ₂b ≥ 0 对所有 a,b 成立，
这迫使 (κ₁,κ₂) 落在闭单位圆盘内。 -/
theorem unit_disk (k1 k2 : ℝ) (h : ∀ a b : ℝ, 0 ≤ √(a^2 + b^2) + k1*a + k2*b) :
    k1^2 + k2^2 ≤ 1 := by
  have := h (-k1) (-k2)
  have e : √((-k1)^2 + (-k2)^2) = √(k1^2 + k2^2) := by ring_nf
  rw [e] at this
  set ρ := √(k1^2 + k2^2)
  have hρ : ρ^2 = k1^2 + k2^2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  nlinarith

/-! ## F. 情形 I、II 的物理换算（证明.md 第 6 节） -/

/-- 情形 I：归一化坐标中的平面 q = βJp（q₁ = βp₂，q₂ = −βp₁），
换回物理量纲 X_j = e^{−r_j} q_j、P_j = e^{r_j} p_j（记 s_j = e^{−r_j} > 0），
再把第二模换成相差直角的轴（x₂′ = P₂，p₂′ = −X₂），就是原文的 U_α：
x₁ = α x₂′、p₂′ = α p₁，α = β s₁ s₂；并且 |β| < 1 推出 α² ≤ ab（a = s₁²，b = s₂²）。 -/
theorem caseI_plane (s1 s2 β q1 q2 p1 p2 : ℝ) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h1 : q1 = β*p2) (h2 : q2 = -β*p1) (hβ : |β| < 1) :
    let X1 := s1*q1; let X2 := s2*q2; let P1 := p1/s1; let P2 := p2/s2
    let α := β*s1*s2
    (X1 = α*P2 ∧ -X2 = α*P1) ∧ α^2 ≤ s1^2 * s2^2 := by
  intro X1 X2 P1 P2 α
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [X1, P2, α, h1]; field_simp
  · simp only [X2, P1, α, h2]; field_simp
  · simp only [α]
    have : β^2 ≤ 1 := by nlinarith [abs_lt.mp hβ]
    have : β^2*(s1^2*s2^2) ≤ 1*(s1^2*s2^2) := mul_le_mul_of_nonneg_right this (by positivity)
    nlinarith

/-- 情形 II（r₂ = 0）的乘子：M_k = [[H + diag(1,k), tJ],[−tJ, H]]。 -/
def Mk (h1 h2 h3 t k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![h1+1, h2, 0, t; h2, h3+k, -t, 0; 0, -t, h1, h2; t, 0, h2, h3]

/-- 损耗 τ = k 后的协方差缩放 L_k = diag(1,√k,1,√k)：对真空第二模的最优纯态 π，
L_k π L_k + I − L_k² = π（逐个对角元）。 -/
theorem loss_keeps_pure (e k : ℝ) (hk : 0 ≤ k) :
    (1*e*1 + 1 - 1 = e) ∧ (√k*1*√k + 1 - √k*√k = 1) := by
  constructor <;> ring

/-- k = 0：若 M₀ 半正定，则 M₀ 的核向量没有 q₁ 分量（证明.md 第 6 节 Schur 补论证）。 -/
theorem caseII_k0 (h1 h2 h3 t : ℝ) (hM : (Mk h1 h2 h3 t 0).PosSemidef) (v : Fin 4 → ℝ)
    (hv : Mk h1 h2 h3 t 0 *ᵥ v = 0) : v 0 = 0 := by
  have quad : ∀ q1 q2 p1 p2 : ℝ, 0 ≤ (h1+1)*q1^2 + 2*h2*q1*q2 + h3*q2^2
      + 2*t*(q1*p2 - q2*p1) + (h1*p1^2 + 2*h2*p1*p2 + h3*p2^2) := by
    intro q1 q2 p1 p2
    have := hM.dotProduct_mulVec_nonneg ![q1, q2, p1, p2]
    simp [Mk, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at this
    nlinarith [this]
  have e0 := congrFun hv 0; have e1 := congrFun hv 1; have e3 := congrFun hv 3
  simp [Mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e3
  -- h₃E₁ − h₂E₂ − tE₄ = [h₃(h₁+1) − h₂² − t²] q₁
  have comb : (h3*(h1+1) - h2^2 - t^2) * v 0 = 0 := by
    linear_combination h3*e0 - h2*e1 - t*e3
  have hh3 : 0 ≤ h3 := by have := quad 0 0 0 1; simpa using this
  rcases lt_or_eq_of_le hh3 with h3pos | h3z
  · -- 由检验向量 (0, t·s/h₃, s, −h₂·s/h₃) 得 h₁h₃ − h₂² − t² ≥ 0
    have hd : 0 ≤ h1*h3 - h2^2 - t^2 := by
      have := quad 0 (t/h3) 1 (-h2/h3)
      have e : (h1+1)*0^2 + 2*h2*0*(t/h3) + h3*(t/h3)^2 + 2*t*(0*(-h2/h3) - t/h3*1)
          + (h1*1^2 + 2*h2*1*(-h2/h3) + h3*(-h2/h3)^2) = (h1*h3 - h2^2 - t^2)/h3 := by
        field_simp; ring
      rw [e] at this
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr h3pos))
    have hc : 0 < h3*(h1+1) - h2^2 - t^2 := by nlinarith
    exact (mul_eq_zero.mp comb).resolve_left hc.ne'
  · -- h₃ = 0：半正定迫使模间块为零（h₂ = t = 0），于是 (h₁+1)q₁ = 0
    have hh1 : 0 ≤ h1 := by have := quad 0 0 1 0; simpa using this
    have h2z : h2 = 0 := by
      by_contra hne
      have hq := quad 1 (-(h1+2)/(2*h2)) 0 0
      rw [← h3z] at hq
      have e : (h1+1)*1^2 + 2*h2*1*(-(h1+2)/(2*h2)) + 0*(-(h1+2)/(2*h2))^2
          + 2*t*(1*0 - (-(h1+2)/(2*h2))*0) + (h1*0^2 + 2*h2*0*0 + 0*0^2) = -1 := by
        field_simp; ring
      linarith
    have htz : t = 0 := by
      by_contra hne
      have hq := quad 1 0 0 (-(h1+2)/(2*t))
      rw [← h3z] at hq
      have e : (h1+1)*1^2 + 2*h2*1*0 + 0*0^2 + 2*t*(1*(-(h1+2)/(2*t)) - 0*0)
          + (h1*0^2 + 2*h2*0*(-(h1+2)/(2*t)) + 0*(-(h1+2)/(2*t))^2) = -1 := by
        field_simp; ring
      linarith
    rw [h2z, htz] at e0
    have : (h1 + 1) * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)

end EntPot

