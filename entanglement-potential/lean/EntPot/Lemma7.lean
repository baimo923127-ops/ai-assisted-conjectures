import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open Matrix

namespace EntPot

/-! ## C. 引理 7：乘子核落在平面 q = βJp 内，|β| < 1（证明.md 第 6 节）

坐标次序 (q₁,q₂,p₁,p₂)，H = [[h₁,h₂],[h₂,h₃]]，J = [[0,1],[-1,0]]，
M = [[H+I, tJ],[-tJ, H]]（证明.md 式 (2) 取 k = 1）。
本节不需要先把 H 对角化：直接证明核中每个向量满足 (Δ−t²)q = −tJp，Δ = det(H+I)。 -/

/-- 归一化乘子 M = [[H+I, tJ],[-tJ, H]]。 -/
def Mmult (h1 h2 h3 t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![h1+1, h2, 0, t; h2, h3+1, -t, 0; 0, -t, h1, h2; t, 0, h2, h3]

/-- M 的二次型显式表达式。 -/
lemma quad_eq (h1 h2 h3 t q1 q2 p1 p2 : ℝ) :
    star ![q1, q2, p1, p2] ⬝ᵥ (Mmult h1 h2 h3 t *ᵥ ![q1, q2, p1, p2])
      = (h1+1)*q1^2 + 2*h2*q1*q2 + (h3+1)*q2^2 + 2*t*(q1*p2 - q2*p1)
        + (h1*p1^2 + 2*h2*p1*p2 + h3*p2^2) := by
  simp [Mmult, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

lemma quad_nonneg {h1 h2 h3 t : ℝ} (hM : (Mmult h1 h2 h3 t).PosSemidef) (q1 q2 p1 p2 : ℝ) :
    0 ≤ (h1+1)*q1^2 + 2*h2*q1*q2 + (h3+1)*q2^2 + 2*t*(q1*p2 - q2*p1)
        + (h1*p1^2 + 2*h2*p1*p2 + h3*p2^2) := by
  have := hM.dotProduct_mulVec_nonneg ![q1, q2, p1, p2]
  rwa [quad_eq] at this

/-- 核向量满足的四个方程。 -/
lemma kernel_eqs {h1 h2 h3 t : ℝ} {v : Fin 4 → ℝ} (hv : Mmult h1 h2 h3 t *ᵥ v = 0) :
    (h1+1)*v 0 + h2*v 1 + t*v 3 = 0 ∧ h2*v 0 + (h3+1)*v 1 - t*v 2 = 0 ∧
    -t*v 1 + h1*v 2 + h2*v 3 = 0 ∧ t*v 0 + h2*v 2 + h3*v 3 = 0 := by
  have e0 := congrFun hv 0; have e1 := congrFun hv 1
  have e2 := congrFun hv 2; have e3 := congrFun hv 3
  simp [Mmult, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- H 半正定（取 q = 0）。 -/
lemma H_nonneg {h1 h2 h3 t : ℝ} (hM : (Mmult h1 h2 h3 t).PosSemidef) (p1 p2 : ℝ) :
    0 ≤ h1*p1^2 + 2*h2*p1*p2 + h3*p2^2 := by
  have := quad_nonneg hM 0 0 p1 p2; simpa using this

lemma H_facts {h1 h2 h3 t : ℝ} (hM : (Mmult h1 h2 h3 t).PosSemidef) :
    0 ≤ h1 ∧ 0 ≤ h3 ∧ 0 ≤ h1*h3 - h2^2 := by
  have a1 := H_nonneg hM 1 0
  have a3 := H_nonneg hM 0 1
  have b1 := H_nonneg hM h2 (-h1)
  have b3 := H_nonneg hM h3 (-h2)
  simp at a1 a3
  refine ⟨a1, a3, ?_⟩
  -- h1·det ≥ 0 与 h3·det ≥ 0
  have c1 : 0 ≤ h1*(h1*h3 - h2^2) := by nlinarith
  have c3 : 0 ≤ h3*(h1*h3 - h2^2) := by nlinarith
  rcases lt_or_eq_of_le a1 with h1pos | h1z
  · by_contra hneg; push_neg at hneg
    have := mul_neg_of_pos_of_neg h1pos (by linarith : h1*h3 - h2^2 < 0); linarith
  · rcases lt_or_eq_of_le a3 with h3pos | h3z
    · by_contra hneg; push_neg at hneg
      have := mul_neg_of_pos_of_neg h3pos (by linarith : h1*h3 - h2^2 < 0); linarith
    · -- h1 = h3 = 0：则 2h₂p₁p₂ ≥ 0 对所有 p 成立，迫使 h₂ = 0
      have d := H_nonneg hM 1 (-h2)
      rw [← h1z, ← h3z] at d ⊢
      nlinarith [sq_nonneg h2]

/-- 若核向量的 p 分量为零，则 q 分量也为零（H+I 正定）。 -/
lemma q_zero_of_p_zero {h1 h2 h3 t : ℝ} (hM : (Mmult h1 h2 h3 t).PosSemidef)
    {q1 q2 : ℝ} (e1 : (h1+1)*q1 + h2*q2 = 0) (e2 : h2*q1 + (h3+1)*q2 = 0) :
    q1 = 0 ∧ q2 = 0 := by
  have hH := H_nonneg hM q1 q2
  have hsum : (h1+1)*q1^2 + 2*h2*q1*q2 + (h3+1)*q2^2 = 0 := by
    linear_combination q1*e1 + q2*e2
  have : q1^2 + q2^2 ≤ 0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg q1, sq_nonneg q2]

/-- Schur 补：M 半正定 ⇒ S = D·H − t²I 半正定，D = det(H+I) − t²。 -/
lemma schur_nonneg {h1 h2 h3 t : ℝ} (hM : (Mmult h1 h2 h3 t).PosSemidef)
    (hΔpos : 0 < (1+h1)*(1+h3) - h2^2) (p1 p2 : ℝ) :
    0 ≤ (((1+h1)*(1+h3) - h2^2 - t^2)*h1 - t^2)*p1^2
        + 2*(((1+h1)*(1+h3) - h2^2 - t^2)*h2)*p1*p2
        + (((1+h1)*(1+h3) - h2^2 - t^2)*h3 - t^2)*p2^2 := by
  set Δ := (1+h1)*(1+h3) - h2^2 with hΔ
  have hq := quad_nonneg hM (-t/Δ*((h3+1)*p2 + h2*p1)) (-t/Δ*(-h2*p2 - (h1+1)*p1)) p1 p2
  have key : Δ * ((h1+1)*(-t/Δ*((h3+1)*p2 + h2*p1))^2
      + 2*h2*(-t/Δ*((h3+1)*p2 + h2*p1))*(-t/Δ*(-h2*p2 - (h1+1)*p1))
      + (h3+1)*(-t/Δ*(-h2*p2 - (h1+1)*p1))^2
      + 2*t*((-t/Δ*((h3+1)*p2 + h2*p1))*p2 - (-t/Δ*(-h2*p2 - (h1+1)*p1))*p1)
      + (h1*p1^2 + 2*h2*p1*p2 + h3*p2^2))
      = ((Δ - t^2)*h1 - t^2)*p1^2 + 2*((Δ - t^2)*h2)*p1*p2 + ((Δ - t^2)*h3 - t^2)*p2^2 := by
    field_simp; rw [hΔ]; ring
  rw [← key]; exact mul_nonneg hΔpos.le hq

/-- 引理 7 最后一步的纯实数不等式：由 tr S ≥ 0、det S = 0、4δ ≤ τ² 推出 x < D²。 -/
lemma final_ineq (τ δ x D : ℝ) (hx : 0 < x) (hD : 0 < D) (hDexpr : D = 1 + τ + δ - x)
    (trS : 2*x ≤ D*τ) (detS : D^2*δ - D*x*τ + x^2 = 0) (hτδ : 4*δ ≤ τ^2) (hτ0 : 0 ≤ τ) :
    x < D^2 := by
  by_contra hc; push_neg at hc
  have hpos : 0 ≤ D*τ - x := by linarith
  have e : D^2*δ - D^2*(D*τ - x) = (x - D^2)*(D*τ - x) := by linear_combination detS
  have h1' : D^2*(D*τ - x) ≤ D^2*δ := by
    have := mul_nonneg (sub_nonneg.mpr hc) hpos; linarith
  have h2' : D*τ - x ≤ δ := le_of_mul_le_mul_left h1' (by positivity)
  have h3' : x ≤ δ := by linarith
  have h4' : 1 + τ ≤ D := by linarith
  have h5' : (1 + τ)^2 ≤ D^2 := pow_le_pow_left₀ (by linarith) h4' 2
  nlinarith

/-- **引理 7。** 若 M 半正定，则存在 |β| < 1，使 M 的核 ⊆ {q = βJp}，
即 q₁ = β p₂、q₂ = −β p₁。 -/
theorem kernel_in_plane (h1 h2 h3 t : ℝ) (hM : (Mmult h1 h2 h3 t).PosSemidef) :
    ∃ β : ℝ, |β| < 1 ∧ ∀ v : Fin 4 → ℝ, Mmult h1 h2 h3 t *ᵥ v = 0 →
      v 0 = β * v 3 ∧ v 1 = -β * v 2 := by
  obtain ⟨hh1, hh3, hdet⟩ := H_facts hM
  set Δ := (1+h1)*(1+h3) - h2^2 with hΔ
  set D := Δ - t^2 with hD
  -- 核向量的线性关系（系数由 sympy 求出）
  have lin : ∀ v : Fin 4 → ℝ, Mmult h1 h2 h3 t *ᵥ v = 0 →
      D * v 0 = -t * v 3 ∧ D * v 1 = t * v 2 ∧
      D * (h1*v 2 + h2*v 3) = t^2 * v 2 ∧ D * (h2*v 2 + h3*v 3) = t^2 * v 3 := by
    intro v hv
    obtain ⟨E1, E2, E3, E4⟩ := kernel_eqs hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (h3+1)*E1 - h2*E2 - t*E4
    · linear_combination (-h2)*E1 + (h1+1)*E2 + t*E3
    · linear_combination (-h2*t)*E1 + t*(h1+1)*E2 + (h1*h3 + h1 - h2^2 + h3 + 1)*E3
    · linear_combination (-t*(h3+1))*E1 + h2*t*E2 + (h1*h3 + h1 - h2^2 + h3 + 1)*E4
  -- p = 0 的核向量必为零向量
  have pz : ∀ v : Fin 4 → ℝ, Mmult h1 h2 h3 t *ᵥ v = 0 → v 2 = 0 → v 3 = 0 →
      v 0 = 0 ∧ v 1 = 0 := by
    intro v hv h2z h3z
    obtain ⟨E1, E2, -, -⟩ := kernel_eqs hv
    rw [h2z] at E2; rw [h3z] at E1
    exact q_zero_of_p_zero hM (by linarith) (by linarith)
  by_cases hex : ∃ v : Fin 4 → ℝ, Mmult h1 h2 h3 t *ᵥ v = 0 ∧ (v 2 ≠ 0 ∨ v 3 ≠ 0)
  swap
  · -- 核中只有 p = 0 的向量，从而核 = {0}，取 β = 0
    push_neg at hex
    refine ⟨0, by simp, fun v hv => ?_⟩
    by_cases h2v : v 2 = 0
    · by_cases h3v : v 3 = 0
      · obtain ⟨a, b⟩ := pz v hv h2v h3v; simp [a, b]
      · exact absurd (hex v hv).2 h3v
    · exact absurd (hex v hv).1 h2v
  obtain ⟨v0, hv0, hne⟩ := hex
  have hn : 0 < v0 2 ^ 2 + v0 3 ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  obtain ⟨-, -, eig1, eig2⟩ := lin v0 hv0
  by_cases ht : t = 0
  · -- t = 0：核方程给出 (H+I)q = 0，故 q = 0，取 β = 0
    refine ⟨0, by simp, fun v hv => ?_⟩
    obtain ⟨E1, E2, -, -⟩ := kernel_eqs hv
    rw [ht] at E1 E2
    obtain ⟨a, b⟩ := q_zero_of_p_zero hM (q1 := v 0) (q2 := v 1) (by linarith) (by linarith)
    rw [a, b]; simp
  -- p₀ᵀHp₀ ≥ 0，且 D·(p₀ᵀHp₀) = t²|p₀|² > 0，所以 D > 0
  have hpHp := H_nonneg hM (v0 2) (v0 3)
  have hDpHp : D * (h1*v0 2^2 + 2*h2*v0 2*v0 3 + h3*v0 3^2) = t^2 * (v0 2^2 + v0 3^2) := by
    linear_combination (v0 2)*eig1 + (v0 3)*eig2
  have ht2 : 0 < t^2 := by positivity
  have hDpos : 0 < D := by
    by_contra hc; push_neg at hc
    have : D * (h1*v0 2^2 + 2*h2*v0 2*v0 3 + h3*v0 3^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc hpHp
    nlinarith
  refine ⟨-t / D, ?_, fun v hv => ?_⟩
  swap
  · obtain ⟨l1, l2, -, -⟩ := lin v hv
    constructor
    · field_simp; linarith
    · field_simp; linarith
  -- 余下：|t| < D。先由 Schur 补得 S = D·H − t²I 半正定。
  have hΔpos : 0 < Δ := by nlinarith
  have schur := schur_nonneg hM hΔpos
  have s11 : 0 ≤ D*h1 - t^2 := by have := schur 1 0; simpa using this
  have s22 : 0 ≤ D*h3 - t^2 := by have := schur 0 1; simpa using this
  -- S p₀ = 0 且 p₀ ≠ 0，故 det S = 0
  have Sp1 : (D*h1 - t^2)*v0 2 + D*h2*v0 3 = 0 := by linear_combination eig1
  have Sp2 : D*h2*v0 2 + (D*h3 - t^2)*v0 3 = 0 := by linear_combination eig2
  have detS : (D*h1 - t^2)*(D*h3 - t^2) - (D*h2)^2 = 0 := by
    have a : ((D*h1 - t^2)*(D*h3 - t^2) - (D*h2)^2) * v0 2 = 0 := by
      linear_combination (D*h3 - t^2)*Sp1 - D*h2*Sp2
    have b : ((D*h1 - t^2)*(D*h3 - t^2) - (D*h2)^2) * v0 3 = 0 := by
      linear_combination (-(D*h2))*Sp1 + (D*h1 - t^2)*Sp2
    rcases hne with h | h
    · exact (mul_eq_zero.mp a).resolve_right h
    · exact (mul_eq_zero.mp b).resolve_right h
  have goal : t^2 < D^2 := by
    apply final_ineq (h1 + h3) (h1*h3 - h2^2) (t^2) D ht2 hDpos
    · rw [hD, hΔ]; ring
    · nlinarith
    · linear_combination detS
    · nlinarith [sq_nonneg (h1 - h3), sq_nonneg h2]
    · linarith
  -- |−t/D| < 1 ⇔ t² < D²（D > 0）
  rw [abs_lt]
  have habs : |t| < D := by
    exact abs_lt_of_sq_lt_sq goal hDpos.le
  constructor
  · rw [lt_div_iff₀ hDpos]; have := neg_abs_le t; linarith [abs_lt.mp habs]
  · rw [div_lt_iff₀ hDpos]; linarith [abs_lt.mp habs]

end EntPot

