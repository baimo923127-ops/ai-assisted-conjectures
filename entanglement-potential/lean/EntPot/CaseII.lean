import EntPot.Lemma7
import EntPot.Algebra

open Matrix

namespace EntPot

/-! ## G. 情形 II（r₂ = 0，k > 0）：第二模加损耗后化归为引理 7（证明.md 式 (5)） -/

/-- 缩放矩阵 L = diag(1, 1/√k, 1, 1/√k)（即证明中的 L_k⁻¹）。 -/
noncomputable def Lscale (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1/√k, 1, 1/√k]

/-- L·M_k·Lᴴ 恰好是引理 7 的乘子形式，H′ = [[h₁, h₂/√k],[h₂/√k, h₃/k]]，t′ = t/√k。 -/
theorem rescale_eq (h1 h2 h3 t k : ℝ) (hk : 0 < k) :
    Lscale k * Mk h1 h2 h3 t k * (Lscale k)ᴴ = Mmult h1 (h2/√k) (h3/k) (t/√k) := by
  have hs : (√k)^2 = k := Real.sq_sqrt hk.le
  have hs0 : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lscale, Mk, Mmult, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal,
      Matrix.conjTranspose_apply] <;> field_simp <;> (try rw [hs]) <;> ring

/-- **情形 II，k > 0。** 若 M_k 半正定，则存在 |β| < 1，使 M_k 的每个核向量 v
在损耗缩放 v ↦ (v₀, √k v₁, v₂, √k v₃)（即噪声 N ↦ N′ = L_k N L_k）后落在平面 q = βJp 内。 -/
theorem caseII_kpos (h1 h2 h3 t k : ℝ) (hk : 0 < k) (hM : (Mk h1 h2 h3 t k).PosSemidef) :
    ∃ β : ℝ, |β| < 1 ∧ ∀ v : Fin 4 → ℝ, Mk h1 h2 h3 t k *ᵥ v = 0 →
      v 0 = β * (√k * v 3) ∧ √k * v 1 = -β * v 2 := by
  have hM' : (Mmult h1 (h2/√k) (h3/k) (t/√k)).PosSemidef := by
    rw [← rescale_eq h1 h2 h3 t k hk]; exact hM.mul_mul_conjTranspose_same _
  obtain ⟨β, hβ, hker⟩ := kernel_in_plane _ _ _ _ hM'
  refine ⟨β, hβ, fun v hv => ?_⟩
  have hs0 : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  -- w = (v₀, √k v₁, v₂, √k v₃) 在新乘子的核中
  set w : Fin 4 → ℝ := ![v 0, √k * v 1, v 2, √k * v 3] with hw
  have hLw : (Lscale k)ᴴ *ᵥ w = v := by
    ext i; fin_cases i <;>
      simp [w, Lscale, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal,
        Matrix.conjTranspose_apply] <;> field_simp
  have hwker : Mmult h1 (h2/√k) (h3/k) (t/√k) *ᵥ w = 0 := by
    rw [← rescale_eq h1 h2 h3 t k hk, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLw, hv,
      Matrix.mulVec_zero]
  obtain ⟨a, b⟩ := hker w hwker
  simp [w] at a b
  exact ⟨a, by rw [b]; ring⟩

end EntPot
