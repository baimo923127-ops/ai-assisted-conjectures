import project.Main
import project.LowerBound

namespace Transversal

theorem lower_bound (n : ℕ) (hn : 4 ≤ n) : ¬ XCanWin (n + 1) (⟨∅, ∅⟩ : Position n) := by
  have h := LowerBound.opening_safe hn (n - 2) 0 (by omega) ⟨∅, ∅⟩
    ⟨rfl, rfl, Finset.disjoint_empty_left _, isMatching_empty, by simp⟩
  rwa [show n - 2 + 3 = n + 1 by omega] at h

theorem optimal_length (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {k : ℕ | XCanWin k (⟨∅, ∅⟩ : Position n)} (n + 2) := by
  refine ⟨theoremA.2.1 n hn, ?_⟩
  intro k hk
  by_contra! h
  exact lower_bound n hn (XCanWin.mono_le hk (by omega))

end Transversal

#print axioms Transversal.lower_bound
#print axioms Transversal.optimal_length
