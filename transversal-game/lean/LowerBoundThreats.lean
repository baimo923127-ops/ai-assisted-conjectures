import project.LowerBoundGeometry

/-! The completing cells of an `n`-stone set are controlled by its conflicting pairs. -/

namespace Transversal.LowerBound

open Finset
open scoped Classical

variable {n : ℕ}

/-- Two distinct stones in a set sharing a row or a column. -/
structure Conflict (S : Finset (Cell n)) (a b : Cell n) : Prop where
  left_mem : a ∈ S
  right_mem : b ∈ S
  ne : a ≠ b
  line : a.1 = b.1 ∨ a.2 = b.2

theorem exists_conflict {S : Finset (Cell n)} (h : ¬ IsMatching S) :
    ∃ a b, Conflict S a b := by
  unfold IsMatching at h
  push Not at h
  obtain ⟨a, ha, b, hb, hab, hne⟩ := h
  exact ⟨a, b, ha, hb, hne, hab⟩

theorem Conflict.mono {S T : Finset (Cell n)} {a b : Cell n} (h : Conflict S a b)
    (hst : S ⊆ T) : Conflict T a b :=
  ⟨hst h.left_mem, hst h.right_mem, h.ne, h.line⟩

theorem Conflict.not_matching {S : Finset (Cell n)} {a b : Cell n} (h : Conflict S a b) :
    ¬ IsMatching S :=
  fun hM => h.ne (hM a h.left_mem b h.right_mem h.line)

theorem Conflict.eq_of_matching_erase {S : Finset (Cell n)} {a b z : Cell n}
    (h : Conflict S a b) (hM : IsMatching (S.erase z)) : z = a ∨ z = b := by
  by_contra! hz
  exact h.ne (hM a (mem_erase.2 ⟨hz.1.symm, h.left_mem⟩)
    b (mem_erase.2 ⟨hz.2.symm, h.right_mem⟩) h.line)

/-- Deleting either member of the pair leaves a matching, so every conflict is this pair. -/
def SingleConflict (S : Finset (Cell n)) : Prop :=
  ∃ a b, Conflict S a b ∧ IsMatching (S.erase a) ∧ IsMatching (S.erase b)

/-- For the last step of S2, a single conflict leaves one unused line in at least one direction. -/
theorem SingleConflict.free_line {S : Finset (Cell n)} (h : SingleConflict S)
    (hcard : S.card + 1 = n) : (freeRows S).card = 1 ∨ (freeCols S).card = 1 := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  have pair : ∀ {z w}, Conflict S z w → (z = a ∧ w = b) ∨ (z = b ∧ w = a) := by
    intro z w hzw
    have haz := hzw.eq_of_matching_erase ha
    have hbz := hzw.eq_of_matching_erase hb
    have hne := hab.ne
    grind
  rcases hab.line with hr | hc
  · right
    have hinj : Set.InjOn Prod.snd (S : Set (Cell n)) := by
      intro z hz w hw hzw
      by_contra hne
      rcases pair ⟨hz, hw, hne, Or.inr hzw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab.ne (Prod.ext hr hzw)
      · exact hab.ne (Prod.ext hr hzw.symm)
    have hC := card_sdiff_add_card_eq_card (subset_univ (S.image Prod.snd))
    rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin] at hC
    change (freeCols S).card + S.card = n at hC
    omega
  · left
    have hinj : Set.InjOn Prod.fst (S : Set (Cell n)) := by
      intro z hz w hw hzw
      by_contra hne
      rcases pair ⟨hz, hw, hne, Or.inl hzw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab.ne (Prod.ext hzw hc)
      · exact hab.ne (Prod.ext hzw.symm hc)
    have hR := card_sdiff_add_card_eq_card (subset_univ (S.image Prod.fst))
    rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin] at hR
    change (freeRows S).card + S.card = n at hR
    omega

/-- Any completion of a nonmatching `n`-stone set uses all but one of its old stones. -/
theorem erase_of_completion {S : Finset (Cell n)} (hcard : S.card = n)
    (hM : ¬ IsMatching S) {f : Cell n} (hf : Completes f S) :
    ∃ z ∈ S, IsMatching (S.erase z) ∧ Completes f (S.erase z) := by
  obtain ⟨N, hNS, hN, hNcard⟩ := exists_max_matching (insert f S)
  have hNcard : N.card = n := hNcard.trans hf
  have hfN : f ∈ N := by
    by_contra h
    have hsub : N ⊆ S := by
      intro c hc
      exact (mem_insert.1 (hNS hc)).resolve_left (fun e => h (e ▸ hc))
    have heq : N = S := eq_of_subset_of_card_le hsub (by omega)
    exact hM (heq ▸ hN)
  have hsub : N.erase f ⊆ S := by
    intro c hc
    exact (mem_insert.1 (hNS (mem_of_mem_erase hc))).resolve_left (ne_of_mem_erase hc)
  have hsmall : (N.erase f).card < S.card := by
    have hpos : 0 < N.card := card_pos.2 ⟨f, hfN⟩
    rw [card_erase_of_mem hfN]
    omega
  obtain ⟨z, hz, hzN⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have heq : N.erase f = S.erase z := by
    apply eq_of_subset_of_card_le
    · intro c hc
      exact mem_erase.2 ⟨fun e => hzN (e ▸ hc), hsub hc⟩
    · rw [card_erase_of_mem hz, card_erase_of_mem hfN, hcard, hNcard]
  refine ⟨z, hz, heq ▸ hN.subset (erase_subset _ _), ?_⟩
  rw [← heq, Completes, insert_erase hfN, nu_of_isMatching hN, hNcard]

private theorem completion_erase_cases {S : Finset (Cell n)} (hcard : S.card = n)
    {a b f : Cell n} (h : Conflict S a b) (hf : Completes f S) :
    (IsMatching (S.erase a) ∧ Completes f (S.erase a)) ∨
      (IsMatching (S.erase b) ∧ Completes f (S.erase b)) := by
  obtain ⟨z, _, hM, hc⟩ := erase_of_completion hcard h.not_matching hf
  rcases h.eq_of_matching_erase hM with rfl | rfl
  · exact Or.inl ⟨hM, hc⟩
  · exact Or.inr ⟨hM, hc⟩

private theorem completion_eq_of_erase {S : Finset (Cell n)} (hcard : S.card = n)
    {a f g : Cell n} (ha : a ∈ S) (hM : IsMatching (S.erase a))
    (hf : Completes f (S.erase a)) (hg : Completes g (S.erase a)) : f = g := by
  have hsize : (S.erase a).card + 1 = n := by
    rw [card_erase_of_mem ha]
    have := card_pos.2 ⟨a, ha⟩
    omega
  obtain ⟨d, hd⟩ := exists_unique_completion hM hsize
  exact ((hd f).1 hf).trans ((hd g).1 hg).symm

private theorem two_completions_erase_cases {S : Finset (Cell n)} (hcard : S.card = n)
    {a b f g : Cell n} (h : Conflict S a b) (hfg : f ≠ g)
    (hf : Completes f S) (hg : Completes g S) :
    (IsMatching (S.erase a) ∧ Completes f (S.erase a) ∧
      IsMatching (S.erase b) ∧ Completes g (S.erase b)) ∨
    (IsMatching (S.erase a) ∧ Completes g (S.erase a) ∧
      IsMatching (S.erase b) ∧ Completes f (S.erase b)) := by
  rcases completion_erase_cases hcard h hf with ⟨hFa, hfa⟩ | ⟨hFb, hfb⟩ <;>
    rcases completion_erase_cases hcard h hg with ⟨hGa, hga⟩ | ⟨hGb, hgb⟩
  · exact (hfg (completion_eq_of_erase hcard h.left_mem hFa hfa hga)).elim
  · exact Or.inl ⟨hFa, hfa, hGb, hgb⟩
  · exact Or.inr ⟨hGa, hga, hFb, hfb⟩
  · exact (hfg (completion_eq_of_erase hcard h.right_mem hFb hfb hgb)).elim

/-- Lemma 3 for case A. Two distinct completions exhaust the possibilities. -/
theorem third_completion_eq {S : Finset (Cell n)} (hcard : S.card = n)
    (hM : ¬ IsMatching S) {f g : Cell n} (hfg : f ≠ g)
    (hf : Completes f S) (hg : Completes g S) {z : Cell n}
    (hz : Completes z S) : z = f ∨ z = g := by
  obtain ⟨a, b, hab⟩ := exists_conflict hM
  rcases two_completions_erase_cases hcard hab hfg hf hg with
    ⟨hMa, hfa, hMb, hgb⟩ | ⟨hMa, hga, hMb, hfb⟩
  · rcases completion_erase_cases hcard hab hz with ⟨_, hza⟩ | ⟨_, hzb⟩
    · exact Or.inl (completion_eq_of_erase hcard hab.left_mem hMa hza hfa)
    · exact Or.inr (completion_eq_of_erase hcard hab.right_mem hMb hzb hgb)
  · rcases completion_erase_cases hcard hab hz with ⟨_, hza⟩ | ⟨_, hzb⟩
    · exact Or.inr (completion_eq_of_erase hcard hab.left_mem hMa hza hga)
    · exact Or.inl (completion_eq_of_erase hcard hab.right_mem hMb hzb hfb)

/-- Lemma 3 for case B. With a conflict already in `S`, two completions after
inserting `x` imply that it was the only conflict and that `x` shares no line with `S`. -/
theorem two_completions_of_insert {S : Finset (Cell n)} (hM : ¬ IsMatching S)
    {x f g : Cell n} (hx : x ∉ S) (hcard : (insert x S).card = n) (hfg : f ≠ g)
    (hf : Completes f (insert x S)) (hg : Completes g (insert x S)) :
    SingleConflict S ∧ x ∈ freeBlock S := by
  obtain ⟨a, b, hab⟩ := exists_conflict hM
  have hab' := hab.mono (subset_insert x S)
  obtain ⟨ha, hb⟩ : IsMatching ((insert x S).erase a) ∧ IsMatching ((insert x S).erase b) := by
    rcases two_completions_erase_cases hcard hab' hfg hf hg with ⟨ha, _, hb, _⟩ | ⟨ha, _, hb, _⟩
    all_goals exact ⟨ha, hb⟩
  have sub : ∀ c, S.erase c ⊆ (insert x S).erase c :=
    fun _ _ hz => mem_erase.2 ⟨ne_of_mem_erase hz, mem_insert_of_mem (mem_of_mem_erase hz)⟩
  refine ⟨⟨a, b, hab, ha.subset (sub a), hb.subset (sub b)⟩, ?_⟩
  have hxa : x ∈ (insert x S).erase a :=
    mem_erase.2 ⟨fun h => hx (h.symm ▸ hab.left_mem), mem_insert_self _ _⟩
  have hxb : x ∈ (insert x S).erase b :=
    mem_erase.2 ⟨fun h => hx (h.symm ▸ hab.right_mem), mem_insert_self _ _⟩
  have no_line : ∀ z ∈ S, ¬ (z.1 = x.1 ∨ z.2 = x.2) := by
    intro z hz hline
    apply hx
    by_cases hza : z = a
    · subst z
      exact (hb a (mem_erase.2 ⟨hab.ne, mem_insert_of_mem hz⟩) x hxb hline) ▸ hz
    · exact (ha z (mem_erase.2 ⟨hza, mem_insert_of_mem hz⟩) x hxa hline) ▸ hz
  exact mem_freeBlock.2 ⟨mem_freeRows.2 fun z hz h => no_line z hz (Or.inl h),
    mem_freeCols.2 fun z hz h => no_line z hz (Or.inr h)⟩

end Transversal.LowerBound
