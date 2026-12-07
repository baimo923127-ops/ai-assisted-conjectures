import project.TheoremA

/-! Free rows and columns, and legal replies in the opening of O's defence. -/

namespace Transversal.LowerBound

open Finset
open scoped Classical

variable {n : ℕ}

/-- The cells on both an unused row and an unused column of `S`. -/
abbrev freeBlock (S : Finset (Cell n)) : Finset (Cell n) :=
  openBlock (freeRows S) (freeCols S)

theorem mem_freeBlock {S : Finset (Cell n)} {c : Cell n} :
    c ∈ freeBlock S ↔ c.1 ∈ freeRows S ∧ c.2 ∈ freeCols S :=
  Finset.mem_product

theorem notMem_of_mem_freeBlock {S : Finset (Cell n)} {c : Cell n}
    (hc : c ∈ freeBlock S) : c ∉ S :=
  fun h => mem_freeRows.1 (mem_freeBlock.1 hc).1 c h rfl

theorem mem_freeBlock_of_matching_insert {S : Finset (Cell n)} {c : Cell n}
    (hc : c ∉ S) (hM : IsMatching (insert c S)) : c ∈ freeBlock S := by
  have different : ∀ z ∈ S, ¬ (z.1 = c.1 ∨ z.2 = c.2) := by
    intro z hz h
    have := hM z (mem_insert_of_mem hz) c (mem_insert_self _ _) h
    exact hc (this ▸ hz)
  exact mem_freeBlock.2 ⟨mem_freeRows.2 fun z hz h => different z hz (Or.inl h),
    mem_freeCols.2 fun z hz h => different z hz (Or.inr h)⟩

theorem matching_insert_of_mem_freeBlock {S : Finset (Cell n)} {c : Cell n}
    (hM : IsMatching S) (hc : c ∈ freeBlock S) : IsMatching (insert c S) := by
  obtain ⟨hr, hs⟩ := mem_freeBlock.1 hc
  have different : ∀ z ∈ S, ¬ (z.1 = c.1 ∨ z.2 = c.2) := by
    intro z hz h
    exact h.elim (mem_freeRows.1 hr z hz) (mem_freeCols.1 hs z hz)
  intro a ha b hb hab
  rcases mem_insert.1 ha with hac | haS
  · subst a
    rcases mem_insert.1 hb with rfl | hbS
    · rfl
    · exact (different b hbS (hab.imp Eq.symm Eq.symm)).elim
  · rcases mem_insert.1 hb with hbc | hbS
    · subst b
      exact (different a haS hab).elim
    · exact hM a haS b hbS hab

theorem matching_of_transversal {S : Finset (Cell n)} (hcard : S.card = n)
    (h : HasTransversal S) : IsMatching S :=
  isMatching_of_nu_eq_card (hcard.symm ▸ h)

theorem completes_iff_mem_freeBlock {S : Finset (Cell n)} (hM : IsMatching S)
    (hcard : S.card + 1 = n) (c : Cell n) : Completes c S ↔ c ∈ freeBlock S := by
  constructor
  · intro h
    have hc : c ∉ S := by
      intro hc
      rw [Completes, insert_eq_self.2 hc, nu_of_isMatching hM] at h
      omega
    have hi : (insert c S).card = n := by rw [card_insert_of_notMem hc, hcard]
    exact mem_freeBlock_of_matching_insert hc (matching_of_transversal hi h)
  · intro hc
    rw [Completes, nu_of_isMatching (matching_insert_of_mem_freeBlock hM hc),
      card_insert_of_notMem (notMem_of_mem_freeBlock hc), hcard]

/-- A matching with one stone missing has exactly one completing cell. -/
theorem exists_unique_completion {S : Finset (Cell n)} (hM : IsMatching S)
    (hcard : S.card + 1 = n) : ∃ d, ∀ c, Completes c S ↔ c = d := by
  have hr := card_freeRows hM
  have hc := card_freeCols hM
  obtain ⟨r, hr⟩ := card_eq_one.1 (show (freeRows S).card = 1 by omega)
  obtain ⟨s, hs⟩ := card_eq_one.1 (show (freeCols S).card = 1 by omega)
  refine ⟨(r, s), fun c => ?_⟩
  rw [completes_iff_mem_freeBlock hM hcard, mem_freeBlock, hr, hs]
  simp [Prod.ext_iff]

theorem notMem_occupied {p : Position n} {c : Cell n} :
    c ∉ p.occupied ↔ c ∉ p.X ∧ c ∉ p.O := by
  rw [Position.mem_occupied, not_or]

theorem disjoint_after_round {p : Position n} (hp : Disjoint p.X p.O) {x y : Cell n}
    (hx : x ∉ p.occupied) (hy : y ∉ (p.playX x).occupied) :
    Disjoint ((p.playX x).playO y).X ((p.playX x).playO y).O := by
  simp only [Position.playO_X, Position.playX_X, Position.playO_O, Position.playX_O,
    disjoint_insert_left, disjoint_insert_right]
  exact ⟨(notMem_occupied.1 hy).1, (notMem_occupied.1 hx).2, hp⟩

/-- Before O's final reply, fewer than `n²` cells are occupied. -/
theorem exists_unoccupied {p : Position n} (hn : 4 ≤ n)
    (hX : p.X.card ≤ n) (hO : p.O.card < n) : ∃ c, c ∉ p.occupied := by
  have hcard : p.occupied.card ≤ p.X.card + p.O.card := card_union_le _ _
  have hsq : n + n ≤ n * n := by
    calc n + n = n * 2 := by omega
      _ ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  by_contra! h
  have hu : p.occupied = univ := eq_univ_of_forall h
  rw [hu, card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  omega

/-- S1. O adds a stone to its matching, removing X's new stone from the free block
by occupying its row if that stone is in the block. -/
theorem opening_reply {p : Position n} (hM : IsMatching p.O) (hsize : p.O.card + 2 ≤ n)
    (hclear : ∀ c ∈ freeBlock p.O, c ∉ p.X) (x : Cell n) :
    ∃ y, y ∉ (p.playX x).occupied ∧ IsMatching (insert y p.O) ∧
      ∀ z ∈ freeBlock (insert y p.O), z ∉ insert x p.X := by
  have hr := card_freeRows hM
  have hc := card_freeCols hM
  have reply : ∀ y ∈ freeBlock p.O, y ≠ x →
      (x ∈ freeBlock p.O → x.1 = y.1) →
      y ∉ (p.playX x).occupied ∧ IsMatching (insert y p.O) ∧
        ∀ z ∈ freeBlock (insert y p.O), z ∉ insert x p.X := by
    intro y hy hyx hrow
    refine ⟨notMem_occupied.2 ⟨?_, notMem_of_mem_freeBlock hy⟩,
      matching_insert_of_mem_freeBlock hM hy, ?_⟩
    · simpa [mem_insert, hyx] using hclear y hy
    · intro z hz hzX
      obtain ⟨hzr, hzc⟩ := mem_freeBlock.1 hz
      rw [freeRows_insert, mem_erase] at hzr
      rw [freeCols_insert, mem_erase] at hzc
      have hzold := mem_freeBlock.2 ⟨hzr.2, hzc.2⟩
      rcases mem_insert.1 hzX with rfl | hzX
      · exact hzr.1 (hrow hzold)
      · exact hclear z hzold hzX
  by_cases hx : x ∈ freeBlock p.O
  · obtain ⟨r, hr⟩ := card_pos.1 (show 0 < ((freeCols p.O).erase x.2).card by
      rw [card_erase_of_mem (mem_freeBlock.1 hx).2]
      omega)
    refine ⟨(x.1, r), reply _ (mem_freeBlock.2 ⟨(mem_freeBlock.1 hx).1, mem_of_mem_erase hr⟩)
      (fun h => (ne_of_mem_erase hr) (congrArg Prod.snd h)) (fun _ => rfl)⟩
  · obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (freeRows p.O).card by omega)
    obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (freeCols p.O).card by omega)
    have hy : (r, s) ∈ freeBlock p.O := mem_freeBlock.2 ⟨hr, hs⟩
    exact ⟨(r, s), reply _ hy (fun h => hx (h ▸ hy)) (fun h => (hx h).elim)⟩

/-- S2 has two opposite empty corners to choose from, even after X's new stone. -/
theorem empty_diagonal {p : Position n} (hM : IsMatching p.O) (hsize : p.O.card + 2 = n)
    (hclear : ∀ c ∈ freeBlock p.O, c ∉ p.X) (x : Cell n) :
    ∃ f g, f ∈ freeBlock p.O ∧ g ∈ freeBlock p.O ∧ f.1 ≠ g.1 ∧ f.2 ≠ g.2 ∧
      f ∉ (p.playX x).occupied ∧ g ∉ (p.playX x).occupied := by
  have hR := card_freeRows hM
  have hC := card_freeCols hM
  obtain ⟨r, hr, s, hs, hrs⟩ := one_lt_card.1 (show 1 < (freeRows p.O).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < (freeCols p.O).card by omega)
  have legal : ∀ c ∈ freeBlock p.O, c ≠ x → c ∉ (p.playX x).occupied := by
    intro c hc hcx
    exact notMem_occupied.2 ⟨by simpa [mem_insert, hcx] using hclear c hc,
      notMem_of_mem_freeBlock hc⟩
  by_cases hx : x = (r, u) ∨ x = (s, v)
  · have hf : (r, v) ∈ freeBlock p.O := mem_freeBlock.2 ⟨hr, hv⟩
    have hg : (s, u) ∈ freeBlock p.O := mem_freeBlock.2 ⟨hs, hu⟩
    refine ⟨(r, v), (s, u), hf, hg, hrs, huv.symm, legal _ hf ?_, legal _ hg ?_⟩
    · rcases hx with rfl | rfl
      · exact fun h => huv (congrArg Prod.snd h).symm
      · exact fun h => hrs (congrArg Prod.fst h)
    · rcases hx with rfl | rfl
      · exact fun h => hrs (congrArg Prod.fst h).symm
      · exact fun h => huv (congrArg Prod.snd h)
  · have hf : (r, u) ∈ freeBlock p.O := mem_freeBlock.2 ⟨hr, hu⟩
    have hg : (s, v) ∈ freeBlock p.O := mem_freeBlock.2 ⟨hs, hv⟩
    exact ⟨(r, u), (s, v), hf, hg, hrs, huv, legal _ hf (fun h => hx (Or.inl h.symm)),
      legal _ hg (fun h => hx (Or.inr h.symm))⟩

end Transversal.LowerBound
