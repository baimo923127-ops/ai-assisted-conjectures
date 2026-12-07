import project.LowerBoundThreats
import project.Stealing

/-! O's replies from the opening through X's last two moves in the lower-bound argument. -/

namespace Transversal.LowerBound

open Finset
open scoped Classical

variable {n : ℕ}

/-- A legal O reply that wins immediately or denies the remaining budget defeats X's move. -/
theorem not_xCanWin_succ_of_reply {k : ℕ} {p : Position n} (hX : ¬ HasTransversal p.X)
    (reply : ∀ x, x ∉ p.occupied → ¬ HasTransversal (p.playX x).X ∧
      ∃ y, y ∉ (p.playX x).occupied ∧ (HasTransversal ((p.playX x).playO y).O ∨
        ¬ XCanWin k ((p.playX x).playO y))) : ¬ XCanWin (k + 1) p := by
  rintro (h | ⟨x, hx, h | ⟨_, hall⟩⟩)
  · exact hX h
  · exact (reply x hx).1 h
  · obtain ⟨_, y, hy, hwin | hnext⟩ := reply x hx
    · exact (hall y hy).1 hwin
    · exact hnext (hall y hy).2

/-- With a budget of one, an existing transversal or a legal completing cell is necessary. -/
theorem not_xCanWin_one_iff {p : Position n} :
    ¬ XCanWin 1 p ↔ ¬ HasTransversal p.X ∧ ∀ c, ¬ Threatens p.occupied p.X c := by
  constructor
  · intro h
    exact ⟨fun ht => h (xCanWin_of_hasTransversal ht),
      fun _ hc => h (xCanWin_one hc.1 hc.2)⟩
  · rintro ⟨hX, hthreat⟩ (h | ⟨x, hx, h | ⟨⟨y, hy⟩, hall⟩⟩)
    · exact hX h
    · exact hthreat x ⟨hx, h⟩
    · exact hthreat x ⟨hx, (hall y hy).2⟩

private theorem notMem_occupied_playO {p : Position n} {c y : Cell n} :
    c ∉ (p.playO y).occupied ↔ c ≠ y ∧ c ∉ p.occupied := by
  simp only [notMem_occupied, Position.playO_X, Position.playO_O, mem_insert, not_or]
  tauto

/-- S3 with at most one threat. O takes that cell if present, or any free cell otherwise. -/
theorem block_final_threat {p : Position n} (hn : 4 ≤ n) (hX : p.X.card ≤ n)
    (hO : p.O.card < n) (hno : ¬ HasTransversal p.X)
    (hsingle : ∀ f g, Threatens p.occupied p.X f → Threatens p.occupied p.X g → f = g) :
    ∃ y, y ∉ p.occupied ∧ ¬ XCanWin 1 (p.playO y) := by
  by_cases h : ∃ f, Threatens p.occupied p.X f
  · obtain ⟨f, hf⟩ := h
    refine ⟨f, hf.1, not_xCanWin_one_iff.2 ⟨hno, fun g hg => ?_⟩⟩
    obtain ⟨hgf, hfree⟩ := notMem_occupied_playO.1 hg.1
    exact hgf (hsingle g f ⟨hfree, hg.2⟩ hf)
  · obtain ⟨y, hy⟩ := exists_unoccupied hn hX hO
    exact ⟨y, hy, not_xCanWin_one_iff.2 ⟨hno,
      fun g hg => h ⟨g, (notMem_occupied_playO.1 hg.1).2, hg.2⟩⟩⟩

/-- After S2 in the conflict case, O has an empty completion outside X's free block
whenever X has a single conflict. -/
def CounterThreat (p : Position n) : Prop :=
  ∃ f, Threatens p.occupied p.O f ∧ (SingleConflict p.X → f ∉ freeBlock p.X)

/-- S2 when X is a matching. The unique completion must be occupied by O after the reply. -/
theorem block_completion_reply {p : Position n} (hn : 4 ≤ n) (hM : IsMatching p.X)
    (hX : p.X.card + 1 = n) (hO : p.O.card < n) :
    ∃ y, y ∉ p.occupied ∧ ∃ d ∈ (p.playO y).O, ∀ c, Completes c p.X ↔ c = d := by
  obtain ⟨d, hd⟩ := exists_unique_completion hM hX
  by_cases hdO : d ∈ p.O
  · obtain ⟨y, hy⟩ := exists_unoccupied hn (by omega) hO
    exact ⟨y, hy, d, mem_insert_of_mem hdO, hd⟩
  · have hdX := notMem_of_mem_freeBlock ((completes_iff_mem_freeBlock hM hX d).1
      ((hd d).2 rfl))
    exact ⟨d, notMem_occupied.2 ⟨hdX, hdO⟩, d, mem_insert_self _ _, hd⟩

/-- S2 when X has a conflict. O takes one empty corner and reserves the opposite one. -/
theorem counter_threat_reply {p : Position n} (hM : IsMatching p.O)
    (hO : p.O.card + 2 = n) (hclear : ∀ c ∈ freeBlock p.O, c ∉ p.X)
    (x : Cell n) (hX : (p.playX x).X.card + 1 = n) :
    ∃ y, y ∉ (p.playX x).occupied ∧ CounterThreat ((p.playX x).playO y) := by
  obtain ⟨f, g, hf, hg, hrow, hcol, hffree, hgfree⟩ := empty_diagonal hM hO hclear x
  have reserve : ∀ {a b}, a ∈ freeBlock p.O → b ∈ freeBlock p.O →
      a.1 ≠ b.1 → a.2 ≠ b.2 → a ∉ (p.playX x).occupied →
      (SingleConflict (p.playX x).X → a ∉ freeBlock (p.playX x).X) →
      CounterThreat ((p.playX x).playO b) := by
    intro a b ha hb hr hc haFree hOutside
    refine ⟨a, ⟨notMem_occupied_playO.2 ⟨fun e => hr (congrArg Prod.fst e), haFree⟩, ?_⟩,
      hOutside⟩
    have hsize : (insert b p.O).card + 1 = n := by
      rw [card_insert_of_notMem (notMem_of_mem_freeBlock hb)]
      omega
    apply (completes_iff_mem_freeBlock (matching_insert_of_mem_freeBlock hM hb) hsize a).2
    obtain ⟨haR, haC⟩ := mem_freeBlock.1 ha
    apply mem_freeBlock.2
    rw [freeRows_insert, freeCols_insert]
    exact ⟨mem_erase.2 ⟨hr, haR⟩, mem_erase.2 ⟨hc, haC⟩⟩
  by_cases h : SingleConflict (p.playX x).X ∧ f ∈ freeBlock (p.playX x).X
  · refine ⟨f, hffree, reserve hg hf hrow.symm hcol.symm hgfree (fun _ hgX => ?_)⟩
    obtain ⟨hfR, hfC⟩ := mem_freeBlock.1 h.2
    obtain ⟨hgR, hgC⟩ := mem_freeBlock.1 hgX
    rcases h.1.free_line hX with hR | hC
    · exact hrow (card_le_one.1 hR.le _ hfR _ hgR)
    · exact hcol (card_le_one.1 hC.le _ hfC _ hgC)
  · exact ⟨g, hgfree, reserve hf hg hrow hcol hffree (fun hS hfX => h ⟨hS, hfX⟩)⟩

/-- Case A. The blocked completion persists after X's next move, leaving at most one threat. -/
theorem defend_matching {p : Position n} (hn : 4 ≤ n) (hX : p.X.card + 1 = n)
    (hO : p.O.card < n)
    (hblock : ∃ d ∈ p.O, ∀ c, Completes c p.X ↔ c = d) : ¬ XCanWin 2 p := by
  obtain ⟨d, hdO, hd⟩ := hblock
  apply not_xCanWin_succ_of_reply (not_hasTransversal_of_card_lt (by omega : p.X.card < n))
  intro x hx
  have hcard : (p.playX x).X.card = n := by
    rw [Position.playX_X, card_insert_of_notMem (notMem_occupied.1 hx).1, hX]
  have hno : ¬ HasTransversal (p.playX x).X := fun h =>
    (notMem_occupied.1 hx).2 (((hd x).1 h).symm ▸ hdO)
  have hM : ¬ IsMatching (p.playX x).X := fun h =>
    hno ((nu_of_isMatching h).trans hcard)
  have hdu : Completes d (p.playX x).X := by
    apply hasTransversal_mono _ ((hd d).2 rfl)
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem hc)
  have unique : ∀ f g, Threatens (p.playX x).occupied (p.playX x).X f →
      Threatens (p.playX x).occupied (p.playX x).X g → f = g := by
    intro f g hf hg
    have hfd : f ≠ d := fun h => (notMem_occupied.1 hf.1).2 (h.symm ▸ hdO)
    rcases third_completion_eq hcard hM hfd hf.2 hdu hg.2 with h | h
    · exact h.symm
    · exact ((notMem_occupied.1 hg.1).2 (h.symm ▸ hdO)).elim
  obtain ⟨y, hy, hnext⟩ := block_final_threat hn hcard.le hO hno unique
  exact ⟨hno, y, hy, Or.inr hnext⟩

/-- Case B. Two threats let O win at its reserved cell. A single threat can be blocked. -/
theorem defend_conflict {p : Position n} (hn : 4 ≤ n) (hX : p.X.card + 1 = n)
    (hO : p.O.card < n) (hM : ¬ IsMatching p.X) (hcounter : CounterThreat p) :
    ¬ XCanWin 2 p := by
  apply not_xCanWin_succ_of_reply (not_hasTransversal_of_card_lt (by omega : p.X.card < n))
  intro x hx
  have hcard : (p.playX x).X.card = n := by
    rw [Position.playX_X, card_insert_of_notMem (notMem_occupied.1 hx).1, hX]
  have hno : ¬ HasTransversal (p.playX x).X := fun h =>
    hM ((matching_of_transversal hcard h).subset (subset_insert _ _))
  refine ⟨hno, ?_⟩
  by_cases h : ∃ f g, f ≠ g ∧ Threatens (p.playX x).occupied (p.playX x).X f ∧
      Threatens (p.playX x).occupied (p.playX x).X g
  · obtain ⟨f, g, hfg, hf, hg⟩ := h
    obtain ⟨hsingle, hxblock⟩ :=
      two_completions_of_insert hM (notMem_occupied.1 hx).1 hcard hfg hf.2 hg.2
    obtain ⟨d, hd, hOutside⟩ := hcounter
    obtain ⟨hdX, hdO⟩ := notMem_occupied.1 hd.1
    have hdx : d ≠ x := fun e => hOutside hsingle (e.symm ▸ hxblock)
    exact ⟨d, notMem_occupied.2 ⟨by simpa [mem_insert, hdx] using hdX, hdO⟩, Or.inl hd.2⟩
  · obtain ⟨y, hy, hnext⟩ := block_final_threat hn hcard.le hO hno
      (fun f g hf hg => by
        by_contra hfg
        exact h ⟨f, g, hfg, hf, hg⟩)
    exact ⟨y, hy, Or.inr hnext⟩

/-- Opening invariant at the start of X's turn, after both players have played `k` stones. -/
structure Opening (k : ℕ) (p : Position n) : Prop where
  cardX : p.X.card = k
  cardO : p.O.card = k
  disjoint : Disjoint p.X p.O
  matchO : IsMatching p.O
  clear : ∀ c ∈ freeBlock p.O, c ∉ p.X

/-- Transition from the opening to the last two X moves using S2. -/
theorem defend_three {k : ℕ} {p : Position n} (hn : 4 ≤ n) (hk : k + 2 = n)
    (hp : Opening k p) : ¬ XCanWin 3 p := by
  have hX := hp.cardX
  have hO := hp.cardO
  apply not_xCanWin_succ_of_reply (not_hasTransversal_of_card_lt (by omega : p.X.card < n))
  intro x hx
  have hX' : (p.playX x).X.card = k + 1 := by
    rw [Position.playX_X, card_insert_of_notMem (notMem_occupied.1 hx).1, hX]
  have hsize : (p.playX x).X.card + 1 = n := by omega
  have hO' : (p.playX x).O.card = k := hO
  have hreply : ∀ y, y ∉ (p.playX x).occupied → ((p.playX x).playO y).O.card < n := by
    intro y hy
    rw [Position.playO_O, card_insert_of_notMem (notMem_occupied.1 hy).2, hO']
    omega
  refine ⟨not_hasTransversal_of_card_lt (by omega), ?_⟩
  by_cases hM : IsMatching (p.playX x).X
  · obtain ⟨y, hy, hd⟩ := block_completion_reply hn hM hsize (by omega)
    exact ⟨y, hy, Or.inr (defend_matching hn hsize (hreply y hy) hd)⟩
  · obtain ⟨y, hy, hcounter⟩ := counter_threat_reply hp.matchO (by omega) hp.clear x hsize
    exact ⟨y, hy, Or.inr (defend_conflict hn hsize (hreply y hy) hM hcounter)⟩

/-- S1 preserves the opening invariant until S2 is used at `k = n - 2`. -/
theorem opening_safe (hn : 4 ≤ n) :
    ∀ m k : ℕ, k + m + 2 = n → ∀ p : Position n, Opening k p → ¬ XCanWin (m + 3) p := by
  intro m
  induction m with
  | zero =>
    intro k hk p hp
    exact defend_three hn (by omega) hp
  | succ m ih =>
    intro k hk p hp
    have hX := hp.cardX
    have hO := hp.cardO
    apply not_xCanWin_succ_of_reply (not_hasTransversal_of_card_lt (by omega : p.X.card < n))
    intro x hx
    have hX' : (p.playX x).X.card = k + 1 := by
      rw [Position.playX_X, card_insert_of_notMem (notMem_occupied.1 hx).1, hX]
    obtain ⟨y, hy, hmatch, hclear⟩ := opening_reply hp.matchO (by omega) hp.clear x
    have hO' : ((p.playX x).playO y).O.card = k + 1 := by
      rw [Position.playO_O, card_insert_of_notMem (notMem_occupied.1 hy).2, Position.playX_O, hO]
    exact ⟨not_hasTransversal_of_card_lt (by omega), y, hy,
      Or.inr (ih (k + 1) (by omega) _ ⟨hX', hO', disjoint_after_round hp.disjoint hx hy,
        hmatch, hclear⟩)⟩

end Transversal.LowerBound
