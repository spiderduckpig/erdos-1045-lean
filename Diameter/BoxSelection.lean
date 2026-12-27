module

public import Diameter.Defs
public import Diameter.BoxClass
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset

variable {m : ℕ} [NeZero m] {s t : Fin (2 * m) → Bool} {r u v : ℕ}

/-- The kernel test required strictly between the shortest and longest runs. -/
def FarBound (m : ℕ) : Prop :=
  ∀ j, Far m j → kernel (2 * m) j < -0.083

def Between (m r v : ℕ) : Prop := ∀ j, r < j → j < v → Far m j

def LocalTriple (s : Fin (2 * m) → Bool) : Prop :=
  ∃ r u v, Sorted s r u v ∧ Between m r v

def ShortMove (s t : Fin (2 * m) → Bool) : Prop :=
  ∃ i j : Fin (2 * m), 0 < (j - i).val ∧ 24 * (j - i).val < 2 * m ∧ s i ≠ s j ∧
    t = switch (switch s i) j

def Move (s t : Fin (2 * m) → Bool) : Prop :=
  (∃ i, t = switch s i) ∨ ShortMove s t

/-- The two alternatives obtained by sorting the free arcs. -/
def ArcConclusion (s : Fin (2 * m) → Bool) : Prop :=
  LocalTriple s ∨ ∃ t, ShortMove s t ∧ 13 < scaledGain s t

theorem ShortMove.anti (h : ShortMove s t) (hs : Anti s) : Anti t := by
  obtain ⟨i, j, _, _, _, rfl⟩ := h
  exact anti_switch (anti_switch hs i) j

theorem Move.anti (h : Move s t) (hs : Anti s) : Anti t := by
  rcases h with ⟨i, rfl⟩ | h
  · exact anti_switch hs i
  · exact h.anti hs

theorem switch_count (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    (univ.filter fun j => s j ≠ switch s i j).card ≤ 2 := by
  have h : (univ.filter fun j => s j ≠ switch s i j) ⊆ {i, i + half m} := by
    intro j hj
    have he := (mem_filter.mp hj).2
    simp only [mem_insert, mem_singleton]
    by_contra hn
    exact he (by simp [switch, hn])
  exact (card_le_card h).trans (by simp [Ne.symm (half_ne_self i)])

theorem Move.count (h : Move s t) : (univ.filter fun i => s i ≠ t i).card ≤ 4 := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, _, _, _, rfl⟩
  · exact (switch_count s i).trans (by decide)
  let u := switch s i
  have hh : (univ.filter fun k => s k ≠ switch u j k) ⊆
      (univ.filter fun k => s k ≠ u k) ∪ (univ.filter fun k => u k ≠ switch u j k) := by
    intro k hk
    have he := (mem_filter.mp hk).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h₀ : s k = u k
    · exact Or.inr (h₀ ▸ he)
    · exact Or.inl h₀
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (switch_count s i) (switch_count u j)))

theorem transfer_lower (hk : FarBound m) (hb : Between m r v) (h : r + 2 ≤ v) :
    6.5 * ((v - 1 - r : ℕ) : ℝ) < transferGain m r (v - 1) := by
  apply transferGain_lower (by omega)
  intro j hj hj'
  exact price_lower (NeZero.pos m) (hk _ (hb j hj (by omega)))

theorem Sorted.improvement (h : Sorted s r u v) (hk : FarBound m) (hb : Between m r v)
    (h₀ : r + 2 ≤ v) :
    ∃ i, LocalTriple (switch s i) ∧
      6.5 * ((v - 1 - r : ℕ) : ℝ) < scaledGain s (switch s i) := by
  obtain ⟨i, r', u', v', h', hr', hv', _, _, _, hg⟩ := h.step h₀
  refine ⟨i, ⟨r', u', v', h', fun j hj hj' => hb j (by omega) (by omega)⟩, ?_⟩
  rw [hg]
  exact transfer_lower hk hb h₀

theorem LocalTriple.improve (h : LocalTriple s) (hk : FarBound m) (hn : ¬ Balanced s) :
    ∃ i, LocalTriple (switch s i) ∧ 6.5 < scaledGain s (switch s i) := by
  obtain ⟨r, u, v, h, hb⟩ := h
  have h₀ : r + 2 ≤ v := by
    by_contra hn'
    exact hn (h.balanced (by omega))
  obtain ⟨i, hi, hg⟩ := h.improvement hk hb h₀
  have hc : (1 : ℝ) ≤ ((v - 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ v - 1 - r by omega)
  exact ⟨i, hi, by linarith⟩

theorem ArcConclusion.improve (h : ArcConclusion s) (hk : FarBound m) (hn : ¬ Balanced s) :
    ∃ t, Move s t ∧ 6.5 < scaledGain s t := by
  rcases h with h | ⟨t, ht, hg⟩
  · obtain ⟨i, _, hi⟩ := h.improve hk hn
    exact ⟨_, Or.inl ⟨i, rfl⟩, hi⟩
  · exact ⟨_, Or.inr ht, by linarith⟩

theorem ArcConclusion.tail_move (h : ArcConclusion s) (hk : FarBound m)
    (hs : Anti s) (hn : ¬ Balanced s) :
    ∃ t, Anti t ∧ (univ.filter fun i => s i ≠ t i).card ≤ 4 ∧
      6 ≤ ((2 * m : ℕ) : ℝ) ^ 2 * (score t - score s) := by
  obtain ⟨t, ht, hg⟩ := h.improve hk hn
  exact ⟨t, ht.anti hs, ht.count, (show (6 : ℝ) ≤ 6.5 by norm_num).trans hg.le⟩

omit [NeZero m] in
/-- A local improvement rule only needs to hold at or above the explicit trial. -/
theorem nonneg_of_improve {P : (Fin (2 * m) → Bool) → Prop}
    (h : ∀ x, P x → loss x < 0 → ∃ y, P y ∧ 0 < scaledGain x y)
    (hs : P s) : 0 ≤ loss s := by
  classical
  let S := univ.filter P
  have hS : s ∈ S := mem_filter.mpr ⟨mem_univ _, hs⟩
  obtain ⟨x, hx, hm⟩ := S.exists_min_image loss ⟨s, hS⟩
  by_contra! hbad
  obtain ⟨y, hy, hgain⟩ := h x (mem_filter.mp hx).2 ((hm s hS).trans_lt hbad)
  have hy' := hm y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  linarith [loss_trans x y]

theorem LocalTriple.nonneg (h : LocalTriple s) (hk : FarBound m) : 0 ≤ loss s := by
  refine nonneg_of_improve (P := LocalTriple) ?_ h
  intro x hx hl
  have hn : ¬ Balanced x := fun hb => hl.ne (loss_balanced hb)
  obtain ⟨i, hi, hg⟩ := hx.improve hk hn
  exact ⟨_, hi, by linarith⟩

theorem loss_nonneg_of_arcs (hk : FarBound m)
    (ha : ∀ x : Fin (2 * m) → Bool, Anti x → loss x < 0 → ArcConclusion x)
    (hs : Anti s) : 0 ≤ loss s := by
  refine nonneg_of_improve (P := Anti) ?_ hs
  intro x hx hl
  have hn : ¬ Balanced x := fun hb => hl.ne (loss_balanced hb)
  obtain ⟨y, hy, hg⟩ := (ha x hx hl).improve hk hn
  exact ⟨y, hy.anti hx, by linarith⟩

theorem score_le_of_loss (h : 0 ≤ loss s) : score s ≤ score (canonical m) := by
  have hm := NeZero.pos m
  have hp : 0 < ((2 * m : ℕ) : ℝ) ^ 2 := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hp)

theorem Sorted.small_spread (h : Sorted s r u v) (hk : FarBound m) (hb : Between m r v)
    (hl : loss s ≤ 13) : v ≤ r + 2 := by
  by_contra! hbad
  obtain ⟨i, hi, hg⟩ := h.improvement hk hb (by omega)
  have hc : (2 : ℝ) ≤ ((v - 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ v - 1 - r by omega)
  linarith [hi.nonneg hk, loss_trans s (switch s i)]

theorem LocalTriple.top_two (h : LocalTriple s) (hk : FarBound m) (hl : loss s ≤ 13) :
    Balanced s ∨ Runner s := by
  obtain ⟨r, u, v, h, hb⟩ := h
  have hv := h.small_spread hk hb hl
  by_cases hv' : v ≤ r + 1
  · exact Or.inl (h.balanced hv')
  · obtain rfl : v = r + 2 := by omega
    exact Or.inr ⟨r, u, h⟩

theorem LocalTriple.separation (h : LocalTriple s) (hk : FarBound m)
    {d : ℝ} (hd : d ≤ 13) (hp : d < price m (width m)) (hn : ¬ Balanced s) : d < loss s := by
  by_contra! hbad
  have hr := (h.top_two hk (hbad.trans hd)).resolve_left hn
  exact hbad.not_gt (hr.gap.symm ▸ hp)

theorem Sorted.medium_spread (h : Sorted s r u v) (hk : FarBound m) (hb : Between m r v)
    (hp : 12 < price m (width m)) (hl : loss s ≤ 27) : v ≤ r + 3 := by
  by_contra! hbad
  obtain ⟨i, r', u', v', h', hr', hv', _, ht', hs', he⟩ := h.step (by omega)
  have hc : (3 : ℝ) ≤ ((v - 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ≤ v - 1 - r by omega)
  have hg := transfer_lower hk hb (show r + 2 ≤ v by omega)
  have h₀ := loss_trans s (switch s i)
  have hb' : Between m r' v' := fun j hj hj' => hb j (by omega) (by omega)
  have hv := h'.small_spread hk hb' (by linarith)
  have ht : v' = r' + 2 := by omega
  subst v'
  linarith [h'.gap_two]

end Erdos1045.Box
