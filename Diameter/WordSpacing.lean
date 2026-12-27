module

public import Diameter.WordPeriods
import Diameter.BuildAfterWordDescriptions

/-!
# Recovering the contact word from its leaves

Opposite the start of a positive run is the start of a negative run.
Thus the labels with just one diameter partner determine every contact.
For the balanced orbit those labels have gaps differing by at most one.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset

variable {m : ℕ} [NeZero m] {s u : Fin (2 * m) → Bool} {x y : Fin (2 * m) → ℂ}

theorem Anti.change_iff_rise (hs : Anti s) (i : Fin (2 * m)) :
    s (i - 1) ≠ s i ↔ i ∈ rises s ∨ i + half m ∈ rises s := by
  rw [mem_rises, mem_rises, show i + half m - 1 = i - 1 + half m by abel, hs, hs]
  cases s (i - 1) <;> cases s i <;> decide

theorem rise_shift (s : Fin (2 * m) → Bool) (i t : Fin (2 * m)) :
    i ∈ rises (fun j => s (j + t)) ↔ i + t ∈ rises s := by
  rw [mem_rises, mem_rises, show i - 1 + t = i + t - 1 by abel]

theorem Anti.eq_of_rises (hs : Anti s) (hu : Anti u) (he : rises s = rises u) : s = u := by
  have hp : 0 < (rises s).card := by
    rw [hs.card_rises]
    obtain ⟨k, hk⟩ := hs.odd_cuts
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hp
  have ht' : t ∈ rises u := he ▸ ht
  have h₀ : s t = u t :=
    ((mem_rises t).mp ht).2.trans ((mem_rises t).mp ht').2.symm
  have hc : cuts (fun i => s (i + t)) = cuts (fun i => u (i + t)) := by
    ext i
    rw [mem_cuts, mem_cuts, (hs.shift t).change_iff_rise, (hu.shift t).change_iff_rise,
      rise_shift, rise_shift, rise_shift, rise_shift, he]
  have h := (hs.shift t).eq_of_cuts (hu.shift t) (by simpa only [zero_add] using h₀) hc
  funext i
  simpa only [sub_add_cancel] using congrFun h (i - t)

theorem Contacts.eq_of_leaves (hx : Contacts s x) (hy : Contacts u y) (hs : Anti s)
    (hu : Anti u) (he : leaves x = leaves y) : s = u :=
  hs.eq_of_rises hu (hx.leaves_eq.symm.trans (he.trans hy.leaves_eq))

/-- In boundary order, the cyclic gaps are m−d, 2d and m−d,
where d is the nearest integer to m/3. -/
def SpacedLeaves (x : Fin (2 * m) → ℂ) : Prop :=
  ∃ t : Fin (2 * m), ∀ i : Fin (2 * m), i + t ∈ leaves x ↔
    i.val = 0 ∨ i.val = m - width m ∨ i.val = m + width m

theorem Contacts.balanced_iff_spaced (hx : Contacts s x) (hm : 3 ≤ m) (hs : Anti s) :
    Balanced s ↔ SpacedLeaves x := by
  rw [Balanced.iff_canonical hm]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    rw [hx.leaves_eq, ← rise_shift, show (fun j => s (j + t)) = canonical m from funext ht,
      canonical_rises hm]
  · rintro ⟨t, ht⟩
    refine ⟨t, congrFun ((hs.shift t).eq_of_rises (anti_canonical m) ?_)⟩
    ext i
    rw [rise_shift, ← hx.leaves_eq, ht, canonical_rises hm]

theorem Canonical.unique_partner_iff (h : Canonical x) (hm : 3 ≤ m) (i : Fin (2 * m)) :
    (∃! j, ‖x i - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = m - width m ∨ i.val = m + width m := by
  rw [← mem_leaves, h.2.2.leaves_eq, canonical_rises hm]

end Erdos1045.Word
