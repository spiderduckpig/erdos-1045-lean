module

public import Diameter.WordIsometry
public import Diameter.GraphOptimal

/-!
# Reduction after the saturation theorem

For the geometric part one need only rule out contacts of a single offset
on ordered optima in the positive gauge. The full count of contacts follows
from saturation.
-/

@[expose] public section

namespace Erdos1045.Word

/-- The single forbidden offset in the positive gauge. -/
def NoLong (m : ℕ) [NeZero m] : Prop :=
  ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Gauge x →
    ∀ i j, (j - i).val = m + 2 → ‖x i - x j‖ < 2

/-- The selection step concerns only optima already in the word chart. -/
def Selects (m : ℕ) [NeZero m] : Prop :=
  ∀ s x, Optimal x → Realization (m := m) s x → Balanced s

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

theorem noLong_iff_realization (hm : 2 ≤ m) :
    NoLong m ↔ ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Gauge x →
      ∃! s, Realization s x := by
  constructor
  · intro h x hx hb hg
    obtain ⟨s, ⟨ha, hc⟩, hu⟩ := (hx.word_iff_no_long hm hb).mpr (h x hx hb hg)
    exact ⟨s, ⟨ha, hx.1, hx.injective, hc, hb, hg⟩,
      fun t ht => hu t ⟨ht.anti, ht.contacts⟩⟩
  · intro h x hx hb hg
    obtain ⟨s, hs, _⟩ := h x hx hb hg
    exact (hx.word_iff_no_long hm hb).mp
      ⟨s, ⟨hs.anti, hs.contacts⟩, fun _ ht => Contacts.unique hm ht.2 hs.contacts⟩

theorem NoLong.reduce (h : NoLong m) (hm : 3 ≤ m) (hs : Selects m) (hz : Optimal z) :
    ∃ (e : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → ℂ),
      Optimal y ∧ Realization (canonical m) y ∧ SameDistances (z ∘ e) y := by
  refine reduce_optimal hm (fun _ hx hb => hx.diameterEdges_card (by omega) hb)
    ?_ hs hz
  intro x hx hb hg _
  obtain ⟨_, hr, _⟩ := (noLong_iff_realization (by omega : 2 ≤ m)).mp h x hx hb hg
  exact hr.contacts.opposite

/-- Given the offset and word-selection steps, the only further input
is uniqueness in the canonical chart. -/
theorem NoLong.description (h : NoLong m) (hm : 3 ≤ m) (hs : Selects m)
    (hu : ∀ x, Optimal x → Realization (canonical m) x → x = z) : Description z :=
  description_of_unique hm (fun _ => h.reduce hm hs) hu

/-- Form for localized comparison with a feasible candidate. -/
theorem description_of_no_long (hm : 3 ≤ m) (h : NoLong m) (hs : Selects m)
    (P : (Fin (2 * m) → ℂ) → Prop)
    (hlocal : ∀ x, Optimal x → Realization (canonical m) x → P x)
    (hf : Feasible z) (hi : Function.Injective z)
    (hcmp : ∀ x, Realization (canonical m) x → P x →
      Real.log (Δ z) ≤ Real.log (Δ x) → x = z) : Description z := by
  apply h.description hm hs
  intro x hx hr
  exact hcmp x hr (hlocal x hx hr) (Real.log_le_log (Δ_pos_iff.mpr hi) (hx.maximal hf))

end Erdos1045.Word
