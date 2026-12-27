module

public import Diameter.ConeDualPrices
import Diameter.BuildAfterFiltersGeo

@[expose] public section

namespace Erdos1045.Cone

def DualInput.Legal (w : DualInput) (n : ℕ) : Prop :=
  (∀ a ∈ w.splits, 0 < a.2.1 ∧ a.2.1 < a.1 ∧ a.1 ≤ n/2) ∧
  (∀ a ∈ w.boxes, 0 < a.1 ∧ a.1 < 1000 ∧ 0 < a.2.1 ∧ a.2.1 < 1000)

instance (w : DualInput) (n : ℕ) : Decidable (w.Legal n) := by
  unfold DualInput.Legal
  infer_instance

structure Dual.Legal (w : Dual) (n : ℕ) : Prop where
  edge : 0 ≤ w.edge
  log : 0 ≤ w.log
  mean : 0 ≤ w.mean
  far : 0 ≤ w.far
  proj : 0 ≤ w.proj
  radial : ∀ h, 0 ≤ w.radial h
  splits : ∀ a ∈ w.splits, 0 < a.2.1 ∧ a.2.1 < a.1 ∧ a.1 ≤ n/2 ∧ 0 ≤ a.2.2
  boxes : ∀ a ∈ w.boxes, 0 < a.1 ∧ a.1 < 1 ∧ 0 < a.2.1 ∧ a.2.1 < 1 ∧ 0 ≤ a.2.2

theorem DualInput.Legal.real {w : DualInput} {n : ℕ} (h : w.Legal n) : w.real.Legal n := by
  unfold DualInput.real
  refine ⟨by dsimp; positivity, by dsimp; positivity, by dsimp; positivity, by dsimp; positivity,
    by dsimp; positivity, fun _ => by dsimp; positivity, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨h₁,h₂,h₃⟩ := h.1 b hb
    exact ⟨h₁,h₂,h₃,by dsimp; positivity⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2 b hb
    dsimp
    refine ⟨by positivity, ?_, by positivity, ?_, by positivity⟩
    · rw [div_lt_one (by norm_num)]
      exact_mod_cast h₂
    · rw [div_lt_one (by norm_num)]
      exact_mod_cast h₄

end Erdos1045.Cone
