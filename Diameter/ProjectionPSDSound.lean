module

public import Diameter.ProjectionPSDCompare
public import Diameter.ProjectionPSDEntries

/-!
# Soundness of the integer replay for the finite matrix inequalities
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

open Spectral RegularGrid Perimeter

/-- The only trigonometric information required for the integer tests. -/
structure Grid (n : ℕ) : Prop where
  a : ∀ h ∈ layers n, ∀ k ∈ layers n,
    |(RegularGrid.D:ℝ) * layerA n h k - (A n h k:ℝ)| ≤ 1
  b : ∀ h ∈ layers n, ∀ k ∈ layers n,
    |(RegularGrid.D:ℝ) * layerB n h k - (B n h k:ℝ)| ≤ 1
  g : ∀ h ∈ layers n, |(RegularGrid.D:ℝ) * Spectral.g n h - (G n h:ℝ)| ≤ 1

variable {n h j : ℕ}

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

private theorem row_sound {w : DualInput} (hw : Row n h w) (hc : checkRow n h w = true) :
    MatrixCheck n h (w.real.P n h (constants2 n)) (w.real.Q n h (constants2 n))
      (w.real.R n h (constants2 n)) :=
  compare_sound hw.left hw.middle hw.right (and_true hc).2

theorem input_sound {w : DualInput} (hl : 16 ≤ n) (hu : n ≤ 126) (hg : Grid n)
    (hb : checkGrid n = true) (hw : checkInput n w = true) (hh : h ∈ layers n) :
    MatrixCheck n h (w.real.P n h (constants2 n)) (w.real.Q n h (constants2 n))
      (w.real.R n h (constants2 n)) := by
  simp only [checkInput,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨hc,hv⟩,hbox⟩,hxi⟩,hrow⟩ := hw
  have hboxes : BoxBounds w := ⟨hc,hbox,hv⟩
  have hi (k : ℕ) (hk : k ∈ layers n) := all_layers hxi k hk
  simp only [Bool.and_eq_true] at hi
  unfold checkGrid at hb
  obtain ⟨hG,hAB⟩ := and_true (all_layers hb h hh)
  have hab (k : ℕ) (hk : k ∈ layers n) := and_true (all_layers hAB k hk)
  have hr := all_layers hrow h hh
  refine row_sound ⟨hu,by omega,fun k hk => Price.exact (hi k hk).1.1,
    fun k hk => Price.exact (hi k hk).1.2,?_,
    hboxes.price_s (by omega) (and_true hr).1,hboxes.price_v,
    fun k hk => ⟨?_,(hab k hk).1⟩, fun k hk => ⟨?_,(hab k hk).2⟩,
    gamma_factor (hg.g h hh) hG⟩ hr
  · simpa only [DualInput.real,Int.cast_natCast] using Price.exact (hi h hh).2
  · simpa only [RegularGrid.D,Nat.cast_pow,Nat.cast_ofNat] using hg.a h hh k hk
  · simpa only [RegularGrid.D,Nat.cast_pow,Nat.cast_ofNat] using hg.b h hh k hk

theorem sound (hl : 16 ≤ n) (hu : n ≤ 126) (hg : Grid n) (hc : check n = true)
    (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    ∀ h ∈ layers n, MatrixCheck n h (w.P n h (constants2 n)) (w.Q n h (constants2 n))
      (w.R n h (constants2 n)) := by
  unfold check at hc
  obtain ⟨hb,hs⟩ := and_true hc
  obtain ⟨h₀,h₁⟩ := and_true (all_ok hs (j+1) (by omega) hj)
  rw [Nat.add_sub_cancel] at h₀ h₁
  have hi : checkInput n (input n j b) = true := by
    cases b
    · exact h₀
    · exact h₁
  exact fun h hh => input_sound hl hu hg hb hi hh

end Erdos1045.Cone.Plain.PSD
