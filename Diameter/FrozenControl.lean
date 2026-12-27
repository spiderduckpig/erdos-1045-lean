module

public import Diameter.Defs
public import Diameter.FrozenState
public import Diameter.ConeControl
import Diameter.BuildAfterConeMatchLarge

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset
open Tail (grid ratios Pair)
open Cone (ratio)
open Perimeter (layers mem_layers)
open Erdos1045.Spectral (w chord chord_sub chord_w chord_reverse energy)

variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] in
theorem layer_of_short {a : ZMod n} (ha : a ≠ 0) (h : 2 * a.val ≤ n) :
    a.val ∈ layers n := by
  have h₀ := (ZMod.val_ne_zero _).mpr ha
  exact mem_layers.mpr ⟨by omega, by omega⟩

theorem pair_layer (z : Fin n → ℂ) (p : Pair n) :
    ∃ k ∈ layers n, ∃ i : Fin n, ratios (grid z) p = ratio z k i := by
  have hh (a i : ZMod n) (ha : a ≠ 0) (hk : 2 * a.val ≤ n) :
      ∃ k ∈ layers n, ∃ j : Fin n, chord (grid z) a i = ratio z k j := by
    obtain ⟨j,rfl⟩ := (ZMod.finEquiv n).surjective i
    exact ⟨a.val, layer_of_short ha hk, j, by rw [ratio_eq, ZMod.natCast_zmod_val]⟩
  have h := Tail.pair_ne_zero p
  by_cases hs : 2 * p.val.1.val ≤ n
  · exact hh _ _ h hs
  have : NeZero p.val.1 := ⟨h⟩
  have hk : 2 * (-p.val.1).val ≤ n := by rw [ZMod.val_neg_of_ne_zero]; omega
  unfold ratios
  rw [← chord_reverse (grid z) p.val.1 p.val.2]
  exact hh _ _ (neg_ne_zero.mpr h) hk

theorem energy_layers (z : ZMod n → ℂ) :
    energy z = ∑ k ∈ layers n, Perimeter.weight n k * ∑ i, ‖chord z k i‖ ^ 2 := by
  let f (a : ZMod n) := ∑ i, ‖chord z a i‖ ^ 2
  have h (a : ZMod n) : f (-a) = f a := by
    have he := Equiv.sum_comp (Equiv.addRight a) (fun i => ‖chord z (-a) i‖ ^ 2)
    unfold f
    rw [← he]
    exact sum_congr rfl (fun i _ => by
      change ‖chord z (-a) (i + a)‖ ^ 2 = _
      rw [chord_reverse])
  have hz : f 0 = 0 := by simp [f]
  change (∑ a, f a) / 2 = ∑ k ∈ layers n, Perimeter.weight n k * f k
  rw [Erdos1045.Spectral.sum_cyclic_layers f h, hz, zero_add, mul_div_cancel_left₀ _ two_ne_zero]

theorem deviation_total (z : Fin n → ℂ) :
    sizeSq (fun p => ratios (grid z) p - 1) =
      ∑ k ∈ layers n, Perimeter.weight n k * ∑ i, ‖ratio z k i - 1‖ ^ 2 := by
  have he : (fun p => ratios (grid z) p - 1) = ratios (fun i => grid z i - w i) := by
    funext p
    rw [ratios, ratios, chord_sub, chord_w (Tail.pair_ne_zero p)]
  rw [he, Tail.sizeSq_ratios, energy_layers]
  refine sum_congr rfl fun k hk => congrArg (Perimeter.weight n k * ·) ?_
  have hk₀ : (k : ZMod n) ≠ 0 := by
    have hs := mem_layers.mp hk
    intro e
    have he' := congrArg ZMod.val e
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < n), ZMod.val_zero] at he'
    omega
  refine Fintype.sum_equiv (ZMod.finEquiv n).symm.toEquiv _ _ ?_
  intro i
  change _ = ‖ratio z k ((ZMod.finEquiv n).symm i) - 1‖ ^ 2
  rw [ratio_eq, RingEquiv.apply_symm_apply, chord_sub, chord_w hk₀]

structure Controlled (z : Fin n → ℂ) : Prop where
  radius : ∀ p : Pair n, 0.47 ≤ ‖ratios (grid z) p‖ ∧ ‖ratios (grid z) p‖ ≤ 1.8
  sector : ∀ p : Pair n, |(ratios (grid z) p).arg| ≤ 0.27
  cut : sizeSq (fun p => ratios (grid z) p - 1) ≤ 3.5

theorem control {z : Fin (2 * m) → ℂ} (hn : 128 ≤ 2 * m) (ho : BoundaryOrder z)
    (hz : Optimal z) (hg : Word.Gauge z) : Controlled z := by
  have hl := Cone.optimal_localized hn ho hz hg
  have hr := Cone.all_radii hn hz.1 hz.injective hl.edge hl.entropy.le
  have ha := Cone.all_angles hn (Cone.optimal_caps hn ho hz hg) hr hl.edge hl.entropy.le
  constructor
  · intro p
    obtain ⟨k, hk, i, he⟩ := pair_layer z p
    rw [he]
    exact hr k hk i
  · intro p
    obtain ⟨k, hk, i, he⟩ := pair_layer z p
    rw [he]
    exact ha k hk i
  · rw [deviation_total]
    exact (Cone.full_deviation hr hl.full).le

end Erdos1045.Frozen
