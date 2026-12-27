module

public import Diameter.Defs
public import Diameter.IntervalRotations
public import Diameter.ConeField
import Diameter.BuildAfterStationaryGrid58Part01

@[expose] public section

namespace Erdos1045.GridAngle

open Finset Real Cone Secant
open scoped Fin.NatCast

/-- The supporting line of entropy at a proposed outer radius. -/
theorem phi_tangent {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (1 - 1 / r) * (x-r) ≤ phi x - phi r := by
  have h := log_le_sub_one_of_pos (div_pos hx hr)
  rw [log_div hx.ne' hr.ne'] at h
  unfold phi
  rw [sub_mul, div_mul_eq_mul_div, one_mul, sub_div, div_self hr.ne']
  linarith only [h]

theorem mass_le {ι : Type*} [Fintype ι] (s : Finset ι) {x : ι → ℝ} {r : ℝ}
    (hr : 1 < r) (hx : ∀ i, 0 < x i)
    (hu : ∑ i, phi (x i) ≤ s.card * phi r) : ∑ i ∈ s, x i ≤ s.card * r := by
  have hp : 0 < 1 - 1/r := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)
  have ht := sum_le_sum (s := s) fun i _ ↦ phi_tangent (zero_lt_one.trans hr) (hx i)
  have hv : ∑ i ∈ s, phi (x i) ≤ ∑ i, phi (x i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ phi_nonneg (hx i))
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const,
    nsmul_eq_mul] at ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (ht.trans (sub_nonpos.mpr (hv.trans hu))) hp)

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {R r : ℝ}

theorem chord_le_mass (hi : Function.Injective z) (hk : k ∈ Perimeter.layers n)
    (hr : 1 < r) (hu : Perimeter.V z 1 1 ≤ k * phi r) (i : Fin n) :
    ‖displacement z k i‖ ≤ (2 * sin (π / n)) * (k * r) := by
  obtain ⟨hk₀, hk'⟩ := Perimeter.mem_layers.mp hk
  have hh : k ≤ n := by omega
  have hp (j : Fin n) : 0 < Perimeter.X z 1 1 j :=
    Perimeter.X_pos hi zero_lt_one (by decide) (by omega) j
  have hm := mass_le (arc i k) hr hp (by rw [arc_card i hh]; exact hu)
  rw [arc_card i hh] at hm
  have hs := OddCase.sin_pi_div_pos (by omega : 2 ≤ n)
  rw [← telescope z i hh]
  refine (norm_sum_le _ _).trans ?_
  simp only [Perimeter.X, Perimeter.angle, Nat.cast_one, mul_one, ← sum_div] at hm
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 2 * sin (π / n))]
  simpa only [displacement, Nat.cast_one] using hm

theorem chord_le (hf : Feasible z) (hi : Function.Injective z)
    (hk : k ∈ Perimeter.layers n)
    (h : 1 ≤ R * sin (Perimeter.angle n k) ∨
      ∃ r : ℝ, 1 < r ∧ Perimeter.V z 1 1 ≤ k * phi r ∧
        sin (π / n) * (k * r) ≤ R * sin (Perimeter.angle n k)) (i : Fin n) :
    ‖ratio z k i‖ ≤ R := by
  have hp := Perimeter.sin_angle_pos (Perimeter.mem_layers.mp hk).1
    (Perimeter.mem_layers.mp hk).2
  rw [norm_ratio z hk, Perimeter.X, mul_one, div_le_iff₀ (by positivity)]
  change ‖displacement z k i‖ ≤ _
  rcases h with h | ⟨r, hr, hu, hv⟩
  · have hd : ‖displacement z k i‖ ≤ 2 := hf _ _
    linarith only [hd, h]
  · linarith only [chord_le_mass hi hk hr hu i, hv]

def layerSine (n k : ℕ) : QI :=
  ((QI.pi.scale ((k : ℚ)/n)).round (10^26)).sin 32

theorem layer_holds (n k : ℕ) :
    (layerSine n k).Holds (sin (Perimeter.angle n k)) := by
  have h := (((QI.holds_pi.scale ((k : ℚ)/n)).round (10^26) (by decide)).sin 32)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div, mul_comm (k : ℝ)] at h
  exact h

def ArcTest (n k : ℕ) (U R r : ℚ) : Prop :=
  1 ≤ ((layerSine n k).scale R).lo ∨
    (1 < r ∧ outside (U / k) r ∧
      ((layerSine n 1).scale (k*r)).hi ≤ ((layerSine n k).scale R).lo)

instance (n k : ℕ) (U R r : ℚ) : Decidable (ArcTest n k U R r) := by
  unfold ArcTest
  infer_instance

theorem ArcTest.bound {U R r : ℚ} (h : ArcTest n k U R r)
    (hf : Feasible z) (hi : Function.Injective z)
    (hk : k ∈ Perimeter.layers n) (hu : Perimeter.V z 1 1 ≤ (U : ℝ)) (i : Fin n) :
    ‖ratio z k i‖ ≤ (R : ℝ) := by
  apply chord_le hf hi hk _ i
  have hs := (layer_holds n k).scale R
  rcases h with h | ⟨hr, ho, hv⟩
  · exact .inl (le_trans (by exact_mod_cast h) hs.1)
  · refine .inr ⟨r, by exact_mod_cast hr, hu.trans ?_, ?_⟩
    · have hp : (0 : ℝ) < k := by exact_mod_cast (Perimeter.mem_layers.mp hk).1
      have hh := (outside_sound ho).2
      rw [Rat.cast_div, Rat.cast_natCast, div_lt_iff₀ hp, mul_comm] at hh
      exact hh.le
    · have hh := ((layer_holds n 1).scale (k*r)).le_of_hi_le_lo hs hv
      rw [Rat.cast_mul, Rat.cast_natCast, Perimeter.angle, Nat.cast_one, mul_one, mul_comm] at hh
      exact hh

namespace At16

def B (k : ℕ) : ℚ := (Order16.bDigit (k-1) : ℚ) / 10^16
def cap (k : ℕ) : ℚ := (Order16.uDigit (k-1) : ℚ) / 10^16
def radius : ℕ → ℚ
  | 1 => 6594298679749677/2^52
  | 2 => 5927615278138334/2^52
  | 3 => 5646886244168605/2^52
  | 4 => 5483751941010111/2^52
  | _ => 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem checked (hl : 1 ≤ k) (hu : k ≤ 7) :
    ArcTest 16 k (829/10000) (cap k) (radius k) := by
  interval_cases k <;> decide +kernel

theorem magnitude {z : Fin 16 → ℂ} (hf : Feasible z) (hi : Function.Injective z)
    (hu : Perimeter.V z 1 1 ≤ 0.0829) (hk : 1 ≤ k) (hk' : k ≤ 8) (i : Fin 16) :
    ‖ratio z k i‖ ≤ (cap k : ℝ) := by
  have hl : k ∈ Perimeter.layers 16 := Perimeter.mem_layers.mpr ⟨hk, hk'⟩
  rcases lt_or_eq_of_le hk' with h | rfl
  · apply (checked hk (by omega)).bound hf hi hl _ i
    norm_num at hu ⊢
    exact hu
  · apply chord_le hf hi hl _ i
    have he : cap 8 = 1 := by decide +kernel
    have ha : Perimeter.angle 16 8 = π/2 := by norm_num [Perimeter.angle]; ring
    left
    rw [ha, sin_pi_div_two, he, Rat.cast_one, mul_one]

end At16
end Erdos1045.GridAngle
