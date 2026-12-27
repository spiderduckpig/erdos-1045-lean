module

public import Diameter.ProjectionMass

/-!
# Uniform bounds on the high-frequency tail

We isolate the value of the Dirichlet kernel at the cutoff and pay for
the variation of the multiplier exactly once. At an even frequency the
cutoff lies within a single grid step of a zero of its numerator.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

/-- Summation by parts with a monotone weight between zero and one. -/
theorem tail_abel {r m : ℕ} (hr : r ≤ m) {d f : ℕ → ℝ} {U : ℝ}
    (hu : 0 ≤ U) (hd : d r = 0) (hm : d m ≤ 1)
    (hmono : ∀ k, r ≤ k → k < m → d k ≤ d (k+1))
    (ht : ∀ k, r ≤ k → k ≤ m → ∑ j ∈ Ioc k m, f j ≤ U) :
    ∑ j ∈ Ioc r m, d j * f j ≤ U := by
  have aux (k : ℕ) (hrk : r ≤ k) (hkm : k ≤ m) :
      ∑ j ∈ Ioc r k, d j * f j ≤ d k * (U - ∑ j ∈ Ioc k m, f j) := by
    induction k, hrk using Nat.le_induction with
    | base => simp [hd]
    | succ k hk ih =>
      have h₁ := (ih (by omega)).trans
        (mul_le_mul_of_nonneg_right (hmono k hk hkm) (sub_nonneg.mpr (ht k hk (by omega))))
      have h₂ := sum_Ioc_consecutive f (Nat.le_succ k) hkm
      rw [Nat.Ioc_succ_singleton, sum_singleton] at h₂
      rw [sum_Ioc_succ_top hk]
      rw [← h₂] at h₁
      linarith only [h₁]
  have h := aux m hr le_rfl
  simpa using h.trans (by simpa using mul_le_of_le_one_left hu hm : _ ≤ U)

variable {n l : ℕ} [NeZero n]

theorem coeff_tail (hn : 4 ≤ n) (hl : 0 < l) (hl' : l ≤ n/2) :
    2 * coeff n 1.5 l = -0.75*n +
      (∑ j ∈ Ioc (n/4) (n/2), weight n j * mult n j) -
      ∑ j ∈ Ioc (n/4) (n/2), mult n j * (weight n j * cs n l j) := by
  have h₁ := full_ss hl hl'
  rw [decompose _ (cutoff_lt hn)] at h₁
  have h₂ : 2 * tailQ n l + 3 * (∑ j ∈ Ioc (n/4) (n/2), weight n j * ss n l j) =
      (∑ j ∈ Ioc (n/4) (n/2), weight n j * mult n j) -
        ∑ j ∈ Ioc (n/4) (n/2), mult n j * (weight n j * cs n l j) := by
    unfold tailQ
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hi'⟩ := mem_Ioc.mp hi
    have hs := (sin_angle_pos (n := n) (by omega : 0 < i) hi').ne'
    rw [cs_ss, mult, invsq, ss, Q]
    field_simp
    ring
  rw [coeff_eq hn]
  linarith only [h₁,h₂]

theorem weighted_cs {U L : ℝ} (hn : 4 ≤ n) (hl : 0 < l) (hl' : l ≤ n/2)
    (hU : 0 ≤ U) (h₀ : 1/sin (angle n l) ≤ 2*U)
    (hcut : dir n (n/4) l ≤ 2*L) :
    -3.5 * L - U ≤ ∑ j ∈ Ioc (n/4) (n/2), mult n j * (weight n j * cs n l j) := by
  let d (j : ℕ) := if n/4 < j then 3.5 - mult n j else 0
  let f (j : ℕ) := weight n j * cs n l j
  have h₁ : ∀ k, n/4 ≤ k → k < n/2 → d k ≤ d (k+1) := by
    intro k hk hk'
    have hkm : k+1 ∈ Ioc (n/4) (n/2) := mem_Ioc.mpr ⟨by omega, by omega⟩
    unfold d
    rw [ite_eq_left (mem_Ioc.mp hkm).1]
    split
    · rename_i h
      exact sub_le_sub_left (mult_anti (mem_Ioc.mpr ⟨h,hk'.le⟩) hkm (by omega)) _
    · exact sub_nonneg.mpr (mult_bounds hkm).2
  have h₂ : ∀ k, n/4 ≤ k → k ≤ n/2 → ∑ j ∈ Ioc k (n/2), f j ≤ U := by
    intro k _ hk'
    rcases hk'.eq_or_lt with he | he
    · simpa [he] using hU
    unfold f
    rw [tail_cs hl hl' (by omega)]
    linarith only [h₀,(abs_le.mp (dir_abs hl hl' k)).1]
  have hd : d (n/2) ≤ 1 := by
    rw [show d (n/2) = 3.5 - mult n (n/2) by unfold d; rw [ite_eq_left (by omega)]]
    have hlast : n/2 ∈ Ioc (n/4) (n/2) := mem_Ioc.mpr ⟨by omega,le_rfl⟩
    linarith only [(mult_bounds hlast).1]
  have he := tail_abel (by omega : n/4 ≤ n/2) (d := d) (f := f) hU (by simp [d]) hd h₁ h₂
  have h₃ : ∑ j ∈ Ioc (n/4) (n/2), d j * f j =
      3.5 * (∑ j ∈ Ioc (n/4) (n/2), f j) -
        ∑ j ∈ Ioc (n/4) (n/2), mult n j * (weight n j * cs n l j) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold d f
    rw [ite_eq_left (mem_Ioc.mp hi).1, sub_mul]
  rw [h₃] at he
  unfold f at he
  rw [tail_cs hl hl' (cutoff_lt hn)] at he
  linarith only [he,hcut]

theorem high_even (hn : 1024 ≤ n) (hl : 4 ≤ l) (hl' : l ≤ n/2) (he : Even l) :
    coeff n 1.5 l < 0 := by
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := sin_angle_pos (n := n) (by omega : 0 < l) hl'
  have hm := (small_sine hn (by decide : 0 < 4) (by decide)).trans
    (mul_le_mul_of_nonneg_left (grid_mono (by decide : 0 < 4) hl' hl) (Nat.cast_nonneg _))
  push_cast at hm
  have h₀ : 1/sin (angle n l) ≤ 2*((n:ℝ)/24) := by
    rw [div_le_iff₀ hs]
    linarith only [hm]
  have hcut := (abs_le.mp (dir_even (by omega : 0 < l) hl' he)).2
  have hu := weighted_cs (L := 1/2) (by omega) (by omega) hl' (by positivity) h₀
    (by linarith only [hcut])
  linarith only [hn', tail_mass hn, hu, coeff_tail (by omega : 4 ≤ n) (by omega) hl']

theorem high (hn : 1024 ≤ n) (hl : 6 ≤ l) (hl' : l ≤ n/2) :
    coeff n 1.5 l < 0.04*n := by
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := sin_angle_pos (n := n) (by omega : 0 < l) hl'
  have hm := (small_sine hn (by decide : 0 < 6) (by decide)).trans
    (mul_le_mul_of_nonneg_left (grid_mono (by decide : 0 < 6) hl' hl) (Nat.cast_nonneg _))
  push_cast at hm
  have h₀ : 1/sin (angle n l) ≤ 2*((n:ℝ)/36) := by
    rw [div_le_iff₀ hs]
    linarith only [hm]
  have hcut := (abs_le.mp (dir_abs (by omega : 0 < l) hl' (n/4))).2.trans h₀
  have hu := weighted_cs (by omega) (by omega) hl' (by positivity) h₀ hcut
  linarith only [hn', tail_mass hn, hu, coeff_tail (by omega : 4 ≤ n) (by omega) hl']

end Erdos1045.Projection.Bridge
