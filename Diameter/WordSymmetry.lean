module

public import Diameter.WordCycle
public import Diameter.WordRigid
public import Diameter.Base
public import Mathlib.Tactic.LinearCombination

/-!
# Symmetries of the canonical optimizer

A uniqueness statement for the labeled distance matrix realizes
reversal of the labels by reflection in the first diameter. When all
run lengths agree, a shift by a third is an actual third-turn rotation.
-/

@[expose] public section

namespace Erdos1045.Word

open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

/-- In coordinates sending sites zero and `m` to zero and one,
reversing the labels is complex conjugation. -/
def Reflection (z : Fin (2 * m) → ℂ) : Prop :=
  z (half m) ≠ z 0 ∧
  ∀ i, (z (-i) - z 0) / (z (half m) - z 0) =
    conj ((z i - z 0) / (z (half m) - z 0))

/-- The index increment for a third of the list. -/
def third (m : ℕ) [NeZero m] : Fin (2 * m) :=
  ⟨2 * m / 3, by have := NeZero.ne m; omega⟩

/-- The label shift is realized by a nonidentity rotation of order three. -/
def ThirdTurn (z : Fin (2 * m) → ℂ) : Prop :=
  ∃ c u : ℂ, ‖u‖ = 1 ∧ u ≠ 1 ∧ u ^ 3 = 1 ∧
    ∀ i, z (i + third m) = c + u * (z i - c)

@[simp] theorem val_third (m : ℕ) [NeZero m] : (third m).val = 2 * m / 3 := rfl

theorem third_ne_zero (hm : 3 ∣ m) : third m ≠ 0 := by
  obtain ⟨k, hk⟩ := hm
  have := NeZero.ne m
  intro h
  have hval := congrArg Fin.val h
  rw [val_third, Fin.val_zero] at hval
  omega

theorem third_triple (hm : 3 ∣ m) : third m + third m + third m = 0 := by
  obtain ⟨k, hk⟩ := hm
  apply Fin.ext
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite, val_third, Fin.val_zero]
  split_ifs <;> omega

theorem half_ne_zero (m : ℕ) [NeZero m] : half m ≠ 0 := by
  intro h
  exact NeZero.ne m (congrArg Fin.val h)

theorem reflection_of_distances (hm : 2 ≤ m) (hinj : Function.Injective z)
    (h : SameDistances z (fun i => z (-i))) : Reflection z := by
  have hne : z (half m) ≠ z 0 := hinj.ne (half_ne_zero m)
  refine ⟨hne, ?_⟩
  rcases h.normalize hne with he | he
  · have h₁ := he 1
    simp only [neg_zero, neg_half] at h₁
    have hi : -(1 : Fin (2 * m)) = 1 :=
      hinj (sub_left_inj.mp ((div_left_inj' (sub_ne_zero.mpr hne)).mp h₁))
    have heq := congrArg Fin.val (neg_eq_iff_add_eq_zero.mp hi)
    have hone : (1 : Fin (2 * m)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add_eq_of_add_lt (by omega), Fin.val_zero] at heq
    omega
  · simpa only [neg_zero, neg_half] using he

private theorem direct_third {t : Fin (2 * m)} {p u : ℂ}
    (ht : t + t + t = 0) (hne : z t ≠ z 0) (hd : ∀ i, z (i + t) = p + u * z i) :
    u ≠ 1 ∧ u ^ 3 = 1 ∧ ∃ c : ℂ, ∀ i, z (i + t) = c + u * (z i - c) := by
  have hdiff (i j : Fin (2 * m)) : z (i + t) - z (j + t) = u * (z i - z j) := by
    rw [hd, hd, add_sub_add_left_eq_sub, mul_sub]
  have h₁ := hdiff t 0
  rw [zero_add] at h₁
  have h₂ := hdiff (t + t) t
  rw [ht] at h₂
  have hpoly : u ^ 2 + u + 1 = 0 := by
    apply (mul_eq_zero.mp (show (u ^ 2 + u + 1) * (z t - z 0) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr hne)
    calc
      _ = u * (u * (z t - z 0)) + u * (z t - z 0) + (z t - z 0) := by ring
      _ = 0 := by rw [← h₁, ← h₂]; ring
  have hnu : u ≠ 1 := by
    intro h
    rw [h] at hpoly
    norm_num at hpoly
  refine ⟨hnu, by linear_combination (u - 1) * hpoly, p / (1 - u), fun i => ?_⟩
  have hcenter : (1 - u) * (p / (1 - u)) = p :=
    mul_div_cancel₀ p (sub_ne_zero.mpr (Ne.symm hnu))
  rw [hd]
  linear_combination -hcenter

private theorem reverse_third_impossible {t : Fin (2 * m)} {p u : ℂ}
    (ht : t + t + t = 0) (hne : z t ≠ z 0) (hu : ‖u‖ = 1)
    (hd : ∀ i, z (i + t) = p + u * conj (z i)) : False := by
  have hdiff (i j : Fin (2 * m)) :
      z (i + t) - z (j + t) = u * conj (z i - z j) := by
    rw [hd, hd, add_sub_add_left_eq_sub, map_sub, mul_sub]
  have hsq (i j : Fin (2 * m)) : z (i + t + t) - z (j + t + t) = z i - z j := by
    rw [hdiff, hdiff, map_mul, ← mul_assoc, Complex.mul_conj', hu]
    simp
  have h₁ := hsq t 0
  rw [ht, zero_add] at h₁
  have h₂ := hsq (t + t) t
  rw [ht, zero_add] at h₂
  have hzero : (3 : ℂ) * (z t - z 0) = 0 := by linear_combination h₂ - h₁
  exact (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) (sub_ne_zero.mpr hne)) hzero

theorem thirdTurn_of_distances (hm : 3 ∣ m) (hinj : Function.Injective z)
    (h : SameDistances z (fun i => z (i + third m))) : ThirdTurn z := by
  have hne : z (third m) ≠ z 0 := hinj.ne (third_ne_zero hm)
  obtain ⟨p, u, hu, hd | hd⟩ := h.motion hne
  · obtain ⟨hnu, hcube, c, hc⟩ := direct_third (third_triple hm) hne hd
    exact ⟨c, u, hu, hnu, hcube, hc⟩
  · exact (reverse_third_impossible (third_triple hm) hne hu hd).elim

/-- Labeled rigidity suffices for the two geometric symmetries. -/
theorem Canonical.symmetries (hz : Canonical z) (hm : 3 ≤ m) (ho : Optimal z)
    (hu : ∀ w, Optimal w → Canonical w → SameDistances z w) :
    Reflection z ∧ (3 ∣ m → ThirdTurn z) := by
  constructor
  · apply reflection_of_distances (by omega) hz.2.1
    exact hu _ (ho.comp_perm (Equiv.neg _)) hz.mirror
  · intro hdiv
    apply thirdTurn_of_distances hdiv hz.2.1
    exact hu _ (ho.comp_perm (Equiv.addRight (Word.third m))) (hz.third hdiv _ rfl)

end Erdos1045.Word
