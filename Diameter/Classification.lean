module

public import Diameter.Unified
public import Diameter.BaseSmall
public import Diameter.FourUnique
public import Diameter.PruneSixGeometry

/-!
# The maximizing shape at every order

At even orders at least six, a diameter matching partitions the vertices into
opposite pairs. The three leaves determine all distances once the boundary
labels are fixed. For arbitrary orders we describe the entire set of
maximizers by translations, direct rotations and changes of labels.
-/

@[expose] public section

namespace Erdos1045

open Word

theorem normalized_even {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∃! z : Fin (2 * m) → ℂ, Description z := by
  rcases eq_or_lt_of_le hm with rfl | h
  · exact Small.SixEquality.unique_description
  · exact Word.unique_ge8 h

theorem even_orbit {n : ℕ} (hn : 6 ≤ n) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z, d, _⟩ := normalized_even (by omega : 3 ≤ m)
  exact ⟨z, d.fullOrbit (by omega)⟩

theorem even_words {m : ℕ} [NeZero m] (hm : 3 ≤ m) (s : Fin (2 * m) → Bool) :
    Balanced s ↔ ∃! x, Optimal x ∧ Realization s x := by
  obtain ⟨_, d, _⟩ := normalized_even hm
  exact d.balanced_iff hm

theorem even_distances {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {x y : Fin (2 * m) → ℂ} (hx : Optimal x) (ho : BoundaryOrder x)
    (hy : Optimal y) (hp : BoundaryOrder y) :
    leaves x = leaves y ↔ SameDistances x y := by
  obtain ⟨_, d, _⟩ := normalized_even hm
  exact d.leaves_iff_distances hm hx ho hy hp

theorem even_leaf_positions {n : ℕ} {x : Fin n → ℂ} (hn : 6 ≤ n) (he : Even n)
    (hx : Optimal x) (ho : BoundaryOrder x) :
    ∃ t : Fin n, ∀ i : Fin n, (∃! j, ‖x (i + t) - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = (n + 1) / 3 ∨ i.val = (2 * n + 1) / 3 := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨_, d, _⟩ := normalized_even (by omega : 3 ≤ m)
  obtain ⟨t, ht⟩ := (d.selects (by omega)).spaced (by omega) (d.noLong (by omega)) ho hx
  refine ⟨t, fun i => ?_⟩
  rw [← mem_leaves, ht]
  unfold width
  omega

theorem even_symmetries {n : ℕ} {x : Fin n → ℂ} (hn : 6 ≤ n) (he : Even n)
    (hx : Optimal x) :
    Nat.card {p : Equiv.Perm (Fin n) // SameDistances x (x ∘ p)} =
      if 6 ∣ n then 6 else 2 := by
  obtain ⟨_, h⟩ := even_orbit hn he
  exact h.symmetries hx

private theorem first_orders {n : ℕ} (hn : n ≤ 2) {x z : Fin n → ℂ}
    (hx : Optimal x) (hz : Optimal z) :
    ∃ (a u : ℂ), ‖u‖ = 1 ∧ ∀ i, x i = a + u * z i := by
  interval_cases n
  · exact ⟨0, 1, norm_one, fun i => Fin.elim0 i⟩
  · refine ⟨x 0 - z 0, 1, norm_one, fun i => ?_⟩
    rw [Subsingleton.elim i 0, one_mul, sub_add_cancel]
  · have hh : ∀ w : Fin 2 → ℂ, Optimal w → ‖w 1 - w 0‖ = 2 :=
      fun _ h => (optimal_iff_of_le_three (by decide)).mp h 1 0 (by decide)
    let u := (x 1 - x 0) / (z 1 - z 0)
    have h0 : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (by decide))
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, hh x hx, hh z hz]
      norm_num
    refine ⟨x 0 - u * z 0, u, hu, fun i => ?_⟩
    fin_cases i
    · exact (sub_add_cancel _ _).symm
    · have h : u * (z 1 - z 0) = x 1 - x 0 := div_mul_cancel₀ _ h0
      rw [mul_sub] at h
      change x 1 = x 0 - u * z 0 + u * z 1
      linear_combination -h

/-- There is exactly one maximizing shape at every order. No reflection is
needed in the orbit description. -/
theorem all_orders (n : ℕ) :
    ∃ z : Fin n → ℂ, Optimal z ∧ M n = Δ z ∧
      ∀ x : Fin n → ℂ, Optimal x ↔ ∃ (e : Equiv.Perm (Fin n)) (a u : ℂ),
        ‖u‖ = 1 ∧ ∀ i, x (e i) = a + u * z i := by
  by_cases h : n ≤ 2
  · obtain ⟨z, hz⟩ := exists_optimal n
    refine ⟨z, hz, hz.2.symm, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · exact ⟨Equiv.refl _, first_orders h hx hz⟩
    · rintro ⟨e, a, u, hu, hd⟩
      have he : Word.Motion z (x ∘ e) := ⟨a, u, hu, .inl hd⟩
      have hw := he.sameDistances.optimal hz
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using hw.comp_perm e.symm
  rcases Nat.even_or_odd n with he | ho
  · by_cases h6 : 6 ≤ n
    · obtain ⟨z, hz⟩ := even_orbit h6 he
      exact ⟨z, hz.optimal, hz.value, hz.direct⟩
    · obtain ⟨m, hm⟩ := he
      have h4 : n = 4 := by omega
      rw [h4]
      exact ⟨Small.four, optimal_four, optimal_four.2.symm, optimal_four_direct_iff⟩
  · exact unique_shape (.inr ⟨by omega, ho⟩)

/-- Any two maximizers differ by a permutation and an orientation-preserving
Euclidean motion. -/
theorem optimal_congruent {n : ℕ} {x y : Fin n → ℂ} (hx : Optimal x) (hy : Optimal y) :
    ∃ (e : Equiv.Perm (Fin n)) (a u : ℂ), ‖u‖ = 1 ∧
      ∀ i, x (e i) = a + u * y i := by
  obtain ⟨z, _, _, hz⟩ := all_orders n
  obtain ⟨p, a, u, hu, hp⟩ := (hz x).mp hx
  obtain ⟨q, b, v, hv, hq⟩ := (hz y).mp hy
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  refine ⟨q.symm.trans p, a - (u / v) * b, u / v, by rw [norm_div, hu, hv, div_one], ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := q.surjective i
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, hp, hq, mul_add, ← mul_assoc,
    div_mul_cancel₀ _ hv0]
  ring

end Erdos1045
