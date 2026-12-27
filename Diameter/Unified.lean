module

public import Diameter.WordLowRoots
public import Diameter.SecantComplete
public import Diameter.WordLowGeometry
public import Diameter.SmallFull8
public import Diameter.SmallFull10
public import Diameter.OddSolution
public import Diameter.FrozenValue
public import Diameter.SmallSix
public import Diameter.SmallFour

/-!
# The normalized maximizer and its contact graph from order eight
-/

@[expose] public section

namespace Erdos1045.Word

theorem unique_ge8 {m : ℕ} [NeZero m] (hm : 4 ≤ m) :
    ∃! z : Fin (2 * m) → ℂ, Description z := by
  rcases (show m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | hl
  · exact description_eight.unique_description (by decide)
  · exact description_ten.unique_description (by decide)
  · exact (roots16_32.assemble Secant.Replay.classified_finite).normalized12 hl

theorem orbit_ge8 {n : ℕ} (hn : 8 ≤ n) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z, d, _⟩ := unique_ge8 (by omega : 4 ≤ m)
  exact ⟨z, d.fullOrbit (by omega)⟩

theorem balanced_iff_ge8 {m : ℕ} [NeZero m] (hm : 4 ≤ m) (s : Fin (2 * m) → Bool) :
    Balanced s ↔ ∃! x, Optimal x ∧ Realization s x := by
  obtain ⟨_, d, _⟩ := unique_ge8 hm
  exact d.balanced_iff (by omega)

theorem leaves_iff_ge8 {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    {x y : Fin (2 * m) → ℂ} (hx : Optimal x) (ho : BoundaryOrder x)
    (hy : Optimal y) (hp : BoundaryOrder y) :
    leaves x = leaves y ↔ SameDistances x y := by
  obtain ⟨_, d, _⟩ := unique_ge8 hm
  exact d.leaves_iff_distances (by omega) hx ho hy hp

theorem spaced_ge8 {n : ℕ} {x : Fin n → ℂ} (hn : 8 ≤ n) (he : Even n)
    (hx : Optimal x) (ho : BoundaryOrder x) :
    ∃ t : Fin n, ∀ i : Fin n, (∃! j, ‖x (i + t) - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = (n + 1) / 3 ∨ i.val = (2 * n + 1) / 3 := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨_, d, _⟩ := unique_ge8 (by omega : 4 ≤ m)
  obtain ⟨t, ht⟩ := (d.selects (by omega)).spaced (by omega) (d.noLong (by omega)) ho hx
  refine ⟨t, fun i => ?_⟩
  rw [← mem_leaves, ht]
  unfold width
  omega

end Erdos1045.Word

namespace Erdos1045

/-- Every odd order from three and every even order from eight has one
maximizing shape up to translation, rotation and relabeling. -/
theorem unique_shape {n : ℕ} (hn : 7 ≤ n ∨ 3 ≤ n ∧ Odd n) :
    ∃ z : Fin n → ℂ, Optimal z ∧ M n = Δ z ∧
      ∀ x : Fin n → ℂ, Optimal x ↔ ∃ (e : Equiv.Perm (Fin n)) (a u : ℂ),
        ‖u‖ = 1 ∧ ∀ i, x (e i) = a + u * z i := by
  rcases Nat.even_or_odd n with he | ho
  · have h8 : 8 ≤ n := by
      obtain ⟨m,hm⟩ := he
      rcases hn with hn | ⟨_, k, hk⟩ <;> omega
    obtain ⟨z,hz⟩ := Word.orbit_ge8 h8 he
    exact ⟨z,hz.optimal,hz.value,hz.direct⟩
  · have h3 : 3 ≤ n := by omega
    have hz := oddRegular_optimal h3 ho
    refine ⟨oddRegular n, hz, hz.2.symm, fun x => ?_⟩
    rw [optimal_iff_oddRegular h3 ho]
    constructor
    · rintro ⟨u, v, σ, hu, r⟩
      refine ⟨σ.symm, v, u, hu, ?_⟩
      intro i
      simpa only [Equiv.apply_symm_apply, add_comm] using (r (σ.symm i))
    · rintro ⟨e, a, u, hu, r⟩
      refine ⟨u, a, e.symm, hu, ?_⟩
      intro i
      simpa only [Equiv.apply_symm_apply, add_comm] using (r (e.symm i))

/-- The even classification, including the stationary boxes and the logarithmic
value intervals at orders 16 through 126. -/
theorem even_classification : Word.EvenClassification :=
  Word.roots16_32.assemble Secant.Replay.classified_finite

/-- The even values are determined by isolated stationary roots at intermediate
orders and by a unique solution in the angle chart at every larger order. -/
theorem even_value_system {m : ℕ} [NeZero m] (hm : 8 ≤ m) :
    (m ≤ 63 → ∃ c : Stationary.Grid.Input (2*m), (∃! y, Word.AtCenter m c y) ∧
      ∀ y, Word.AtCenter m c y → Word.Description (m := m) (Stationary.points y) ∧
        M (2*m) = ∏ i, ∏ j ∈ Finset.Iio i,
          ‖Stationary.points y i - Stationary.points y j‖ ^ 2) ∧
    (64 ≤ m → (∃! p : Frozen.Parameters m, Frozen.equations m p) ∧
      M (2*m) = Frozen.chartValue m) := by
  refine ⟨even_classification.isolated m hm, fun h => ?_⟩
  exact ⟨Frozen.unique_root (by omega), Frozen.value_large (by omega)⟩

end Erdos1045
