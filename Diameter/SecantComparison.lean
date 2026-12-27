module

public import Diameter.Defs
public import Diameter.Base
public import Diameter.SecantLocalization
public import Diameter.SecantMatrixLink
public import Diameter.StationaryLinear

/-!
# Comparison in the localized region

The two tests below use the concrete sector matrices. The exclusion
reference need not be feasible. In the winning case the contact and first
variation identities follow from the stationary system itself.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real SecantMatrix
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

abbrev PairArray (n : ℕ) := Fin n → Fin n → ℝ

def losingMatrix (s : Fin (2 * m) → Bool) (z₀ : Fin (2 * m) → ℂ)
    (L K : PairArray (2 * m)) (lam : Fin (2 * m) → ℝ) (t τ δ : ℝ) :=
  exclusionMatrix z₀ L K (Word.endpoints s) lam t
    (data s τ δ 0 (epsilon m) (cosine m) 0) (rows grid mid (epsilon m))
    (transverse mid (epsilon m) z₀)

def winningMatrix (s : Fin (2 * m) → Bool) (y : Stationary.State (2 * m))
    (L K : PairArray (2 * m)) (τ δ a₀ v : ℝ) :=
  stationaryMatrix (Stationary.points y) L K (Word.endpoints s) (Stationary.weights y)
    (data s τ δ a₀ (epsilon m) (cosine m) v) (rows grid mid (epsilon m))

/-- Finite checks for an arbitrary word, with `t` an absolute log target. -/
structure Exclusion (s : Fin (2 * m) → Bool) (z₀ : Fin (2 * m) → ℂ)
    (L K B U : PairArray (2 * m)) (lam : Fin (2 * m) → ℝ) (t τ δ : ℝ) : Prop where
  inj : Function.Injective z₀
  gauges : Gauges grid z₀
  matching : ∀ i, matched grid z₀ i = 1
  centers : ∀ i, sign s i * epsilon m * normal mid (epsilon m) z₀ i = 2 * (1 - cosine m)
  pairs : PairTests grid z₀ B U L K
  negative : NegDef (losingMatrix s z₀ L K lam t τ δ)

/-- Checks at the distinguished stationary root. -/
structure Winner (s : Fin (2 * m) → Bool) (y : Stationary.State (2 * m))
    (L K B U : PairArray (2 * m)) (τ δ a₀ v : ℝ) : Prop where
  root : Stationary.kkt (Word.endpoints s) grid y = 0
  inj : Function.Injective (Stationary.points y)
  feasible : Feasible (Stationary.points y)
  pairs : PairTests grid (Stationary.points y) B U L K
  rotations : Rotations s grid mid (Stationary.points y) a₀ a₀
  reference : a₀ ≤ τ
  cap : τ + δ + 2 * a₀ < π
  size : 0 ≤ v
  energy_le : energy gridWeight (tangent grid (Stationary.points y)) ≤ 2 * v ^ 2
  negative : NegDef (winningMatrix s y L K τ δ a₀ v)

variable {s : Fin (2 * m) → Bool} {z₀ z zt : Fin (2 * m) → ℂ}
  {y : Stationary.State (2 * m)} {lam : Fin (2 * m) → ℝ}
  {L K B U : PairArray (2 * m)} {t τ δ a₀ v : ℝ}

/-- The nonstationary test excludes an entire region at once. -/
theorem Exclusion.log_lt (E : Exclusion s z₀ L K B U lam t τ δ)
    (H : Localized s grid mid z τ δ B U) (hz : Function.Injective z) :
    log (Δ z) < t := by
  have F := grid_frame m
  have D := F.directions H.contacts
  have D₀ := F.auxiliary E.matching E.centers
  have G := H.gauges.sub E.gauges
  have A := H.rotations.angles_zero F H.contacts H.tau
  exact exclusion_lt E.inj hz (E.pairs.bounds grid_injective H.caps) H.contacts
    (D.slack_nonneg D₀ F G A Reference.zero) (G.matrix_penalty_zero F) E.negative

theorem Exclusion.lt (E : Exclusion s z₀ L K B U lam t τ δ)
    (H : Localized s grid mid z τ δ B U) :
    Δ z < Real.exp t := by
  by_cases hz : Function.Injective z
  · exact (Real.log_lt_iff_lt_exp (Δ_pos_iff.mpr hz)).mp (E.log_lt H hz)
  · exact (le_of_not_gt (mt Δ_pos_iff.mp hz)).trans_lt (Real.exp_pos t)

/-- A feasible trial at the target suffices to rule out global optimality. -/
theorem Exclusion.not_optimal (E : Exclusion s z₀ L K B U lam t τ δ)
    (H : Localized s grid mid z τ δ B U) (hf : Feasible zt) (ht : Real.exp t ≤ Δ zt) :
    ¬ Optimal z :=
  fun hz ↦ (E.lt H).not_ge (ht.trans (hz.maximal hf))

theorem Winner.contacts (W : Winner s y L K B U τ δ a₀ v) :
    Contacts (Stationary.points y) (Word.endpoints s) :=
  fun i ↦ Stationary.contact_eq_two W.root i

theorem Winner.gauges (W : Winner s y L K B U τ δ a₀ v) :
    Gauges grid (Stationary.points y) :=
  ⟨Stationary.sum_points_eq_zero W.root, Stationary.rotation_eq_zero W.root⟩

/-- A competing point at least as good as the stationary point is identical
to it, in the fixed ordering and gauges. -/
theorem Winner.eq_of_ge (W : Winner s y L K B U τ δ a₀ v)
    (H : Localized s grid mid z τ δ B U) (hge : Δ (Stationary.points y) ≤ Δ z) :
    z = Stationary.points y := by
  have hp := Δ_pos_iff.mpr W.inj
  have hz := Δ_pos_iff.mp (hp.trans_le hge)
  have F := grid_frame m
  have D := F.directions H.contacts
  have D₀ := F.directions W.contacts
  have G := H.gauges.sub W.gauges
  have A := H.rotations.angles W.rotations F H.contacts W.contacts H.tau W.reference W.cap
  have V := reference_of_tangent F W.contacts W.size W.energy_le
  exact stationary_eq W.inj hz (W.pairs.bounds grid_injective H.caps) W.contacts H.contacts
    (Stationary.stationary_linear_of_gauges W.root _ G.translation G.rotation)
    (D.slack_nonneg D₀ F G A V) (G.matrix_penalty_zero F) W.negative (Real.log_le_log hp hge)

theorem Winner.strict (W : Winner s y L K B U τ δ a₀ v)
    (H : Localized s grid mid z τ δ B U) (h : z ≠ Stationary.points y) :
    Δ z < Δ (Stationary.points y) :=
  lt_of_not_ge (fun hge ↦ h (W.eq_of_ge H hge))

theorem Winner.bound (W : Winner s y L K B U τ δ a₀ v)
    (H : Localized s grid mid z τ δ B U) :
    Δ z ≤ Δ (Stationary.points y) := by
  by_cases hz : z = Stationary.points y
  · exact (congrArg Δ hz).le
  exact (W.strict H hz).le

theorem Winner.eq_of_optimal (W : Winner s y L K B U τ δ a₀ v)
    (H : Localized s grid mid z τ δ B U) (hz : Optimal z) :
    z = Stationary.points y :=
  W.eq_of_ge H (hz.maximal W.feasible)

/-- An optimizer in this word identifies the stationary value exactly. -/
theorem Winner.value (W : Winner s y L K B U τ δ a₀ v)
    (H : Localized s grid mid z τ δ B U) (hz : Optimal z) :
    M (2 * m) =
      ∏ i, ∏ j ∈ Finset.Iio i, ‖Stationary.points y i - Stationary.points y j‖ ^ 2 := by
  rw [← Δ_eq_prod, ← W.eq_of_optimal H hz, hz.2]

end Erdos1045.Secant
