module

public import Diameter.WordRegion
public import Diameter.ConeDualVerified
public import Diameter.IntervalPlainBounds
import Diameter.BuildAfterProjectionPSDEntries

/-!
# Induction over the finite chord-layer certificates

Each stage gives two independent estimates from the same previous
bounds. At the initial stage the angle and entropy restrictions are
absent. The final stage is converted to the exact secant table values.
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

open Perimeter

variable {n m j : ℕ} [NeZero n] [NeZero m] {z : Fin n → ℂ}

theorem angle_zero (n k : ℕ) : angle n 0 k = 0 := by
  simp [angle, SmallCaps.b]

omit [NeZero n] in
theorem trial_bound (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hz : Optimal z) :
    (mu0 n : ℝ) / 1000000 ≤ logRatio z := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm := mu_lt he hl hu
  rw [Real.log_div (M_pos n).ne' (pow_pos hn n).ne'] at hm
  rw [logRatio, hz.2]
  exact hm.le

/-- Numerical dual checks at both targets of every existing stage. -/
def Ready (n : ℕ) [NeZero n] (B C₁ C₂ : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ j, j < stages n → ∀ b : Bool,
    Dual.Verified n (input n j b) ((prev n j false : ℝ) / 10000)
      ((mu0 n : ℝ) / 1000000) B C₁ C₂ ((target n j b : ℝ) / 10000)
      (prev n j true) p (angle n j) b

/-- Angle bounds are needed only from the second stage onward. -/
def Angles (z : Fin n → ℂ) : Prop :=
  ∀ j, j < stages n → 0 < j →
    deficit z ≤ (SmallCaps.D n (j - 1) : ℝ) / 10000 →
    V z 1 1 ≤ (SmallCaps.U n (j - 1) : ℝ) / 10000 →
    ∀ k ∈ layers n, 0 < SmallCaps.b n j k → ∀ i,
      |(ratio z k i).arg| ≤ (SmallCaps.b n j k : ℝ) / 100

/-- The information available at the start of stage j. -/
def Prior (z : Fin n → ℂ) (j : ℕ) : Prop :=
  deficit z ≤ (prev n j false : ℝ) / 10000 ∧
    (prev n j true ≠ 0 → V z 1 1 ≤ (prev n j true : ℝ) / 10000)

theorem prior_zero (hg : Word.Gauge z) : Prior z 0 := by
  rw [Prior, prev_zero, prev_zero]
  simp only [Bool.false_eq_true, ite_false, ite_true, ne_eq, not_true_eq_false,
    false_implies, and_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [deficit_eq]
  have h := mul_nonneg (Nat.cast_nonneg n) hg.2.2.le
  linarith only [h]

theorem Prior.angles (h : Prior z j) (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hj : j < stages n) (ha : Angles z) :
    ∀ k ∈ layers n, 0 < angle n j k → ∀ i,
      |(ratio z k i).arg| ≤ (angle n j k : ℝ) / 100 := by
  by_cases h₀ : j = 0
  · subst j
    simp [angle_zero]
  obtain ⟨hd, hV⟩ := h
  have hU := hV (prev_pos he hl hu hj (Nat.pos_of_ne_zero h₀)).ne'
  simp only [prev, h₀, ite_false, target, Bool.false_eq_true, ite_true] at hd hU
  exact ha j hj (Nat.pos_of_ne_zero h₀) hd hU

variable {x : Fin (2 * m) → ℂ} {B C₁ C₂ : ℝ} {p : ℕ → ℝ}

theorem output (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126) (ho : BoundaryOrder x)
    (hz : Optimal x) (hg : Word.Gauge x) (ha : Angles x)
    (hs : Dual.Step m x) (hc : Ready (2 * m) B C₁ C₂ p)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ B)
    (hj : j < stages (2 * m)) (h : Prior x j) (b : Bool) :
    (if b then V x 1 1 else deficit x) ≤ (target (2 * m) j b : ℝ) / 10000 :=
  hs hl ho hz hg h.1 h.2 (trial_bound (even_two_mul m) hl hu hz)
    (h.angles (even_two_mul m) hl hu hj ha) (hc j hj b) hb

theorem prior_all (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126) (ho : BoundaryOrder x)
    (hz : Optimal x) (hg : Word.Gauge x) (ha : Angles x)
    (hs : Dual.Step m x) (hc : Ready (2 * m) B C₁ C₂ p)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ B)
    (hj : j ≤ stages (2 * m)) : Prior x j := by
  induction j with
  | zero => exact prior_zero hg
  | succ j ih =>
    have h := output hl hu ho hz hg ha hs hc hb (show j < stages (2 * m) from hj)
      (ih (by omega))
    rw [Prior, prev_succ, prev_succ]
    exact ⟨h false, fun _ => h true⟩

theorem layer_bounds (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126) (ho : BoundaryOrder x)
    (hz : Optimal x) (hg : Word.Gauge x) (ha : Angles x)
    (hs : Dual.Step m x) (hc : Ready (2 * m) B C₁ C₂ p)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ B) :
    Word.LayerBounds x := by
  have he := even_two_mul m
  have hp := stages_pos he hl hu
  let j := stages (2 * m) - 1
  have hj : j < stages (2 * m) := by unfold j; omega
  have hu' := output hl hu ho hz hg ha hs hc hb hj
    (prior_all hl hu ho hz hg ha hs hc hb hj.le)
  obtain ⟨hd, hv⟩ := final_eq he hl hu
  have hsucc : stages (2 * m) = j + 1 := by unfold j; omega
  rw [hsucc, prev_succ] at hd hv
  rw [Word.LayerBounds, ← hd, ← hv]
  exact ⟨hu' false, hu' true⟩

theorem localizes (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126)
    (ha : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Word.Gauge x → Angles x)
    (hs : ∀ x : Fin (2 * m) → ℂ, Dual.Step m x) (hc : Ready (2 * m) B C₁ C₂ p)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ B) :
    Word.Localizes m :=
  fun x hz ho hg => layer_bounds hl hu ho hz hg (ha x hz ho hg) (hs x) hc hb

end Erdos1045.Cone.Plain
