module

public import Diameter.ConvexLowStep
public import Diameter.ConvexLowGuard
public import Diameter.ConvexLowBounds
public import Diameter.ConvexLowTotals

/-!
# From the two short price chains to the missing-contact obstruction

The induction needs no preliminary structural hypothesis about the contacts.
The spectral and scalar checks in each row see the same data as the prices.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

open Perimeter

def Ready (n : ℕ) [NeZero n] (p : ℕ → ℝ) : Prop :=
  ∀ j, j < stages n → ∀ b : Bool, Certificate n (input n j b)
    ((priorD n j : ℝ) / 10000) ((mu n : ℝ) / 100000)
    ((target n j b : ℝ) / 10000) (priorU n j) p (ang n j) b

variable {m j : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {p : ℕ → ℝ}

theorem prior_all (hn : 2*m = 12 ∨ 2*m = 14)
    (hc : Ready (2*m) p) (ho : BoundaryOrder z) (hz : Optimal z) (hg : Word.Gauge z)
    (hμ : (mu (2*m) : ℝ) / 100000 ≤ logRatio z) (hj : j ≤ stages (2*m)) :
    Prior z j := by
  induction j with
  | zero => exact prior_zero hg
  | succ j ih =>
    have ht : j < stages (2*m) := hj
    have h := ih ht.le
    have hb (b : Bool) := (hc j ht b).bound (by omega) ho hz.1 hz.injective hg h.1
      hμ h.2 (h.angles hn ht ho hg hz)
    simp only [Prior, priorD, priorU, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    exact ⟨hb false, fun _ => hb true⟩

theorem final_targets {n : ℕ} (hn : n = 12 ∨ n = 14) :
    priorD n (stages n) ≤ 3000 ∧ priorU n (stages n) ≠ 0 ∧ priorU n (stages n) ≤ 2000 := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem final_bounds (hn : 2*m = 12 ∨ 2*m = 14)
    (hc : Ready (2*m) p) (ho : BoundaryOrder z) (hz : Optimal z) (hg : Word.Gauge z)
    (hμ : (mu (2*m) : ℝ) / 100000 ≤ logRatio z) :
    deficit z ≤ 0.3 ∧ V z 1 1 ≤ 0.2 := by
  obtain ⟨hd, hnz, hu⟩ := final_targets hn
  obtain ⟨h₁,h₂⟩ := prior_all hn hc ho hz hg hμ le_rfl
  have h₃ : (priorD (2*m) (stages (2*m)) : ℝ) ≤ 3000 := by exact_mod_cast hd
  have h₄ : (priorU (2*m) (stages (2*m)) : ℝ) ≤ 2000 := by exact_mod_cast hu
  exact ⟨by linarith only [h₁,h₃], by linarith only [h₂ hnz,h₄]⟩

theorem exclude (hn : 2*m = 12 ∨ 2*m = 14) (hc : Ready (2*m) p)
    (hμ : ∀ z : Fin (2*m) → ℂ, Optimal z → (mu (2*m) : ℝ) / 100000 ≤ logRatio z) :
    Word.NoLong m :=
  noLong (by omega) (by omega) fun z hz ho hg => final_bounds hn hc ho hz hg (hμ z hz)

end Erdos1045.Cone.Low

