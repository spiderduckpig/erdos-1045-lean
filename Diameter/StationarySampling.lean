module

public import Diameter.StationaryGrid
import Diameter.BuildAfterGraphMatrixLower

/-! # Certified sampling of the Jacobian columns from values on an integer grid -/

@[expose] public section

noncomputable section

open Matrix Metric
open Erdos1045.SecantMatrix (allRows allRows_sound sumZ sumZ_eq)

namespace Erdos1045.Stationary.Grid

variable {n : ℕ}

abbrev Input (n : ℕ) := Idx n → ℤ

def S : ℤ := 10^48

def decode (Y : Input n) : State n := fun i => (Y i : ℝ) / 10^48

def step (Y : Input n) (j : Idx n) : Input n :=
  fun i => Y i + if i = j then 10^22 else 0

def stepSize : ℝ := 1/10^26

theorem step_sub (Y : Input n) (j : Idx n) :
    decode (step Y j) - decode Y = Pi.single j stepSize := by
  funext i
  simp only [Pi.sub_apply, decode, step, Int.cast_add, Pi.single_apply, stepSize]
  split_ifs <;> norm_num
  ring

theorem step_norm (Y : Input n) (j : Idx n) :
    ‖decode (step Y j) - decode Y‖ ≤ stepSize := by
  rw [step_sub]
  refine (pi_norm_le_iff_of_nonneg (by norm_num [stepSize])).2 ?_
  intro i
  rw [Pi.single_apply]
  split_ifs <;> norm_num [stepSize]

theorem step_mul (J : Matrix (Idx n) (Idx n) ℝ) (Y : Input n) (i j : Idx n) :
    (J *ᵥ (decode (step Y j) - decode Y)) i = J i j * stepSize := by
  rw [step_sub, mulVec_single]
  simp [mul_comm]

theorem step_estimate (e : Edges n) (w : Fin n → ℂ) {Y : Input n}
    (hn : n ≤ 126) (hs : Separated (decode Y) (21/1000)) (i j : Idx n) :
    |kkt e w (decode (step Y j)) i - kkt e w (decode Y) i -
      jac e w (decode Y) i j * stepSize| ≤ 1100000000 * stepSize * stepSize := by
  have hh : 0 ≤ stepSize := by norm_num [stepSize]
  have hs' : Separated (decode Y) (1/50 + 4 * stepSize) := fun a b h =>
    le_trans (by norm_num [stepSize]) (hs a b h)
  have hstep := step_norm Y j
  have hx : decode (step Y j) ∈ closedBall (decode Y) stepSize := by
    rwa [mem_closedBall, dist_eq_norm]
  have h := (Remainder.kkt e w hn hh hs' _ hx _ (mem_closedBall_self hh)).trans
    (mul_le_mul_of_nonneg_left hstep (by positivity))
  have h' := (norm_le_pi_norm _ i).trans h
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, step_mul] at h'
  exact h'

/-- A sampling oracle needs only a uniform absolute error on its integer outputs. -/
def Accurate (e : Edges n) (w : Fin n → ℂ) (F : Input n → Input n) (Y : Input n) : Prop :=
  ∀ i, |(4 * 10^96 : ℝ) * kkt e w (decode Y) i - (F Y i : ℝ)| ≤ 10^54

def onFin {m : ℕ} (p : Fin m → Bool) : Bool :=
  allRows (fun i => if hi : i < m then p ⟨i,hi⟩ else false) m

theorem onFin_sound {m : ℕ} {p : Fin m → Bool} (h : onFin p = true) (i : Fin m) :
    p i = true := by
  simpa only [dite_eq_left i.isLt, Fin.eta] using allRows_sound h _ i.isLt

def onIdx (p : Idx n → Bool) : Bool :=
  ((onFin fun i => p (.inl (i,false)) && p (.inl (i,true))) &&
   (onFin fun k => p (.inr (.inl k)))) && (onFin fun k => p (.inr (.inr k)))

theorem onIdx_sound {p : Idx n → Bool} (h : onIdx p = true) (i : Idx n) :
    p i = true := by
  simp only [onIdx, Bool.and_eq_true] at h
  rcases i with ⟨i, _ | _⟩ | (k | k)
  · have ht := onFin_sound h.1.1 i
    rw [Bool.and_eq_true] at ht
    exact ht.1
  · have ht := onFin_sound h.1.1 i
    rw [Bool.and_eq_true] at ht
    exact ht.2
  · exact onFin_sound h.1.2 k
  · exact onFin_sound h.2 k

def sumInt {m : ℕ} (f : Fin m → ℤ) : ℤ :=
  sumZ (fun i => if hi : i < m then f ⟨i,hi⟩ else 0) m

theorem sumInt_eq {m : ℕ} (f : Fin m → ℤ) : sumInt f = ∑ i, f i := by
  simp [sumInt, sumZ_eq]

def checkCenter (F : Input n → Input n) (Y : Input n) : Bool :=
  onIdx fun i => decide (|F Y i| ≤ 10^60)

def checkColumn (F : Input n → Input n) (Y : Input n) (b : Table) (j : Idx n) : Bool :=
  onIdx fun i => decide
    (|F (step Y j) i - F Y i - 4 * 10^51 * b (number i) (number j)| ≤ 10^55)

def checkSamples (F : Input n → Input n) (Y : Input n) (b : Table) : Bool :=
  onIdx (checkColumn F Y b)

variable {e : Edges n} {w : Fin n → ℂ} {Y : Input n} {F : Input n → Input n} {b : Table}

theorem center_bound (ha : Accurate e w F Y) (hc : checkCenter F Y = true) :
    ‖kkt e w (decode Y)‖ ≤ 1/10^35 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^35)).2 ?_
  intro i
  have h₁ : |F Y i| ≤ 10^60 := of_decide_eq_true (onIdx_sound hc i)
  have h₂ : |(F Y i : ℝ)| ≤ 10^60 := by exact_mod_cast h₁
  rw [Real.norm_eq_abs]
  obtain ⟨hl,hu⟩ := abs_le.mp (ha i)
  obtain ⟨hl',hu'⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [hl,hl'], by linarith only [hu,hu']⟩

/-- A step of `10⁻²⁶` has small enough analytic truncation error and large enough
separation compared with the integer evaluation error. -/
theorem samples_enclose (hn : n ≤ 126) (hs : Separated (decode Y) (21/1000))
    (ha : Accurate e w F Y) (hd : ∀ j, Accurate e w F (step Y j))
    (hc : checkSamples F Y b = true) : Encloses b (jac e w (decode Y)) := by
  intro i j
  have h₁ : |F (step Y j) i - F Y i - 4 * 10^51 * b (number i) (number j)| ≤ 10^55 :=
    of_decide_eq_true (onIdx_sound (onIdx_sound hc j) i)
  have h₂ : |(F (step Y j) i : ℝ) - (F Y i : ℝ) -
      4 * 10^51 * (b (number i) (number j) : ℝ)| ≤ 10^55 := by exact_mod_cast h₁
  obtain ⟨l₁,u₁⟩ := abs_le.mp h₂
  obtain ⟨l₂,u₂⟩ := abs_le.mp (ha i)
  obtain ⟨l₃,u₃⟩ := abs_le.mp (hd j i)
  obtain ⟨l₄,u₄⟩ := abs_le.mp (step_estimate e w hn hs i j)
  unfold stepSize at l₄ u₄
  exact abs_le.mpr ⟨by linarith only [l₁,u₂,l₃,u₄], by linarith only [u₁,l₂,u₃,l₄]⟩

end Erdos1045.Stationary.Grid
