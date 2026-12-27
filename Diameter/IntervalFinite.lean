module

public import Diameter.Defs
public import Diameter.Interval
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Erdos1045.QI

/-- A finite sum over the initial segment with explicit successor reduction. -/
def sumN (f : ℕ → QI) : ℕ → QI
  | 0 => point 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : ℕ → QI) (n : ℕ) :
    sumN f n = sum (Finset.range n) f := by
  induction n with
  | zero => simp [sumN, point, sum]
  | succ n ih =>
    rw [sumN, ih]
    simp only [sum, Finset.sum_range_succ]
    rfl

theorem holds_sumN {n : ℕ} {f : ℕ → QI} {g : Fin n → ℝ}
    (h : ∀ i, (f i.val).Holds (g i)) : (sumN f n).Holds (∑ i, g i) := by
  have hs := holds_sum (s := Finset.univ) (f := fun i : Fin n => f i.val) (g := g)
    (fun i _ => h i)
  rw [sumN_eq]
  unfold sum
  rw [← Fin.sum_univ_eq_sum_range (fun i => (f i).lo) n,
    ← Fin.sum_univ_eq_sum_range (fun i => (f i).hi) n]
  exact hs

/-- The analogous product permits signed factors. -/
def prodN (f : ℕ → QI) : ℕ → QI
  | 0 => point 1
  | n+1 => prodN f n * f n

theorem holds_prodN {n : ℕ} {f : ℕ → QI} {g : ℕ → ℝ}
    (h : ∀ i < n, (f i).Holds (g i)) : (prodN f n).Holds (∏ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa only [prodN, Finset.range_zero, Finset.prod_empty, Rat.cast_one] using holds_point 1
  | succ n ih =>
    rw [prodN, Finset.prod_range_succ]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).mul (h n (Nat.lt_succ_self _))

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n

theorem allN_iff {f : ℕ → Bool} {n : ℕ} :
    allN f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    rw [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact h i hlt
      · exact hn
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self _)⟩

end Erdos1045.QI
