module

public import Diameter.StationaryCertificate

/-! # Sparse differences for sampling the stationary system -/

@[expose] public section

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {e : Edges n}

abbrev Rows (n : ℕ) := Fin n → List (Fin n)

/-- The short lists must cover every contact incident to their row, with no repeats. -/
def checkRows (e : Edges n) (r : Rows n) : Bool :=
  onFin fun i => decide (r i).Nodup && onFin fun k =>
    decide (i = (e k).1 ∨ i = (e k).2 → k ∈ r i)

variable {r : Rows n}

theorem contact_sum (hr : checkRows e r = true) (i : Fin n) (Y : Input n) (b : Bool) :
    sumInt (fun k => contactPart Y e i k b) = ((r i).map fun k => contactPart Y e i k b).sum := by
  have hi := onFin_sound hr i
  rw [Bool.and_eq_true] at hi
  have hn : (r i).Nodup := of_decide_eq_true hi.1
  rw [sumInt_eq, ← List.sum_toFinset _ hn]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro k _ hk
  have himp : i = (e k).1 ∨ i = (e k).2 → k ∈ r i :=
    of_decide_eq_true (onFin_sound hi.2 k)
  have h₀ : i ≠ (e k).1 := fun h => hk (List.mem_toFinset.mpr (himp (.inl h)))
  have h₁ : i ≠ (e k).2 := fun h => hk (List.mem_toFinset.mpr (himp (.inr h)))
  simp [contactPart, h₀, h₁]

def logChange (Y : Input n) (j : Idx n) (i : Fin n) (b : Bool) : ℤ :=
  match j with
  | .inl (k,_) =>
    if k = i then sumInt (fun t => logPart (step Y j) i t b - logPart Y i t b)
    else logPart (step Y j) i k b - logPart Y i k b
  | .inr _ => 0

theorem logChange_eq (Y : Input n) (j : Idx n) (i : Fin n) (b : Bool) :
    logChange Y j i b = sumInt (fun t => logPart (step Y j) i t b) -
      sumInt (fun t => logPart Y i t b) := by
  rw [sumInt_eq, sumInt_eq, ← Finset.sum_sub_distrib]
  rcases j with ⟨k,c⟩ | k
  · by_cases h : k = i
    · simp only [logChange, h, ite_true, sumInt_eq]
    rw [Finset.sum_eq_single k]
    · simp only [logChange, h, ite_false]
    · intro t _ ht
      simp [logPart, denom, diff, Z, step, Ne.symm h, ht]
    · simp
  · simp [logChange, logPart, denom, diff, Z, step]

def contactChange (e : Edges n) (r : Rows n) (Y : Input n) (j : Idx n) (i : Fin n)
    (b : Bool) : ℤ :=
  ((r i).map fun k => contactPart (step Y j) e i k b - contactPart Y e i k b).sum

theorem contactChange_eq (hr : checkRows e r = true) (Y : Input n) (j : Idx n)
    (i : Fin n) (b : Bool) :
    contactChange e r Y j i b = sumInt (fun k => contactPart (step Y j) e i k b) -
      sumInt (fun k => contactPart Y e i k b) := by
  have hi := onFin_sound hr i
  rw [Bool.and_eq_true] at hi
  have hn : (r i).Nodup := of_decide_eq_true hi.1
  rw [contact_sum hr, contact_sum hr, contactChange, ← List.sum_toFinset _ hn,
    ← List.sum_toFinset _ hn, ← List.sum_toFinset _ hn, Finset.sum_sub_distrib]

def gaugeChange (W : Directions n) (j : Idx n) (i : Fin n) (b : Bool) : ℤ :=
  match j with
  | .inr (.inr k) => 10^22 * integerFrame W k i b
  | _ => 0

theorem gaugeChange_eq (Y : Input n) (W : Directions n) (j : Idx n)
    (i : Fin n) (b : Bool) :
    gaugeChange W j i b = sumInt (fun k => G (step Y j) k * integerFrame W k i b) -
      sumInt (fun k => G Y k * integerFrame W k i b) := by
  rw [sumInt_eq, sumInt_eq, ← Finset.sum_sub_distrib]
  rcases j with j | (j | j)
  · simp [gaugeChange, G, step]
  · simp [gaugeChange, G, step]
  · rw [Finset.sum_eq_single j]
    · simp [gaugeChange, G, step, add_mul]
    · intro k _ h
      simp [G, step, h]
    · simp

def evalChange (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n) (j : Idx n) :
    Input n
  | .inl (i,b) => 4 * S * logChange Y j i b - 2 * contactChange e r Y j i b -
      4 * gaugeChange W j i b
  | .inr k => eval e W (step Y j) (.inr k) - eval e W Y (.inr k)

theorem evalChange_eq (hr : checkRows e r = true) (Y : Input n) (W : Directions n)
    (j i : Idx n) :
    evalChange e r W Y j i = eval e W (step Y j) i - eval e W Y i := by
  rcases i with ⟨i,b⟩ | k
  · rw [evalChange, logChange_eq, contactChange_eq hr, gaugeChange_eq Y,
      eval, eval, vertex, vertex]
    ring
  · rfl

def quick (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n) (b : Table) : Bool :=
  onIdx fun j => onIdx fun i =>
    decide (|evalChange e r W Y j i - 4 * 10^51 * b (number i) (number j)| ≤ 10^55)

theorem checkSamples_of_quick {W : Directions n} {Y : Input n} {b : Table}
    (hr : checkRows e r = true) (h : quick e r W Y b = true) :
    checkSamples (eval e W) Y b = true := by
  simp only [quick, evalChange_eq hr] at h
  exact h

end Erdos1045.Stationary.Grid
