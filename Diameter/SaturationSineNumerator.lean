module

public import Diameter.SaturationSineLegal

@[expose] public section

namespace Erdos1045.Sine

open Finset Real

abbrev AngleTerms := List (List ℕ × ℕ)

def coefficient (L : AngleTerms) (k : ℕ) : ℕ :=
  (L.map fun t => if k ∈ t.1 then t.2 else 0).sum

def keysBelow (n : ℕ) (L : AngleTerms) : Bool :=
  L.all fun t => t.1.all fun i => decide (i < n)

def peak (c : List ℕ) (L : AngleTerms) (j : ℕ) : ℕ :=
  (wordBlock c j).sup (coefficient L)

/-- At threshold t, the baseline has cost 3t. Above the baseline each
block pays only its own excess, since a block has span at most π/3. -/
def charge (c : List ℕ) (L : AngleTerms) (t : ℕ) : ℕ :=
  3*t + ∑ j ∈ range c.length, (peak c L j - t)

def complementOk (n : ℕ) (L back : AngleTerms) : Bool :=
  keysBelow n back &&
    (List.range n).all (fun k => decide (coefficient L k + coefficient back k = 2))

/-- For coefficients in {0,1,2} the thresholds 0 and 1 cover every
strict improvement on the trivial six-unit bound. -/
def capOk (c : List ℕ) (L : AngleTerms) (m : ℕ) (back : AngleTerms) : Bool :=
  keysBelow c.sum L &&
  (List.range c.sum).all (fun i => decide (coefficient L i ≤ 2)) &&
  (List.range c.sum).any (fun i => decide (0 < coefficient L i)) &&
  (List.range c.sum).any (fun i => decide (coefficient L i < 2)) &&
  (if m < 6 then decide (charge c L 0 ≤ m ∨ charge c L 1 ≤ m) else complementOk c.sum L back)

noncomputable section

def keyAt (q : ℕ → ℝ) (K : List ℕ) : ℝ := (∑ k ∈ K.toFinset, q k) / 2

variable {n : ℕ} {c : List ℕ} {L back : AngleTerms} {m : ℕ}

theorem keyAt_eq (q : ℕ → ℝ) {K : List ℕ} (hk : ∀ k ∈ K, k < n) :
    2 * keyAt q K = ∑ i ∈ range n, if i ∈ K then q i else 0 := by
  have he : ((range n).filter (fun i => i ∈ K)) = K.toFinset := by
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset]
    exact and_iff_right_of_imp (hk i)
  rw [keyAt,← sum_filter,he]
  ring

theorem coefficient_sum (q : ℕ → ℝ) (h : keysBelow n L = true) :
    2 * (L.map fun t => (t.2 : ℝ) * keyAt q t.1).sum =
      ∑ i ∈ range n, (coefficient L i : ℝ) * q i := by
  induction L with
  | nil => simp [coefficient]
  | cons t L ih =>
    simp only [keysBelow,List.all_cons,Bool.and_eq_true] at h
    have ht : ∀ i ∈ t.1, i < n := by simpa using h.1
    have he (i : ℕ) : (coefficient (t::L) i : ℝ) =
        (if i ∈ t.1 then (t.2 : ℝ) else 0) + (coefficient L i : ℝ) := by
      by_cases hi : i ∈ t.1 <;> simp [coefficient,hi]
    rw [List.map_cons,List.sum_cons,mul_add,ih h.2,
      mul_left_comm (2:ℝ) (t.2:ℝ),keyAt_eq q ht,mul_sum]
    simp only [he,add_mul,sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul]

theorem cap_data (h : capOk c L m back = true) :
    keysBelow c.sum L = true ∧ (∀ i, i < c.sum → coefficient L i ≤ 2) ∧
    (∃ i, i < c.sum ∧ 0 < coefficient L i) ∧ (∃ i, i < c.sum ∧ coefficient L i < 2) ∧
    (if m < 6 then charge c L 0 ≤ m ∨ charge c L 1 ≤ m else complementOk c.sum L back = true) := by
  unfold capOk at h
  split_ifs at h ⊢ <;>
    simpa only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq,
      and_assoc] using h

/-- Complement identity for any reference gaps of total angle π. -/
theorem cap_complement (h : capOk c L m back = true) (hm : 6 ≤ m)
    (q : ℕ → ℝ) (hq : ∑ k ∈ range c.sum, q k = π) :
    (back.map fun t => (t.2 : ℝ) * keyAt q t.1).sum =
      π - (L.map fun t => (t.2 : ℝ) * keyAt q t.1).sum := by
  obtain ⟨hf,_,_,_,hb⟩ := cap_data h
  rw [ite_eq_right (not_lt.mpr hm)] at hb
  simp only [complementOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hb
  have he : (∑ k ∈ range c.sum, (coefficient L k : ℝ) * q k) +
      (∑ k ∈ range c.sum, (coefficient back k : ℝ) * q k) = 2 * π := by
    rw [← sum_add_distrib,← hq,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← add_mul,← Nat.cast_add,hb.2 k (mem_range.mp hk)]
    norm_num
  linarith only [he,coefficient_sum q hf,coefficient_sum q hb.1]

theorem cap_reference (h : capOk c L m back = true) (hm : 6 ≤ m)
    (t : ℕ → ℝ) (h₀ : t 0 = 0) (hn : t c.sum = π) :
    (back.map fun u => (u.2 : ℝ) * keyAt (fun i => t (i+1) - t i) u.1).sum =
      π - (L.map fun u => (u.2 : ℝ) * keyAt (fun i => t (i+1) - t i) u.1).sum := by
  exact cap_complement h hm _ (by rw [sum_range_sub t,hn,h₀,sub_zero])

end

end Erdos1045.Sine
