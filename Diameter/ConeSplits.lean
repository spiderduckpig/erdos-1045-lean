module

public import Diameter.ConeShort

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

def roughWeight (k : ℕ) : ℝ :=
  if k = 1 then 1 else
  if k = 2 then 1.455 else
  if k = 3 then 0.47 else
  if k = 4 then 0.24 else
  if k = 5 then 0.16 else
  if k = 6 then 0.1 else
  if k = 7 then 0.08 else
  if k = 8 then 0.05 else
  if k = 9 then 0.03 else
  if k = 10 then 0.03 else
  if k = 11 then 0.03 else
  if k = 12 then 0.03 else 0

def fineWeight (k : ℕ) : ℝ :=
  if k = 1 then 1 else
  if k = 2 then 0.21 else
  if k = 3 then 0.07 else
  if k = 4 then 0.03 else 0

def cutWeight (k : ℕ) : ℝ :=
  if k ≤ 12 then 1 / (k : ℝ) ^ 2 else 0

private theorem sum_step (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 (n+1), f i = (∑ i ∈ Icc 1 n, f i) + f (n+1) :=
  sum_Icc_succ_top (by omega) _

theorem sum_twelve (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 12, f k =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  rw [sum_step f 11,
    sum_step f 10,
    sum_step f 9,
    sum_step f 8,
    sum_step f 7,
    sum_step f 6,
    sum_step f 5,
    sum_step f 4,
    sum_step f 3,
    sum_step f 2,
    sum_step f 1]
  simp

theorem sum_six (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [sum_step f 5, sum_step f 4, sum_step f 3, sum_step f 2, sum_step f 1]
  simp

/-- Eleven two-child inequalities and six entropy charges suffice to
test a transfer supported on the first twelve offsets. -/
structure Twelve (e v : ℕ → ℝ) : Prop where
  first : e 1 = 0
  entropy : ∀ k ∈ Icc 1 6, 0 ≤ v k
  split : ∀ j l : ℕ, 0 < j → j ≤ 6 → 0 < l → l ≤ 6 →
    ((j+l : ℕ) : ℝ) * e (j+l) ≤
      1.02 * ((j : ℝ) * (e j + 0.0175 * l * v j) + (l : ℝ) * (e l + 0.0175 * j * v l))

theorem twelve_of_polygon {n : ℕ} [NeZero n] {z : Fin n → ℂ}
    (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z) :
    Twelve (excess z) (V z 1) := by
  refine ⟨excess_one _, fun k hk => ?_, fun _ _ hj hj' hl hl' => excess_split hn ho hi hj hj' hl hl'⟩
  have := mem_Icc.mp hk
  exact V_nonneg hi one_pos (by omega) (by omega)

variable {e v : ℕ → ℝ}

theorem Twelve.costs (g : Twelve e v) :
    (∑ k ∈ Icc 1 12, roughWeight k * e k) ≤
        0.06 * v 1 + 0.12 * ((∑ k ∈ Icc 1 6, v k) - v 1) ∧
    (∑ k ∈ Icc 1 12, fineWeight k * e k) ≤
        0.01 * v 1 + 0.005 * ((∑ k ∈ Icc 1 6, v k) - v 1) ∧
    (∑ k ∈ Icc 1 12, cutWeight k * e k) ≤
        0.012 * v 1 + 0.012 * ((∑ k ∈ Icc 1 6, v k) - v 1) := by
  have h₁ := g.first
  have v1 := g.entropy 1 (by decide)
  have v2 := g.entropy 2 (by decide)
  have v3 := g.entropy 3 (by decide)
  have v4 := g.entropy 4 (by decide)
  have v5 := g.entropy 5 (by decide)
  have v6 := g.entropy 6 (by decide)
  have h2 := g.split 1 1 (by decide) (by decide) (by decide) (by decide)
  have h3 := g.split 1 2 (by decide) (by decide) (by decide) (by decide)
  have h4 := g.split 2 2 (by decide) (by decide) (by decide) (by decide)
  have h5 := g.split 2 3 (by decide) (by decide) (by decide) (by decide)
  have h6 := g.split 3 3 (by decide) (by decide) (by decide) (by decide)
  have h7 := g.split 3 4 (by decide) (by decide) (by decide) (by decide)
  have h8 := g.split 4 4 (by decide) (by decide) (by decide) (by decide)
  have h9 := g.split 4 5 (by decide) (by decide) (by decide) (by decide)
  have h10 := g.split 5 5 (by decide) (by decide) (by decide) (by decide)
  have h11 := g.split 5 6 (by decide) (by decide) (by decide) (by decide)
  have h12 := g.split 6 6 (by decide) (by decide) (by decide) (by decide)
  norm_num [sum_twelve, sum_six, roughWeight, fineWeight, cutWeight] at *
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos1045.Cone
