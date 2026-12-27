module

public import Diameter.GraphPrefix
public import Diameter.SaturationSineArc

/-!
# Endpoint bounds for the smooth chord comparison

Clip every block to [i,j]. The angular increments inside and outside the
clipped interval telescope separately. Each contributing block costs at
most π/3.
-/

@[expose] public section

namespace Erdos1045.Sine

open Finset Real

namespace Smooth

def tally (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally p k + if p k then 1 else 0

def touches (c : List ℕ) (i j k : ℕ) : Bool :=
  decide ((c.take k).sum < j ∧ i < (c.take (k+1)).sum)

def outside (c : List ℕ) (i j k : ℕ) : Bool :=
  decide ((c.take k).sum < i ∨ j < (c.take (k+1)).sum)

def hi (c : List ℕ) (i j : ℕ) : ℕ := min 3 (tally (touches c i j) c.length)
def lo (c : List ℕ) (i j : ℕ) : ℕ := 3 - tally (outside c i j) c.length

theorem tally_eq (p : ℕ → Bool) (m : ℕ) (r : ℝ) :
    (tally p m : ℝ) * r = ∑ k ∈ range m, if p k then r else 0 := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [tally,Nat.cast_add,add_mul,ih,sum_range_succ]
    split <;> simp

theorem third_mem {a : ℕ} (ha : a ≤ 3) : (a : ℝ)*π/3 ∈ Set.Icc 0 π := by
  have hh : (a : ℝ) ≤ 3 := by exact_mod_cast ha
  exact ⟨by positivity,by nlinarith [Real.pi_pos]⟩

theorem hi_mem (c : List ℕ) (i j : ℕ) : (hi c i j : ℝ)*π/3 ∈ Set.Icc 0 π :=
  third_mem (min_le_left _ _)

theorem lo_mem (c : List ℕ) (i j : ℕ) : (lo c i j : ℝ)*π/3 ∈ Set.Icc 0 π :=
  third_mem (Nat.sub_le _ _)

def clip (i j k : ℕ) := min j (max i k)

end Smooth

noncomputable section

namespace Chart

open Smooth

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z) {c : List ℕ} {i j : ℕ}

def cutAngle (i j k : ℕ) := d.t (clip i j (d.J k))

theorem cut_step {a b : ℕ} (hab : a ≤ b) :
    0 ≤ d.t (clip i j b) - d.t (clip i j a) ∧
      d.t (clip i j b) - d.t (clip i j a) ≤ d.t b - d.t a := by
  have hm := d.strict_t.monotone
  refine ⟨sub_nonneg.mpr (hm (by unfold clip; omega)),?_⟩
  by_cases h : clip i j b = clip i j a
  · rw [h,sub_self]
    exact sub_nonneg.mpr (hm hab)
  unfold clip at h
  apply sub_le_sub <;> apply hm <;> unfold clip <;> omega

theorem cut_total (hij : i ≤ j) (hj : j ≤ n) :
    ∑ k ∈ range d.h, (d.cutAngle i j (k+1) - d.cutAngle i j k) = d.t j - d.t i := by
  rw [sum_range_sub,cutAngle,cutAngle,d.J_zero,d.J_end]
  rw [show clip i j n = j by unfold clip; omega,show clip i j 0 = i by unfold clip; omega]

theorem span_mem (hij : i ≤ j) (hj : j ≤ n) :
    d.t j - d.t i ∈ Set.Icc 0 π := by
  exact ⟨sub_nonneg.mpr (d.t_mono hij hj),
    sub_le_self _ (d.t_bounds (hij.trans hj)).1 |>.trans (d.t_bounds hj).2⟩

theorem span_hi (hc : List.ofFn d.c = c) (hij : i ≤ j) (hj : j ≤ n) :
    d.t j - d.t i ≤ (hi c i j : ℝ)*π/3 := by
  unfold hi
  rcases le_total 3 (tally (touches c i j) c.length) with h | h
  · rw [min_eq_left h]
    push_cast
    linarith [(d.span_mem hij hj).2]
  rw [min_eq_right h,mul_div_assoc,tally_eq,d.word_length hc,← d.cut_total hij hj]
  refine sum_le_sum fun k hk => ?_
  have h := mem_range.mp hk
  have hb := d.cut_step (i := i) (j := j) (d.J_step _ h).le
  simp only [touches,decide_eq_true_eq,← d.J_eq_take_of_word hc k h.le,
    ← d.J_eq_take_of_word hc (k+1) h]
  split
  · exact hb.2.trans (d.block_angle_le _ h)
  next he =>
    have heq : clip i j (d.J (k+1)) = clip i j (d.J k) := by
      have := d.J_step k h
      unfold clip
      omega
    simp only [cutAngle,heq,sub_self,le_refl]

theorem span_lo (hc : List.ofFn d.c = c) (hij : i ≤ j) (hj : j ≤ n) :
    (lo c i j : ℝ)*π/3 ≤ d.t j - d.t i := by
  unfold lo
  by_cases h : tally (outside c i j) c.length ≤ 3
  · have hh : π - (d.t j - d.t i) ≤ (tally (outside c i j) c.length : ℝ) * (π/3) := by
      have htot : ∑ k ∈ range d.h, (d.t (d.J (k+1)) - d.t (d.J k)) = π := by
        rw [sum_range_sub (fun k => d.t (d.J k)),d.J_zero,d.J_end,d.t_zero,d.t_end,sub_zero]
      rw [tally_eq,d.word_length hc]
      nth_rw 1 [← htot]
      rw [← d.cut_total hij hj,← sum_sub_distrib]
      refine sum_le_sum fun k hk => ?_
      have h := mem_range.mp hk
      have hb := d.cut_step (i := i) (j := j) (d.J_step _ h).le
      simp only [outside,decide_eq_true_eq,← d.J_eq_take_of_word hc k h.le,
        ← d.J_eq_take_of_word hc (k+1) h]
      split
      · exact (sub_le_self _ hb.1).trans (d.block_angle_le _ h)
      next he =>
        have heq : clip i j (d.J k) = d.J k := by
          have := d.J_step k h
          unfold clip
          omega
        have heq' : clip i j (d.J (k+1)) = d.J (k+1) := by
          have := d.J_step k h
          unfold clip
          omega
        simp only [cutAngle,heq,heq',sub_self,le_refl]
    rw [Nat.cast_sub h,Nat.cast_ofNat]
    linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_mul,zero_div]
  exact (d.span_mem hij hj).1

end Chart

end

end Erdos1045.Sine
