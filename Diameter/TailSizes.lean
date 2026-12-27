module

public import Diameter.Defs
public import Diameter.TailParity

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

open Frozen (sizeSq)

variable {n m : ℕ} [NeZero n] {q θ : Fin n → ℝ} {v : ZMod n → ℂ} {A B : Pair n → ℂ}
  {a b : ℝ}

theorem size_expand (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : sizeSq A ≤ a ^ 2) (hB : sizeSq B ≤ b ^ 2) :
    sizeSq (A + B) ≤ sizeSq A + 2 * a * b + sizeSq B := by
  have ht := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i) (B i)) 2
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at ht
  have hc := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖A i‖) (fun i => ‖B i‖)
  have h := hc.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha, hA⟩)
    (Real.sqrt_le_iff.mpr ⟨hb, hB⟩) (Real.sqrt_nonneg _) ha)
  unfold sizeSq
  simp only [Pi.add_apply]
  linarith only [ht, h]

theorem size_triangle (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : sizeSq A ≤ a ^ 2) (hB : sizeSq B ≤ b ^ 2) :
    sizeSq (A+B) ≤ (a+b)^2 := by
  linarith only [size_expand ha hb hA hB, hA, hB]

theorem delta_peak (hm : n = 2*m) (hn : 128 ≤ n) (hv : Free v m)
    (hw : √(V (edgeReal v)) ≤ 5 / n) (ha : AntiField q m) (hq : ∀ i, |q i| ≤ 1.8)
    (hθ : ∀ i, ‖angular θ i‖ ≤ 0.0422) (i : Pair n) : ‖delta θ q v i‖ ≤ 0.104 := by
  have hw' : √(V (edgeReal v)) ≤ 5 / 128 :=
    hw.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn))
  have hu := hv.peak hm hn (Real.sqrt_nonneg _) (Real.sq_sqrt (V_nonneg _)).ge i
  have hx := complete_peak hm (by omega) ha (by norm_num) hq i
  have hx' := hx.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num : (0 : ℝ) < 128) (by exact_mod_cast hn))
  rw [delta, Pi.add_apply, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add (hθ i) (norm_add_le _ _)).trans ?_)
  linarith only [hu, hw', hx']

theorem delta_size (hm : n = 2*m) (hn : 128 ≤ n) (hv : Free v m)
    (hw : √(V (edgeReal v)) ≤ 5 / n) (ha : AntiField q m) (hq : ∀ i, |q i| ≤ 1.8)
    (hθ : sizeSq (angular θ) ≤ 0.063 ^ 2) : sizeSq (delta θ q v) ≤ 1.4 ^ 2 := by
  have hw' : √(V (edgeReal v)) ≤ 5 / 128 :=
    hw.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn))
  have hu : sizeSq (ratios v) ≤ 0.049 ^ 2 := by
    rw [sizeSq_ratios]
    linarith only [hv.mass hm hn, (Real.sqrt_le_iff.mp hw').2]
  have hx : sizeSq (ratios (complete n q)) ≤ 1.274 ^ 2 := by
    rw [sizeSq_ratios]
    linarith only [complete_mass hm hn ha (rms_of_sup (by norm_num) hq)]
  have h := size_triangle (by norm_num) (by norm_num) hθ
    (size_triangle (by norm_num) (by norm_num) hx hu)
  exact h.trans (by norm_num)

theorem delta_speed (hm : n = 2*m) (hn : 128 ≤ n) (hv : Free v m)
    (hw : V (edgeReal v) = b ^ 2) (hunit : a^2 + b^2 = 1)
    (ha : AntiField q m) (hq : Frozen.RMS q 0.35)
    (hI : Invariant A m) (hA : sizeSq A ≤ 1.52 * a^2) :
    sizeSq (A + (ratios (complete n q) + ratios v)) ≤
      1.52 + 2 * 1.234 * 0.708 * 0.35 + 0.35 ^ 2 / 2 := by
  have hu : sizeSq (A + ratios v) ≤ 1.52 := by
    rw [size_even_odd hI hm hv.1]
    linarith only [hv.mass hm hn, hw, hA, hunit]
  have hx : sizeSq (ratios (complete n q)) ≤ 0.35 ^ 2 / 2 := by
    rw [sizeSq_ratios]
    exact complete_mass hm hn ha hq
  have he := size_expand (by norm_num : (0 : ℝ) ≤ 1.234)
    (by norm_num : (0 : ℝ) ≤ 0.708 * 0.35) (hu.trans (by norm_num)) (hx.trans (by norm_num))
  rw [add_comm (ratios (complete n q)), ← add_assoc]
  linarith only [he, hu, hx]

theorem delta_accel (hm : n = 2*m) (hn : 128 ≤ n) (ha : AntiField q m)
    (hq : Frozen.RMS q 1.10) (hA : sizeSq A ≤ 0.1 ^ 2) :
    sizeSq (A + ratios (complete n q)) ≤ (0.1 + 0.708 * 1.10) ^ 2 := by
  refine size_triangle (by norm_num) (by norm_num) hA ?_
  rw [sizeSq_ratios]
  exact (complete_mass hm hn ha hq).trans (by norm_num)

end Erdos1045.Tail
