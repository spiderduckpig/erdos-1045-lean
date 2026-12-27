module

public import Diameter.SmallSixTriangle
public import Diameter.OddVariation
public import Mathlib.Tactic.GCongr
import Diameter.BuildGroup0215

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- Length after dividing the diameter by two. -/
def len (a b : ℂ) : ℝ := ‖a - b‖ / 2

theorem len_nonneg (a b : ℂ) : 0 ≤ len a b := by unfold len; positivity

theorem len_le {n : ℕ} {z : Fin n → ℂ} (hf : Feasible z) (i j : Fin n) :
    len (z i) (z j) ≤ 1 := by unfold len; linarith [hf i j]

theorem len_comm (a b : ℂ) : len a b = len b a := by unfold len; rw [norm_sub_rev]

theorem len_sq (a b : ℂ) : len a b ^ 2 = d a b := by unfold len d; ring

theorem len_triangle (a b c : ℂ) : len a c ≤ len a b + len b c := by
  unfold len
  have h := dist_triangle a b c
  simp only [dist_eq_norm] at h
  linarith

theorem t_range : 2679/10000 < t ∧ t < (1553/3000)^2 := by
  constructor <;> unfold t <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem sin_twelfth_sq : Real.sin (Real.pi / 12)^2 = t/4 := by
  rw [Real.sin_sq_eq_half_sub, show 2*(Real.pi/12) = Real.pi/6 by ring,
    Real.cos_pi_div_six, t]
  ring

theorem perimeter_six {z : Fin 6 → ℂ} (ho : BoundaryOrder z) (hf : Feasible z) :
    (∑ i, len (z i) (z (i+1))) ≤ 6 * Real.sqrt t := by
  have h := OddCase.perimeter_le ho hf
  norm_num at h
  have hsin : Real.sin (Real.pi/12) ≤ Real.sqrt t / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sin_twelfth_sq, div_pow, Real.sq_sqrt t_pos.le]
    norm_num
  unfold len
  rw [← Finset.sum_div]
  simp_rw [norm_sub_rev (z _) (z (_+1))]
  linarith

/-- Nine nonnegative factors, grouped in threes. -/
theorem amgm9 {a b c e f g h i j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    a*b*c*(e*f*g)*(h*i*j) ≤ ((a+b+c+e+f+g+h+i+j)/9)^9 := by
  have h1 := amgm3 ha hb hc
  have h2 := amgm3 he hf hg
  have h3 := amgm3 hh hi hj
  have h4 := amgm3 (a := (a+b+c)/3) (b := (e+f+g)/3) (c := (h+i+j)/3)
    (by positivity) (by positivity) (by positivity)
  calc
    _ ≤ ((a+b+c)/3)^3 * ((e+f+g)/3)^3 * ((h+i+j)/3)^3 := by gcongr
    _ = ((a+b+c)/3 * ((e+f+g)/3) * ((h+i+j)/3))^3 := by rw [mul_pow, mul_pow]
    _ ≤ _ := by
      refine (pow_le_pow_left₀ (by positivity) h4 3).trans_eq ?_
      rw [← pow_mul, show ((a+b+c)/3 + (e+f+g)/3 + (h+i+j)/3)/3 =
        (a+b+c+e+f+g+h+i+j)/9 by ring]

/-- With one side a diameter, the other five sides and the four diagonals
that they control have a strictly suboptimal product. -/
theorem five_sides {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hs : a+b+c+e+f ≤ 1053/500) :
    a*b*c*e*f*(a+b)*(b+c)*(c+e)*(e+f) ≤ 3/400 := by
  have h := amgm9 (a := 72*a) (b := 47*b) (c := 50*c) (e := 47*e) (f := 72*f)
    (g := 28*(a+b)) (h := 25*(b+c)) (i := 25*(c+e)) (j := 28*(e+f))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
  have hsum : (72*a+47*b+50*c+47*e+72*f+28*(a+b)+25*(b+c)+25*(c+e)+28*(e+f))/9
      ≤ 117/5 := by linarith only [hs]
  have h' := h.trans (pow_le_pow_left₀ (by positivity) hsum 9)
  linarith only [h']

theorem side_product {z : Fin 6 → ℂ} (hf : Feasible z)
    (hs : len (z 0) (z 1) + len (z 1) (z 2) + len (z 2) (z 3) +
      len (z 3) (z 4) + len (z 4) (z 5) ≤ 1053/500) :
    Δ z < 2^33 * t^9 := by
  let p := len (z 0) (z 1) * len (z 1) (z 2) * len (z 2) (z 3) *
    len (z 3) (z 4) * len (z 4) (z 5) * len (z 0) (z 2) * len (z 1) (z 3) *
    len (z 2) (z 4) * len (z 3) (z 5)
  have hp : 0 ≤ p := by unfold p len; positivity
  have hb : p ≤ 3/400 := by
    refine le_trans ?_ (five_sides (len_nonneg _ _) (len_nonneg _ _) (len_nonneg _ _)
      (len_nonneg _ _) (len_nonneg _ _) hs)
    unfold p len
    gcongr <;> exact len_triangle _ _ _
  have hd : Δ z = 2^30 * p^2 * d (z 0) (z 3) * d (z 0) (z 4) * d (z 0) (z 5) *
      d (z 1) (z 4) * d (z 1) (z 5) * d (z 2) (z 5) := by
    simp only [delta_six, p, mul_pow, len_sq]
    ring
  rw [hd]
  have hdrop : ∀ {x : ℝ} (i j : Fin 6), 0 ≤ x → x * d (z i) (z j) ≤ x :=
    fun i j hx => mul_le_of_le_one_right hx (d_le hf i j)
  have hb' := pow_le_pow_left₀ hp hb 2
  have ht := pow_le_pow_left₀ (by norm_num) t_range.1.le 9
  iterate 6
    refine lt_of_le_of_lt (hdrop _ _ (by first | (unfold d; positivity) | positivity)) ?_
  linarith only [hb',ht]

/-- An optimal hexagon cannot have a diameter on its boundary. -/
theorem side_strict {z : Fin 6 → ℂ} (hz : Optimal z) (ho : BoundaryOrder z)
    (i : Fin 6) : ‖z i - z (i+1)‖ < 2 := by
  apply (hz.1 i (i+1)).lt_of_ne
  intro h
  let σ : Equiv.Perm (Fin 6) := Equiv.addRight (i+1)
  let w := z ∘ σ
  have hrot : ∀ j, σ (j+1) = σ j + 1 := by
    intro j
    change (j+1)+(i+1) = (j+(i+1))+1
    ac_rfl
  have hsum : (∑ j, len (w j) (w (j+1))) ≤ 6 * Real.sqrt t := by
    simp only [w, Function.comp_apply, hrot]
    rw [Equiv.sum_comp σ (fun k => len (z k) (z (k+1)))]
    exact perimeter_six ho hz.1
  have h50 : len (w 5) (w 0) = 1 := by
    have h5 : σ 5 = i := by
      change 5 + (i + 1) = i
      rw [add_comm i, ← add_assoc, show (5:Fin 6)+1=0 by decide, zero_add]
    have h0 : σ 0 = i+1 := zero_add _
    simp [w, h5, h0, len, h]
  rw [Fin.sum_univ_six] at hsum
  change len (w 0) (w 1) + len (w 1) (w 2) + len (w 2) (w 3) +
      len (w 3) (w 4) + len (w 4) (w 5) + len (w 5) (w 0) ≤ _ at hsum
  rw [h50] at hsum
  have hs : Real.sqrt t ≤ 1553/3000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, t_range.2.le⟩
  have hw : Optimal w := hz.comp_perm σ
  have hl := side_product hw.1 (by linarith only [hsum, hs])
  exact hl.not_ge (six_lower.trans_eq hw.2.symm)

end Erdos1045.Small
