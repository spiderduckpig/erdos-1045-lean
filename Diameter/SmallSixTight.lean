module

public import Diameter.SmallSix
import Diameter.BuildAfterMatrixRoot74

@[expose] public section

noncomputable section

namespace Erdos1045.Small

private theorem triple_identity (a b c e f g : ℂ) :
    d a b + d a c + d b c + (d e f + d e g + d f g) + d (a+b+c) (e+f+g) =
      (d a e + d b e + d c e) + (d a f + d b f + d c f) + (d a g + d b g + d c g) := by
  simp only [d_coord, Complex.add_re, Complex.add_im]
  ring

private theorem pair_tight {x y : ℝ} (h : ((x+y)/2)^2 ≤ x*y) : x = y := by
  by_contra hn
  linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

/-- An optimal triple of nonnegative factors exhausts its budget and has equal factors.
Two further independent factors bounded by one must also be tight. -/
private theorem product_tight {F g h w a b s V : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (hs : g+h+w ≤ s) (hV : 0 < V) (heq : F*g*h*w*a*b = V)
    (hu : ∀ r u v : ℝ, 0 ≤ r → 0 ≤ u → 0 ≤ v → r+u+v ≤ s → F*r*u*v ≤ V) :
    a = 1 ∧ b = 1 ∧ g+h+w = s ∧ g = h ∧ h = w := by
  have h0 : 0 < F*g*h*w*a*b := by rw [heq]; exact hV
  have h1 := pos_of_mul_pos_left h0 hb
  have h2 := pos_of_mul_pos_left h1 ha
  have h3 := pos_of_mul_pos_left h2 hw
  have h4 := pos_of_mul_pos_left h3 hh
  have h5 := pos_of_mul_pos_left h4 hg
  have h6 := pos_of_mul_pos_right h2 h3.le
  have haL := mul_le_of_le_one_right h2.le ha'
  have hbL := mul_le_of_le_one_right h1.le hb'
  have hU := (hu g h w hg hh hw hs).trans heq.symm.le
  have ea : a = 1 := by
    refine le_antisymm ha' (le_of_mul_le_mul_left ?_ h2)
    rw [mul_one]
    exact hU.trans hbL
  have eb : b = 1 := by
    refine le_antisymm hb' (le_of_mul_le_mul_left ?_ h1)
    rw [mul_one]
    exact haL.trans hU
  rw [ea,eb,mul_one,mul_one] at heq
  refine ⟨ea,eb,le_antisymm hs ?_,pair_tight ?_,pair_tight ?_⟩
  · have hl : s-(g+h) ≤ w := by
      apply le_of_mul_le_mul_left _ h3
      rw [heq]
      exact hu g h (s-(g+h)) hg hh (by linarith only [hw,hs]) (by linarith)
    linarith only [hl]
  · apply le_of_mul_le_mul_left _ (mul_pos h5 h6)
    have hm := hu ((g+h)/2) ((g+h)/2) w (by positivity) (by positivity) hw
      (by linarith only [hs])
    linarith only [hm,heq]
  · apply le_of_mul_le_mul_left _ h4
    have hm := hu g ((h+w)/2) ((h+w)/2) hg (by positivity) (by positivity)
      (by linarith only [hs])
    linarith only [hm,heq]

set_option maxHeartbeats 1400000 in
/-- Equality in the six-site bound makes the three opposite pairs diameters,
puts the two centroids together, and makes the odd triangle equilateral. -/
theorem hub_tight {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z) (hh : Hub z) :
    contact z 1 4 ∧ contact z 2 5 ∧
    z 0 + z 2 + z 4 = z 1 + z 3 + z 5 ∧
    d (z 1) (z 3) = d (z 1) (z 5) ∧ d (z 1) (z 5) = d (z 3) (z 5) := by
  let x := d (z 2) (z 4)
  let m := 2 - Real.sqrt (4-x)
  have h1 : x ≤ 1 := d_le hz.1 2 4
  have h0 : 0 < x := by
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.injective.ne (by decide : (2:Fin 6) ≠ 4)))
    unfold x d
    positivity
  have hx : x = 4*m-m^2 := by
    unfold m
    nlinarith [Real.sq_sqrt (show 0 ≤ 4-x by linarith)]
  have hm : 0 < m := by nlinarith [sq_nonneg m]
  have hmt : m ≤ t := by
    unfold m t
    exact sub_le_sub_left (Real.sqrt_le_sqrt (by linarith)) _
  obtain ⟨k,f,B,hc⟩ := Price.all_costs m hm hmt
  rw [← hx] at hc
  obtain ⟨h₁,h₂,he⟩ := hub_wings hz.1 ho hh
  have he' : x = len (z 2) (z 3)^2 + len (z 3) (z 4)^2 +
      (2-m)*(len (z 2) (z 3)*len (z 3) (z 4)) := by
    rw [show 2-m = Real.sqrt (4-x) by unfold m; ring]
    exact he
  have hp := perimeter_six ho hz.1
  rw [Fin.sum_univ_six] at hp
  change len (z 0) (z 1) + len (z 1) (z 2) + len (z 2) (z 3) +
    len (z 3) (z 4) + len (z 4) (z 5) + len (z 5) (z 0) ≤ _ at hp
  rw [len_comm (z 1) (z 2), len_comm (z 5) (z 0)] at hp
  have ht := triple_identity (z 0) (z 2) (z 4) (z 1) (z 3) (z 5)
  obtain ⟨h02,h03,h04⟩ := hh
  rw [h02.d_eq,h03.d_eq,h04.d_eq,d_comm (z 4) (z 3),d_comm (z 4) (z 1)] at ht
  let s := 1-x + len (z 2) (z 3)^2 + len (z 3) (z 4)^2 +
    len (z 0) (z 5)^2 + len (z 4) (z 5)^2 + len (z 0) (z 1)^2 + len (z 2) (z 1)^2
  let F := x * ((len (z 2) (z 3)*len (z 3) (z 4)) *
    (len (z 0) (z 5)*len (z 4) (z 5)) * (len (z 0) (z 1)*len (z 2) (z 1)))^2
  have hu : ∀ r u v : ℝ, 0 ≤ r → 0 ≤ u → 0 ≤ v → r+u+v ≤ s → F*r*u*v ≤ 8*t^9 := by
    intro r u v hr hu hv hs
    exact hc.apply hm hmt hx (len_nonneg _ _) (len_nonneg _ _) hr hu hv
      h₁ h₂ he' (by linarith only [hp]) hs
  have hcent := d_nonneg (z 0 + z 2 + z 4) (z 1 + z 3 + z 5)
  have hs : d (z 1) (z 3) + d (z 1) (z 5) + d (z 3) (z 5) ≤ s := by
    simp only [s,len_sq,x]
    linarith only [ht,hcent,d_le hz.1 1 4,d_le hz.1 2 5]
  have hd : F*d (z 1) (z 3)*d (z 1) (z 5)*d (z 3) (z 5)*
      d (z 1) (z 4)*d (z 2) (z 5) = 8*t^9 := by
    have hd' : 2^30 * (F*d (z 1) (z 3)*d (z 1) (z 5)*d (z 3) (z 5)*
        d (z 1) (z 4)*d (z 2) (z 5)) = Δ z := by
      simp only [F,mul_pow,len_sq,x]
      rw [d_comm (z 2) (z 1),delta_six,h02.d_eq,h03.d_eq,h04.d_eq]
      ring
    apply mul_left_cancel₀ (by norm_num : (2:ℝ)^30 ≠ 0)
    rw [hd',hz.2,M_six]
    unfold t
    ring
  obtain ⟨h14,h25,heq,eg,eh⟩ := product_tight (F := F)
    (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _)
    (d_le hz.1 1 4) (d_le hz.1 2 5) hs (by have := t_pos; positivity : 0 < 8*t^9) hd hu
  refine ⟨(d_one_iff _ _).mp h14,(d_one_iff _ _).mp h25,?_,eg,eh⟩
  have hzero : d (z 0 + z 2 + z 4) (z 1 + z 3 + z 5) = 0 := by
    simp only [s,len_sq,x] at heq
    linarith only [ht,h14,h25,heq]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold d at hzero
  linarith only [hzero]

end Erdos1045.Small

