module

public import Diameter.SmallSixHub

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- Scalar data for a fixed squared distance x between the outer contacts. -/
structure HubCost (x m k f B : ℝ) : Prop where
  k0 : 0 ≤ k
  b0 : 0 < B
  order : m * (2-m+k/2) ≤ 2*B
  scalar : ∀ u v : ℝ, Wing x u v → 4*u*v + u^2 + v^2 - k*(u+v) ≤ f
  total : 1-x+2*m+2*f+k*(6*Real.sqrt t - 2*Real.sqrt m) ≤ 7*B
  final : x*m^2*B^7 ≤ 128*t^9

def HubCosts : Prop := ∀ m : ℝ, 0 < m → m ≤ t → ∃ k f B, HubCost (4*m-m^2) m k f B

theorem arc_budget {m b c : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 4*m-m^2 = b^2+c^2+(2-m)*(b*c)) :
    b*c ≤ m ∧ 2*Real.sqrt m - (m-b*c)/2 ≤ b+c := by
  have h : b*c ≤ m := by
    apply le_of_mul_le_mul_left _ (by linarith [t_lt_half] : 0 < 4-m)
    nlinarith [sq_nonneg (b-c)]
  refine ⟨h,?_⟩
  have he' : (2*Real.sqrt m)^2-(b+c)^2 = m*(m-b*c) := by
    rw [mul_pow, Real.sq_sqrt hm]
    nlinarith
  have hs : m ≤ Real.sqrt m := (Real.le_sqrt hm hm).2 (by nlinarith [t_lt_half])
  have hp : 0 ≤ 2*Real.sqrt m + (b+c) := by positivity
  rcases hp.eq_or_lt with heq | hp'
  · linarith
  apply le_of_mul_le_mul_left _ hp'
  nlinarith [mul_nonneg (show 0 ≤ 2*Real.sqrt m + (b+c)-2*m by linarith)
    (sub_nonneg.mpr h)]

theorem cost9 {m B a p q g h w : ℝ} (hm : 0 < m) (hB : 0 < B) (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hg : 0 ≤ g) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hs : 2*B*a + m*(4*p+4*q+g+h+w) ≤ 9*m*B) :
    16 * (a*p*q)^2 * g*h*w ≤ m^2*B^7 := by
  have hs' : (B*a+B*a+2*m*p+2*m*p+2*m*q+2*m*q+m*g+m*h+m*w)/9 ≤ m*B := by
    linarith only [hs]
  have h9 := amgm9 (a := B*a) (b := B*a) (c := 2*m*p) (e := 2*m*p)
    (f := 2*m*q) (g := 2*m*q) (h := m*g) (i := m*h) (j := m*w)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
  have h9' := h9.trans (pow_le_pow_left₀ (by positivity) hs' 9)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^2*m^7)
  linarith only [h9']

theorem HubCost.apply {x m k f B : ℝ} (cst : HubCost x m k f B) (hm : 0 < m) (hmt : m ≤ t)
    (hx : x = 4*m-m^2) {b c u v r s g h w : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hu : Wing x u v) (hr : Wing x r s) (he : x = b^2+c^2+(2-m)*(b*c))
    (hperi : u+v+r+s+b+c ≤ 6*Real.sqrt t)
    (hcent : g+h+w ≤ 1-x + b^2+c^2+u^2+v^2+r^2+s^2) :
    x * ((b*c)*(u*v)*(r*s))^2 * g*h*w ≤ 8*t^9 := by
  obtain ⟨ha,hs⟩ := arc_budget hm.le hmt hb hc (hx.symm.trans he)
  have hx0 : 0 ≤ x := by nlinarith [t_lt_half]
  have hlin := mul_le_mul_of_nonneg_left (show (u+v)+(r+s) ≤
      6*Real.sqrt t - 2*Real.sqrt m + (m-b*c)/2 by linarith only [hs,hperi]) cst.k0
  have hcost : 4*(u*v)+4*(r*s)+g+h+w ≤ 7*B + (2-m+k/2)*(m-b*c) := by
    linarith only [cst.scalar _ _ hu, cst.scalar _ _ hr, hcent, hlin,
      cst.total, he, hx]
  have hs' : 2*B*(b*c) + m*(4*(u*v)+4*(r*s)+g+h+w) ≤ 9*m*B := by
    linarith only [mul_le_mul_of_nonneg_left hcost hm.le,
      mul_le_mul_of_nonneg_right cst.order (sub_nonneg.mpr ha)]
  have hprod := cost9 hm cst.b0 (mul_nonneg hb hc) (mul_nonneg hu.1 hu.2.2.1)
    (mul_nonneg hr.1 hr.2.2.1) hg hh hw hs'
  linarith only [mul_le_mul_of_nonneg_left hprod hx0, cst.final]

theorem HubCosts.bound (hcert : HubCosts) {z : Sites} (hz : Optimal z)
    (ho : BoundaryOrder z) (hh : Hub z) : Δ z ≤ 2^33 * t^9 := by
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
  obtain ⟨k,f,B,hc⟩ := hcert m hm hmt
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
  have ht := two_triples (z 0) (z 2) (z 4) (z 1) (z 3) (z 5)
  obtain ⟨h02,h03,h04⟩ := hh
  rw [h02.d_eq,h03.d_eq,h04.d_eq,d_comm (z 4) (z 3)] at ht
  have hu := hc.apply hm hmt hx (len_nonneg _ _) (len_nonneg _ _)
    (d_nonneg (z 1) (z 3)) (d_nonneg (z 1) (z 5)) (d_nonneg (z 3) (z 5))
    h₁ h₂ he' (by linarith only [hp]) (by
      simp only [len_sq,x]
      linarith only [ht,d_le hz.1 4 1,d_le hz.1 2 5])
  simp only [mul_pow,len_sq,x] at hu
  rw [d_comm (z 2) (z 1)] at hu
  have hd : Δ z =
      (2^30 * (d (z 2) (z 4) * ((d (z 2) (z 3)*d (z 3) (z 4)) *
       (d (z 0) (z 5)*d (z 4) (z 5)) * (d (z 0) (z 1)*d (z 1) (z 2))) *
       d (z 1) (z 3)*d (z 1) (z 5)*d (z 3) (z 5))) * d (z 1) (z 4)*d (z 2) (z 5) := by
    rw [delta_six,h02.d_eq,h03.d_eq,h04.d_eq]
    ring
  rw [hd]
  refine le_trans (mul_le_of_le_one_right (by unfold d; positivity) (d_le hz.1 2 5)) ?_
  refine le_trans (mul_le_of_le_one_right (by unfold d; positivity) (d_le hz.1 1 4)) ?_
  linarith only [hu]

end Erdos1045.Small
