module

public import Diameter.SmallSixCost
public import Diameter.SmallPositive
import Diameter.BuildAfterStationaryAngles70

@[expose] public section

namespace Erdos1045.Small.Price

def N {R : Type} [Sub R] [Mul R] (x r d g j u v : R) (three : R) : R :=
  let b := r*j*v-g*u*d
  let c := d*v
  b*b - (g*g)*(c*c-x*u*(three*c-x*v-d*u))

def D {R : Type} [Add R] [Sub R] [Mul R] (x r d g j u v : R) (two six : R) : R :=
  let b := r*j*v-g*u*d
  let c := d*v
  let a := six*j-two*g
  (two*g*b+(a*a)*(u*d)-(g*g)*(two*c+x*u))*c

def P {R : Type} [Add R] [Sub R] [Mul R] (x d u v n w : R) (three : R) : R :=
  let c := d*v
  let e := c*(w-n)
  x*u*((three*c-x*v-d*u)*w+c*n)*w - e*e

open Bi

def test (x r d g j u v : Bi) : Bool :=
  let n := N x r d g j u v (C 3)
  let w := D x r d g j u v (C 2) (C 6)
  good (n-w) || good (P x d u v n w (C 3))

noncomputable section

def Gate (x r g u : ℝ) : Prop :=
  let n := N x r 1 g 1 u 1 3
  let w := D x r 1 g 1 u 1 2 6
  0 ≤ n-w ∨ 0 ≤ P x 1 u 1 n w 3

theorem test_sound {xP R Q G J U V : Bi} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : test xP R Q G J U V = true)
    {x r g u : ℝ} (hx : value a b xP = x * value a b Q)
    (hr : value a b R = r * value a b Q)
    (hg : value a b G = g * value a b J)
    (hu : value a b U = u * value a b V)
    (hq : 0 < value a b Q) (hj : 0 < value a b J) (hv : 0 < value a b V) :
    Gate x r g u := by
  let n := N xP R Q G J U V (C 3)
  let w := D xP R Q G J U V (C 2) (C 6)
  let q := value a b Q
  let j := value a b J
  let v := value a b V
  have hn : value a b n = N x r 1 g 1 u 1 3 * (q*j*v)^2 := by
    simp only [n,N,val_mul,val_sub,val_const,hx,hr,hg,hu,q,j,v]
    push_cast
    ring
  have hw : value a b w = D x r 1 g 1 u 1 2 6 * (q*j*v)^2 := by
    simp only [w,D,val_mul,val_sub,val_add,val_const,hx,hr,hg,hu,q,j,v]
    push_cast
    ring
  have hqj : 0 < (q*j*v)^2 := by unfold q j v; positivity
  change (good (n-w) || good (P xP Q U V n w (C 3))) = true at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · left
    have ht := Bi.nonneg h ha hb
    rw [val_sub,hn,hw,← sub_mul] at ht
    exact nonneg_of_mul_nonneg_left ht hqj
  · right
    have ht := Bi.nonneg h ha hb
    have he : value a b (P xP Q U V n w (C 3)) =
        P x 1 u 1 (N x r 1 g 1 u 1 3) (D x r 1 g 1 u 1 2 6) 3 * ((q*j*v)^2*q*v)^2 := by
      simp only [P,val_mul,val_add,val_sub,val_const,hx,hu,hn,hw,q,v]
      push_cast
      ring
    rw [he] at ht
    exact nonneg_of_mul_nonneg_left ht (by unfold q j v; positivity)

theorem gate_bound {x r g u v : ℝ} (h : Wing x u v) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : 1 ≤ r) (hg : 0 ≤ g) (hg' : g ≤ 1) (ht : Gate x r g (u^2)) :
    (6-2*g)*u*v + g*(u^2+v^2) ≤ r := by
  obtain ⟨hu,hu',hv,hv',_,hf⟩ := h
  let n := N x r 1 g 1 (u^2) 1 3
  let w := D x r 1 g 1 (u^2) 1 2 6
  have hw : 0 ≤ w := by
    have h1 : 0 ≤ 2*g*(r-g) := by
      have hrg : 0 ≤ r-g := by linarith
      positivity
    have h2 : 0 ≤ (6-2*g)^2-(2+x)*g^2 := by
      nlinarith [mul_le_of_le_one_left (sq_nonneg g) hx', sq_nonneg (1-g)]
    unfold w D
    linarith only [h1,mul_nonneg h2 (sq_nonneg u)]
  have hv1 : v^2 ≤ 1 := by nlinarith
  have hnv : 0 ≤ n-w*v^2 := by
    change 0 ≤ n-w ∨ 0 ≤ P x 1 (u^2) 1 n w 3 at ht
    rcases ht with h | h
    · linarith [mul_le_of_le_one_right hw hv1]
    by_contra hn
    have hh : 0 < w*v^2-n := by linarith
    have hwl : 0 ≤ w-w*v^2 := by linarith [mul_le_of_le_one_right hw hv1]
    have hlt : (w-w*v^2)^2 < (w-n)^2 := by
      nlinarith [sq_pos_of_pos hh, mul_nonneg hwl hh.le]
    have hfe := mul_le_mul_of_nonneg_right hf (sq_nonneg w)
    have hh' : 0 ≤ x*u^2*(w*v^2-n)*w :=
      mul_nonneg (mul_nonneg (by positivity) hh.le) hw
    unfold P at h
    linarith only [h,hfe,hh',hlt]
  have hs : ((6-2*g)*u*v)^2 ≤ (r-g*(u^2+v^2))^2 := by
    have hff := mul_le_mul_of_nonneg_left hf (sq_nonneg g)
    unfold n N w D at hnv
    linarith only [hnv,hff]
  have hpos : 0 ≤ r-g*(u^2+v^2) := by
    by_contra hn
    have hgt : 0 < g*(u^2+v^2)-r := by linarith
    have hp : u^2 * v^2 ≥ u^2+v^2-1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (show u^2 ≤ 1 by nlinarith)) (sub_nonneg.mpr hv1)]
    have hmul := mul_le_of_le_one_left (show 0 ≤ u^2+v^2 by positivity) hg'
    have hlt : g*(u^2+v^2)-r < (6-2*g)*u*v := by
      have hp' : 0 < u*v := pos_of_mul_pos_left
        (show 0 < (u*v)*(u*v) by nlinarith) (by positivity)
      nlinarith [mul_le_of_le_one_left hp'.le hg', mul_le_of_le_one_right hu hv']
    nlinarith
  linarith [le_of_sq_le_sq hs hpos]

theorem price_bound {x R k e c u v : ℝ} (h : Wing x u v) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : 1 ≤ R) (hk : 0 ≤ k) (hk' : k ≤ 3) (he : 0 ≤ e) (he' : k*e ≤ 1)
    (_hc : 0 ≤ c) (hc' : 3*(c+e)^2 ≤ 2*R+1+2*k*e)
    (hrc : 3*c^2 ≤ 2*R) (ht : Gate x R (1-k*e) (u^2)) :
    4*u*v + u^2 + v^2 - k*(u+v) ≤ R-k*c := by
  have hb := gate_bound h hx hx' hr (by linarith : 0 ≤ 1-k*e)
    (by nlinarith : 1-k*e ≤ 1) ht
  obtain ⟨hu,hu',hv,hv',hs,_⟩ := h
  let a := (u-v)^2
  have ha : 0 ≤ a := sq_nonneg _
  have ha' : a ≤ 1 := by
    unfold a
    nlinarith [sq_le_sq' (by linarith : -(1:ℝ) ≤ u-v) (show u-v ≤ 1 by linarith)]
  have hgoal : 3*(c+e*a)^2 ≤ 2*R+(1+2*k*e)*a := by
    linarith only [mul_le_mul_of_nonneg_right hc' ha,
      mul_le_mul_of_nonneg_right hrc (sub_nonneg.mpr ha'),
      mul_nonneg (sq_nonneg e) (mul_nonneg ha (sub_nonneg.mpr ha'))]
  rcases le_total (c+e*a) (u+v) with hle | hle
  · have hs' := mul_le_mul_of_nonneg_left hle hk
    unfold a at hs'
    linarith only [hs',hb]
  · have hq : 0 ≤ 3*(c+e*a+u+v)-2*k := by linarith
    have hs' := mul_nonneg (sub_nonneg.mpr hle) hq
    unfold a at hs' hgoal
    linarith only [hs',hgoal]

end
end Erdos1045.Small.Price
