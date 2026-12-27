module

public import Diameter.SmallSixPrice
import Diameter.BuildAfterFourierLowGrid

@[expose] public section

namespace Erdos1045.Small.Price

open Bi

/-- X, M, R, S and L have a common positive denominator Q. The two integer
parameters K and E both use the fixed denominator 1000. -/
structure Row where
  X : Bi
  M : Bi
  R : Bi
  S : Bi
  L : Bi
  Q : Bi
  K : ℤ
  E : ℤ

def sqB (p : Bi) := p*p

def sevB (p : Bi) := sqB (sqB p) * (sqB p * p)

def cost (r : Row) : Bi :=
  C 500000 * (r.Q-r.X+C 2*r.M+C 2*r.R) +
  C r.K * (C 1553*r.Q - C 1000*(r.S+r.L))

def totalTest (r : Row) : Bool :=
  let b := cost r
  let z := C 3500000 * r.Q
  let k := C r.K
  let e := C r.E
  let j := C 1000
  good (r.R-r.Q) && good r.L &&
  good (C 2*r.R*r.Q - C 3*sqB r.L) &&
  good ((C 2*r.R+r.Q)*r.Q*sqB j + C 2*k*e*sqB r.Q - C 3*sqB (j*r.L+e*r.Q)) &&
  good (C 2*b-z) &&
  good (C 128 * (sevB T * sqB T) * (sevB z * r.Q * sqB r.Q) -
    r.X * sqB r.M * sevB b)

def wingTest (r : Row) (u v : Bi) : Bool :=
  test r.X r.R r.Q (C (1000000 - r.K*r.E)) (C 1000000) u v

noncomputable section

@[simp] theorem val_sqB (x y : ℝ) (p : Bi) : value x y (sqB p) = (value x y p)^2 := by
  simp [sqB, sq]

@[simp] theorem val_sevB (x y : ℝ) (p : Bi) : value x y (sevB p) = (value x y p)^7 := by
  simp only [sevB,val_mul,val_sqB]
  ring

def k (r : Row) : ℝ := (r.K:ℝ)/1000
def e (r : Row) : ℝ := (r.E:ℝ)/1000

structure Values (r : Row) (a x m R s l : ℝ) : Prop where
  x_eq : ∀ b, value a b r.X = x * value a b r.Q
  m_eq : ∀ b, value a b r.M = m * value a b r.Q
  r_eq : ∀ b, value a b r.R = R * value a b r.Q
  s_eq : ∀ b, value a b r.S = s * value a b r.Q
  l_eq : ∀ b, value a b r.L = l * value a b r.Q
  pos : ∀ b, 0 < value a b r.Q

variable {r : Row} {a x m R s l : ℝ}

theorem Values.wing (h : Values r a x m R s l) (ha : 0 ≤ a)
    {b u : ℝ} {U V : Bi} (hb : 0 ≤ b) (hv : 0 < value a b V)
    (hu : value a b U = u * value a b V) (ht : wingTest r U V = true) :
    Gate x R (1-k r*e r) u := by
  refine test_sound ha hb ht (h.x_eq b) (h.r_eq b) ?_ hu (h.pos b)
    (by norm_num) hv
  simp only [val_const,k,e]
  push_cast
  ring

def B (r : Row) (x m R s l : ℝ) : ℝ :=
  (1-x+2*m + 2*(R-k r*l) + k r*(1553/500 - 2*s))/7

theorem Values.b_eq (h : Values r a x m R s l) (b : ℝ) :
    value a b (cost r) = B r x m R s l * (3500000 * value a b r.Q) := by
  simp only [cost, val_mul,val_const,val_add,val_sub,h.x_eq,h.m_eq,h.r_eq,h.s_eq,h.l_eq,B,k]
  push_cast
  ring

structure Total (r : Row) (x m R s l : ℝ) : Prop where
  r1 : 1 ≤ R
  l0 : 0 ≤ l
  le : 3*l^2 ≤ 2*R
  le' : 3*(l+e r)^2 ≤ 2*R+1+2*k r*e r
  lb : 1/2 ≤ B r x m R s l
  ub : x*m^2*B r x m R s l ^ 7 ≤ 128*t^9

theorem Values.total (h : Values r a x m R s l) (ha : 0 ≤ a)
    (ht : totalTest r = true) : Total r x m R s l := by
  simp only [totalTest, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := ht
  have hz : (0:ℝ) ≤ 0 := le_rfl
  have hq := h.pos 0
  constructor
  · have ht1 := Bi.nonneg h1 ha hz
    rw [val_sub,h.r_eq] at ht1
    exact le_of_mul_le_mul_right (by linarith) hq
  · have ht2 := Bi.nonneg h2 ha hz
    rw [h.l_eq] at ht2
    exact nonneg_of_mul_nonneg_left ht2 hq
  · have ht3 := Bi.nonneg h3 ha hz
    simp only [val_sub,val_mul,val_const,val_sqB,h.l_eq,h.r_eq] at ht3
    push_cast at ht3
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
    linarith only [ht3]
  · have ht4 := Bi.nonneg h4 ha hz
    simp only [val_sub,val_add,val_mul,val_const,val_sqB,h.l_eq,h.r_eq] at ht4
    push_cast at ht4
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
    unfold k e
    linarith only [ht4]
  · have ht5 := Bi.nonneg h5 ha hz
    simp only [val_sub,val_mul,val_const,h.b_eq] at ht5
    push_cast at ht5
    exact le_of_mul_le_mul_right (by linarith only [ht5]) hq
  · have ht6 := Bi.nonneg h6 ha hz
    simp only [val_sub,val_mul,val_const,val_sqB,val_sevB,val_T,h.x_eq,h.m_eq,h.b_eq] at ht6
    push_cast at ht6
    apply le_of_mul_le_mul_right _ (pow_pos hq 10)
    linarith only [ht6]

theorem Total.cost_bound (h : Total r x m R s l) (hm : 0 < m) (hm' : m ≤ t)
    (hx : x = 4*m-m^2) (hs : s ≤ Real.sqrt m)
    (hk : 0 ≤ k r) (hk' : k r ≤ 3) (he : 0 ≤ e r) (he' : k r * e r ≤ 1)
    (hu : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Gate x R (1-k r*e r) u) :
    HubCost x m (k r) (R-k r*l) (B r x m R s l) := by
  have hmt := t_range.2
  have hx0 : 0 ≤ x := by nlinarith
  have hx1 : x ≤ 1 := by
    nlinarith [t_rel, mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ 4-m-t by linarith)]
  refine ⟨hk,by linarith [h.lb],?_,?_,?_,h.ub⟩
  · nlinarith [h.lb,mul_le_mul_of_nonneg_left hk' hm.le,sq_nonneg m]
  · intro u v hw
    exact price_bound hw hx0 hx1 h.r1 hk hk' he he' h.l0 h.le' h.le
      (hu _ (sq_nonneg _) (by nlinarith [hw.1,hw.2.1]))
  · have ht : Real.sqrt t ≤ 1553/3000 := Real.sqrt_le_iff.mpr ⟨by norm_num,hmt.le⟩
    have hsum := mul_le_mul_of_nonneg_left
      (show 6*Real.sqrt t - 2*Real.sqrt m ≤ 1553/500 - 2*s by linarith) hk
    unfold B
    linarith only [hsum]

end
end Erdos1045.Small.Price
