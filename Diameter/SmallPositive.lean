module

public import Diameter.SmallFourBound
public import Diameter.SmallPack

@[expose] public section

namespace Erdos1045.Small

open Pack

/-- A pair of integer polynomial encodings for coefficients in the basis 1, 2 - √3. -/
structure QCode where
  a : Code
  b : Code

namespace QCode

instance : Add QCode := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Neg QCode := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Mul QCode := ⟨fun x y =>
  ⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a+Code.const 4*(x.b*y.b)⟩⟩

def den : ℤ := 10000000000000000000000000000000000000000
def lo : ℤ := 2679491924311227064725536584941276330571

def good (p : QCode) : Bool :=
  (Code.const den*p.a + Code.const lo*p.b).good &&
    (Code.const den*p.a + Code.const (lo+1)*p.b).good

def Rep (x y : ℝ) (p : QCode) (z : ℝ) : Prop :=
  ∃ a b : ℝ, p.a.Rep x y a ∧ p.b.Rep x y b ∧ a+b*t = z

variable {x y a b : ℝ} {p q : QCode}

theorem Rep.add (hp : Rep x y p a) (hq : Rep x y q b) : Rep x y (p+q) (a+b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  obtain ⟨w,z,hw,hz,rfl⟩ := hq
  exact ⟨_,_,hu.add hw,hv.add hz,by ring⟩

theorem Rep.neg (hp : Rep x y p a) : Rep x y (-p) (-a) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  exact ⟨_,_,hu.neg,hv.neg,by ring⟩

theorem Rep.mul (hp : Rep x y p a) (hq : Rep x y q b) : Rep x y (p*q) (a*b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  obtain ⟨w,z,hw,hz,rfl⟩ := hq
  refine ⟨_,_,(hu.mul hw).add (hv.mul hz).neg,
    ((hu.mul hz).add (hv.mul hw)).add ((Code.rep_const x y 4).mul (hv.mul hz)),?_⟩
  push_cast
  linear_combination -v*z*t_rel

theorem t_bounds : (lo:ℝ) ≤ (den:ℝ)*t ∧ (den:ℝ)*t ≤ ((lo+1:ℤ):ℝ) := by
  unfold lo den t
  norm_num
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

theorem Rep.nonneg (hp : Rep x y p a) (ht : p.good = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ a := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hp
  rw [good,Bool.and_eq_true] at ht
  have hden : 0 < (den : ℝ) := by norm_num [den]
  apply nonneg_of_mul_nonneg_right _ hden
  rcases le_total (0:ℝ) v with hv0 | hv0
  · have hl := (((Code.rep_const x y den).mul hu).add ((Code.rep_const x y lo).mul hv)).nonneg
      ht.1 hx hy
    linarith only [hl,mul_le_mul_of_nonneg_right t_bounds.1 hv0]
  · have hh := (((Code.rep_const x y den).mul hu).add ((Code.rep_const x y (lo+1)).mul hv)).nonneg
      ht.2 hx hy
    linarith only [hh,mul_le_mul_of_nonpos_right t_bounds.2 hv0]

end QCode

/-- Bivariate expressions evaluated in a packed coefficient representation. -/
inductive Bi where
  | C : ℤ → Bi
  | T : Bi
  | X : Bi
  | Y : Bi
  | plus : Bi → Bi → Bi
  | opp : Bi → Bi
  | times : Bi → Bi → Bi

namespace Bi

instance : Add Bi := ⟨plus⟩
instance : Neg Bi := ⟨opp⟩
instance : Sub Bi := ⟨fun x y => x + -y⟩
instance : Mul Bi := ⟨times⟩

def pack : Bi → QCode
  | C a => ⟨Code.const a,Code.const 0⟩
  | T => ⟨Code.const 0, Code.const 1⟩
  | X => ⟨Code.X,Code.const 0⟩
  | Y => ⟨Code.Y,Code.const 0⟩
  | plus a b => a.pack + b.pack
  | opp a => -a.pack
  | times a b => a.pack * b.pack

def good (p : Bi) : Bool := p.pack.good

noncomputable def value (x y : ℝ) : Bi → ℝ
  | C a => a
  | T => t
  | X => x
  | Y => y
  | plus a b => value x y a + value x y b
  | opp a => -value x y a
  | times a b => value x y a * value x y b

theorem rep (p : Bi) (x y : ℝ) : p.pack.Rep x y (value x y p) := by
  induction p with
  | C a => exact ⟨_,_,Code.rep_const x y a,Code.rep_const x y 0,by simp [value]⟩
  | T => exact ⟨_,_,Code.rep_const x y 0,Code.rep_const x y 1,by simp [value]⟩
  | X => exact ⟨_,_,Code.rep_X x y,Code.rep_const x y 0,by simp [value]⟩
  | Y => exact ⟨_,_,Code.rep_Y x y,Code.rep_const x y 0,by simp [value]⟩
  | plus a b ha hb => exact ha.add hb
  | opp a ha => exact ha.neg
  | times a b ha hb => exact ha.mul hb

theorem nonneg {p : Bi} (h : good p = true) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value x y p := (p.rep x y).nonneg h hx hy

@[simp] theorem val_const (x y : ℝ) (a : ℤ) : value x y (C a) = a := rfl
@[simp] theorem val_T (x y : ℝ) : value x y T = t := rfl
@[simp] theorem val_X (x y : ℝ) : value x y X = x := rfl
@[simp] theorem val_Y (x y : ℝ) : value x y Y = y := rfl
@[simp] theorem val_add (x y : ℝ) (a b : Bi) :
    value x y (a+b) = value x y a + value x y b := rfl
@[simp] theorem val_neg (x y : ℝ) (a : Bi) : value x y (-a) = -value x y a := rfl
@[simp] theorem val_sub (x y : ℝ) (a b : Bi) :
    value x y (a-b) = value x y a - value x y b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem val_mul (x y : ℝ) (a b : Bi) :
    value x y (a*b) = value x y a * value x y b := rfl

end Bi
end Erdos1045.Small
