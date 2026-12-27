module

public import Diameter.SaturationPackForm
import Diameter.BuildAfterGraphSlice

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Radix

open Finset SecantMatrix SecantMatrix.Fixed

variable {d k : ℕ}

def rightSum (v : Fin d → ℤ) : ℤ := ∑ i, v i * base^i.val
def leftSum (v : Fin d → ℤ) : ℤ := ∑ i, v i * base^(1+(d+d*i.val))

/-- Coordinates in units of a half. The two evaluation maps permit a rank-one
matrix to be evaluated with a single product, independently of dimension. -/
structure Vec (d : ℕ) where
  v : Fin d → ℤ
  left : ℤ
  right : ℤ
  cap : ℤ
  hleft : leftSum v = left
  hright : rightSum v = right
  hcap : ∀ i, |v i| ≤ cap
  nonneg : 0 ≤ cap

namespace Vec

instance : Zero (Vec d) := ⟨⟨fun _ => 0,0,0,0,
  by simp [leftSum], by simp [rightSum], fun _ => by simp, by decide⟩⟩

instance : Add (Vec d) := ⟨fun u v => ⟨fun i => u.v i + v.v i,
    u.left+v.left,u.right+v.right,u.cap+v.cap,
    by rw [← u.hleft,← v.hleft]; simp only [leftSum,add_mul,sum_add_distrib],
    by rw [← u.hright,← v.hright]; simp only [rightSum,add_mul,sum_add_distrib],
    fun i => (abs_add_le _ _).trans (add_le_add (u.hcap i) (v.hcap i)),
    add_nonneg u.nonneg v.nonneg⟩⟩

instance : Sub (Vec d) := ⟨fun u v => ⟨fun i => u.v i - v.v i,
    u.left-v.left,u.right-v.right,u.cap+v.cap,
    by rw [← u.hleft,← v.hleft]; simp only [leftSum,sub_mul,sum_sub_distrib],
    by rw [← u.hright,← v.hright]; simp only [rightSum,sub_mul,sum_sub_distrib],
    fun i => (abs_sub _ _).trans (add_le_add (u.hcap i) (v.hcap i)),
    add_nonneg u.nonneg v.nonneg⟩⟩

def mul (n : ℕ) (v : Vec d) : Vec d := ⟨fun i => (n:ℤ) * v.v i,
    n*v.left,n*v.right,n*v.cap,
    by rw [← v.hleft]; simp only [leftSum,mul_assoc,mul_sum],
    by rw [← v.hright]; simp only [rightSum,mul_assoc,mul_sum],
    fun i => by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (v.hcap i) (Int.natCast_nonneg n),
    mul_nonneg (Int.natCast_nonneg n) v.nonneg⟩

def unit : Option (Fin d) → Vec d
  | none => 0
  | some j =>
    ⟨fun i => if i = j then 1 else 0,base^(1+(d+d*j.val)),base^j.val,1,
      by simp [leftSum,ite_mul],by simp [rightSum,ite_mul],
      fun i => by split <;> decide,by decide⟩

@[simp] theorem v_add (u v : Vec d) (i : Fin d) : (u+v).v i = u.v i+v.v i := rfl
@[simp] theorem v_sub (u v : Vec d) (i : Fin d) : (u-v).v i = u.v i-v.v i := rfl
@[simp] theorem v_mul (u : Vec d) (n : ℕ) (i : Fin d) : (u.mul n).v i = n*u.v i := rfl
@[simp] theorem v_zero (i : Fin d) : (0 : Vec d).v i = 0 := rfl

def coeff (v : Vec d) (i : Fin d) : Triple :=
  ⟨5000000000000000000000 * v.v i,0,5000000000000000000000 * v.cap⟩

def Models (v : Vec d) (w : Fin d → Box) : Prop := ∀ i, (v.v i : ℝ) = 2 * (w i).x

theorem Models.valid {v : Vec d} {w : Fin d → Box} (h : v.Models w) (i : Fin d) :
    (v.coeff i).Valid scale (w i).x := by
  constructor
  · simp only [coeff,Holds,Int.cast_mul,Int.cast_ofNat,h i,Int.cast_zero,scale,Nat.cast_ofNat]
    rw [show (10000000000000000000000 : ℝ) * (w i).x -
      5000000000000000000000 * (2*(w i).x) = 0 by ring,abs_zero]
  · simp only [coeff,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 5000000000000000000000 by decide)]
    exact mul_le_mul_of_nonneg_left (v.hcap i) (by decide)

def half : ℤ := 5000000000000000000000

def weight (d : ℕ) (w : ℕ → ℤ) : ℤ := sumZ w d

def rdata (v : Vec d) : Triple :=
  ⟨half*v.right,0,half*v.cap*weight d (fun i => base^i)⟩

def ldata (v : Vec d) : Triple :=
  ⟨half*v.left,0,half*v.cap*weight d (fun i => base^(1+(d+d*i)))⟩

theorem rdata_eq (v : Vec d) : v.rdata =
    ⟨rightSum (fun i => (v.coeff i).c),0,rightSum (fun i => (v.coeff i).m)⟩ := by
  simp only [rdata,← v.hright,rightSum,coeff,half,weight,sumZ_eq,mul_sum,mul_assoc]

theorem ldata_eq (v : Vec d) : v.ldata =
    ⟨leftSum (fun i => (v.coeff i).c),0,leftSum (fun i => (v.coeff i).m)⟩ := by
  simp only [ldata,← v.hleft,leftSum,coeff,half,weight,sumZ_eq,mul_sum,mul_assoc]

def lin (v : Vec d) : Radix.Code :=
  ⟨⟨base*v.rdata.c,0,base*v.rdata.m⟩,1,half*v.cap,true⟩

def sq (v : Vec d) : Radix.Code :=
  ⟨⟨v.ldata.c*v.rdata.c,0,v.ldata.m*v.rdata.m⟩,2,(half*v.cap)*(half*v.cap),true⟩

theorem lin_shift (v : Fin d → ℤ) :
    (∑ i, v i * base^(1+i.val)) = base * rightSum v := by
  rw [rightSum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,pow_one]
  ring

theorem Models.lin {v : Vec d} {w : Fin d → Box} (h : v.Models w) :
    v.lin.Represents (channel (0 : ℝ) (fun i => (w i).x) (fun _ _ => 0)
      (fun _ : Fin k => 0)) := by
  intro _
  have hnn := mul_nonneg (show (0 : ℤ) ≤ half by decide) v.nonneg
  refine ⟨channel 0 v.coeff (fun _ _ => 0) (fun _ => 0),?_,?_⟩
  · change pack (channel (⟨0,0,0⟩ : Triple) v.coeff
      (fun _ _ => ⟨0,0,0⟩) (fun _ : Fin k => ⟨0,0,0⟩)) = _
    have hr (i : Fin d) : (v.coeff i).r = 0 := rfl
    simp only [pack,map_channel,write_channel,hr,Vec.lin,v.rdata_eq,zero_mul,
      sum_const_zero,zero_add,add_zero,lin_shift]
  intro i
  rcases i with i | i | ⟨i,j⟩ | i
  · exact ⟨Triple.valid_zero _,hnn⟩
  · simp only [Vec.lin,channel,pow_one]
    exact ⟨h.valid i,by simp [Triple.size,coeff,half]⟩
  all_goals exact ⟨Triple.valid_zero _,hnn⟩

theorem Models.sq {v : Vec d} {w : Fin d → Box} (h : v.Models w) :
    v.sq.Represents (channel (0:ℝ) (fun _ => 0) (fun i j => (w i).x * (w j).x)
      (fun _ : Fin k => 0)) := by
  intro _
  have hnn := mul_self_nonneg (half*v.cap)
  refine ⟨channel 0 (fun _ => 0) (fun i j => v.coeff i * v.coeff j) (fun _ => 0),?_,?_⟩
  · change pack (channel (⟨0,0,0⟩ : Triple) (fun _ => ⟨0,0,0⟩)
      (fun i j => v.coeff i * v.coeff j) (fun _ : Fin k => ⟨0,0,0⟩)) = _
    have hc (a b : Triple) : (a*b).c = a.c*b.c := rfl
    have hr (i j : Fin d) : (v.coeff i * v.coeff j).r = 0 := by
      change _ * (0:ℤ) + 0 * _ + 0 * 0 = 0
      simp
    have hm (a b : Triple) : (a*b).m = a.m*b.m := rfl
    simp only [pack,map_channel,write_channel,hc,hr,hm,Vec.sq,v.rdata_eq,v.ldata_eq,
      leftSum,rightSum,zero_mul,sum_const_zero,zero_add,add_zero,Radix.Code.outer]
  intro i
  rcases i with i | i | ⟨i,j⟩ | i
  · exact ⟨Triple.valid_zero _,hnn⟩
  · exact ⟨Triple.valid_zero _,hnn⟩
  · simp only [Vec.sq,channel,pow_two,Triple.size_mul]
    exact ⟨(h.valid i).mul (h.valid j),by simp [Triple.size,coeff,half]⟩
  exact ⟨Triple.valid_zero _,hnn⟩

end Vec

end Erdos1045.Sine.Radix

namespace Erdos1045.Sine

open Radix

variable {d k : ℕ}

namespace PForm

def vlin (v : Vec d) (w : Fin d → Box) (h : v.Models w) : PForm d k :=
  ⟨BForm.lin w,v.lin,h.lin⟩

def vsq (v : Vec d) (w : Fin d → Box) (h : v.Models w) : PForm d k :=
  ⟨BForm.sq w,v.sq,h.sq⟩

@[simp] theorem vlin_source (v : Vec d) (w : Fin d → Box) (h : v.Models w) :
    (vlin v w h : PForm d k).source = BForm.lin w := rfl

@[simp] theorem vsq_source (v : Vec d) (w : Fin d → Box) (h : v.Models w) :
    (vsq v w h : PForm d k).source = BForm.sq w := rfl

end PForm

namespace Frame

variable (f : Frame d k)

theorem unit_row (i : ℕ) (a : Fin d) :
    (((Vec.unit (f.coord i)).v a : ℤ) : ℝ) = (f.row i a).x := by
  unfold row
  cases h : f.coord i with
  | none => simp [Vec.unit]
  | some j =>
    by_cases hj : a = j
    · subst j; simp [Vec.unit]
    simp [Vec.unit,hj,Ne.symm hj]

def unitVec (i j : ℕ) := (Vec.unit (f.coord i) - Vec.unit (f.coord j)).mul 2

theorem unitVec_models (i j : ℕ) :
    (f.unitVec i j).Models (fun l => f.row i l - f.row j l) := by
  intro a
  simp only [unitVec,Vec.v_mul,Vec.v_sub,Int.cast_mul,Int.cast_sub,unit_row,Box.sub_x]
  norm_num

end Frame

end Erdos1045.Sine
