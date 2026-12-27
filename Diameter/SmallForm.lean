module

public import Diameter.SmallScore
public import Diameter.StationarySine
public import Diameter.MatrixCertificate

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset SecantMatrix

variable {ι κ τ : Type*}

/-- A quadratic majorant with a list of residual sine costs. -/
structure Form (ι κ : Type*) where
  c : ℝ
  g : ι → ℝ
  m : ι → ι → ℝ
  r : κ → ℝ

def dot [Fintype ι] (v x : ι → ℝ) := ∑ i, v i * x i

namespace Form

instance : Add (Form ι κ) where
  add a b := ⟨a.c+b.c,fun i => a.g i+b.g i,fun i j => a.m i j+b.m i j,fun k => a.r k+b.r k⟩

instance : Sub (Form ι κ) where
  sub a b := ⟨a.c-b.c,fun i => a.g i-b.g i,fun i j => a.m i j-b.m i j,fun k => a.r k-b.r k⟩

instance : Zero (Form ι κ) where
  zero := ⟨0,fun _ => 0,fun _ _ => 0,fun _ => 0⟩

def const (a : ℝ) : Form ι κ := ⟨a,fun _ => 0,fun _ _ => 0,fun _ => 0⟩

def lin (v : ι → ℝ) : Form ι κ := ⟨0,v,fun _ _ => 0,fun _ => 0⟩

def sq (v : ι → ℝ) : Form ι κ := ⟨0,fun _ => 0,fun i j => v i * v j,fun _ => 0⟩

def res [DecidableEq κ] (k : κ) : Form ι κ :=
  ⟨0,fun _ => 0,fun _ _ => 0,fun l => if l = k then 1 else 0⟩

def scale (w : ℝ) (a : Form ι κ) : Form ι κ :=
  ⟨w*a.c,fun i => w*a.g i,fun i j => w*a.m i j,fun k => w*a.r k⟩

def total (s : Finset τ) (f : τ → Form ι κ) : Form ι κ :=
  ⟨∑ t ∈ s, (f t).c,fun i => ∑ t ∈ s, (f t).g i,fun i j => ∑ t ∈ s, (f t).m i j,
    fun k => ∑ t ∈ s, (f t).r k⟩

theorem dot_total (s : Finset τ) (α : Type*) [Fintype α] (v : τ → α → ℝ) (y : α → ℝ) :
      dot (fun i => ∑ t ∈ s, v t i) y = ∑ t ∈ s, dot (v t) y := by
    simp only [dot,sum_mul]
    exact sum_comm

section Evaluation

variable [Fintype ι] [Fintype κ] (x : ι → ℝ) (u : κ → ℝ)

def val (a : Form ι κ) := a.c + dot a.g x + quad a.m x + dot a.r u

@[simp] theorem val_add (a b : Form ι κ) : val x u (a+b) = val x u a + val x u b := by
  change ((a.c+b.c)+dot (fun i => a.g i+b.g i) x+quad (fun i j => a.m i j+b.m i j) x+
    dot (fun i => a.r i+b.r i) u) = _
  rw [quad_add]
  simp only [val,dot,add_mul,sum_add_distrib]
  ring

@[simp] theorem val_sub (a b : Form ι κ) : val x u (a-b) = val x u a - val x u b := by
  change ((a.c-b.c)+dot (fun i => a.g i-b.g i) x+quad (fun i j => a.m i j-b.m i j) x+
    dot (fun i => a.r i-b.r i) u) = _
  rw [quad_sub]
  simp only [val,dot,sub_mul,sum_sub_distrib]
  ring

@[simp] theorem val_scale (w : ℝ) (a : Form ι κ) :
    val x u (scale w a) = w * val x u a := by
  simp only [val,scale,quad_scale,dot,mul_add,mul_sum,mul_assoc]

@[simp] theorem val_zero : val x u (0 : Form ι κ) = 0 := by
  change val x u ⟨0,fun _ => 0,fun _ _ => 0,fun _ => 0⟩ = 0
  simp [val,dot,quad]

@[simp] theorem val_const (a : ℝ) : val x u (const a) = a := by simp [val,const,dot,quad]

@[simp] theorem val_lin (v : ι → ℝ) : val x u (lin v) = dot v x := by simp [val,lin,dot,quad]

@[simp] theorem val_sq (v : ι → ℝ) : val x u (sq v) = dot v x ^ 2 := by
  simp [val,sq,dot,quad_outer,pow_two]

@[simp] theorem val_res [DecidableEq κ] (k : κ) : val x u (res k) = u k := by
  simp [val,res,dot,quad]

@[simp] theorem val_total (s : Finset τ) (f : τ → Form ι κ) :
    val x u (total s f) = ∑ t ∈ s, val x u (f t) := by
  simp only [val,total,sum_add_distrib,quad_sum]
  rw [dot_total s ι (fun t => (f t).g),dot_total s κ (fun t => (f t).r)]

theorem drop {x : ι → ℝ} {u : κ → ℝ} {a : Form ι κ}
    (hp : ∀ i, a.r i ≤ 0) (hu : ∀ i, 0 ≤ u i) :
    val x u a ≤ a.c + dot a.g x + quad a.m x := by
  apply add_le_of_nonpos_right
  exact sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hp i) (hu i)

end Evaluation

/-- Affine evaluation in one extra coordinate, used for strict exclusion. -/
def aug (a : Form ι κ) (c : ℝ) : Option ι → Option ι → ℝ
  | none, none => a.c-c
  | none, some i | some i, none => a.g i/2
  | some i, some j => a.m i j

def affine (x : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => x i

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem quad_aug (a : Form ι κ) (c : ℝ) (x : ι → ℝ) :
    quad (a.aug c) (affine x) = a.c + dot a.g x + quad a.m x - c := by
  unfold quad dot
  simp only [Fintype.sum_option,aug,affine,mul_one,sum_add_distrib]
  have ht : (∑ i, a.g i / 2 * x i) = (∑ i, a.g i * x i)/2 := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [ht]
  ring

theorem exclude {a : Form ι κ} {x : ι → ℝ} {u : κ → ℝ} {c : ℝ}
    (hm : NegDef (a.aug c)) (hp : ∀ k, a.r k ≤ 0) (hu : ∀ k, 0 ≤ u k) :
    val x u a < c := by
  have hn : affine x ≠ 0 := by
    intro he
    have := congrFun he none
    simp [affine] at this
  have h := hm _ hn
  rw [quad_aug] at h
  exact (drop hp hu).trans_lt (sub_neg.mp h)

theorem sharp {a : Form ι κ} {x : ι → ℝ} {u : κ → ℝ} {c : ℝ} {Q : ι → ι → ℝ}
    (hc : a.c = c) (hg : dot a.g x ≤ quad Q x)
    (hm : NegDef (fun i j => a.m i j + Q i j)) (hp : ∀ k, a.r k ≤ 0)
    (hu : ∀ k, 0 ≤ u k) (h : c ≤ val x u a) : x = 0 := by
  apply hm.eq_zero_of_nonneg
  rw [quad_add]
  linarith [drop (x := x) hp hu]

end Form

end Erdos1045.Sine
