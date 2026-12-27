module

public import Diameter.SmallForm

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Set Form

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The reference, angular cap and coefficients of a half-span in reduced coordinates. -/
structure Span (ι : Type*) where
  a : ℝ
  b : ℝ
  v : ι → ℝ
  fixed : Bool := false

namespace Span

variable (A : κ → Span ι) (x : ι → ℝ)

def atX (s : Span ι) (x : ι → ℝ) := s.a + dot s.v x

def Valid (s : Span ι) (x : ι → ℝ) : Prop :=
  s.a ∈ Ioo 0 (π/2) ∧ s.atX x ∈ Ioo 0 (π/2) ∧ s.b ∈ Ioo 0 (π/2) ∧
    s.atX x ≤ s.b ∧ (s.fixed = true → s.atX x = s.a)

def remainder (k : κ) :=
  B (A k).a ((A k).atX x) - L (A k).a (A k).b * (dot (A k).v x)^2

def pay (k : κ) : Form ι κ :=
  if (A k).fixed then 0 else
    scale (L (A k).a (A k).b) (sq (A k).v) + res k

def sine (k : κ) : Form ι κ :=
  scale (cos (A k).a / sin (A k).a) (lin (A k).v) - pay A k

def rebate (k : κ) : Form ι κ :=
  pay A k - scale (1/6) (sq (A k).v)

def displace (k : κ) (p : ℝ) : Form ι κ :=
  let s := A k
  let l := L p s.b
  const (B p s.a - l * (s.a-p)^2) +
    scale (cos p / sin p - cos s.a / sin s.a - 2*l*(s.a-p)) (lin s.v) -
    scale l (sq s.v) + pay A k

def splitCost (k l m : κ) : Form ι κ :=
  scale ((A l).a/(A k).a) (rebate A l) +
  scale ((A m).a/(A k).a) (rebate A m) +
  scale (U (A k).a (A k).b) (sq (A k).v) - pay A k

omit [Fintype κ] [DecidableEq κ] in
theorem shift (s : Span ι) : s.atX x - s.a = dot s.v x := by simp [atX]

omit [Fintype κ] [DecidableEq κ] in
theorem remainder_nonneg (h : ∀ k, (A k).Valid x) (k : κ) : 0 ≤ remainder A x k := by
  obtain ⟨ha,hz,hb,hzb,_⟩ := h k
  rw [remainder,← shift]
  exact sub_nonneg.mpr (B_lower ha hz hb hzb)

theorem val_pay (k : κ) (h : (A k).Valid x) :
    val x (remainder A x) (pay A k) = B (A k).a ((A k).atX x) := by
  unfold pay
  split
  next he =>
    have hs := sin_pos_of_mem_Ioo (half_pi_mem h.1)
    rw [val_zero,h.2.2.2.2 he,B,div_self hs.ne',log_one,sub_self,zero_mul,zero_add]
  next =>
    rw [val_add,val_scale,val_sq,val_res,remainder]
    ring

theorem val_sine (k : κ) (h : (A k).Valid x) :
    val x (remainder A x) (sine A k) = log (sin ((A k).atX x) / sin (A k).a) := by
  have hs := sin_pos_of_mem_Ioo (half_pi_mem h.1)
  have ht := sin_pos_of_mem_Ioo (half_pi_mem h.2.1)
  rw [sine,val_sub,val_scale,val_lin,val_pay A x k h,B,shift,
    log_div hs.ne' ht.ne',log_div ht.ne' hs.ne']
  ring

theorem val_rebate (k : κ) (h : (A k).Valid x) :
    val x (remainder A x) (rebate A k) = B (A k).a ((A k).atX x) -
      ((A k).atX x - (A k).a)^2 / 6 := by
  rw [rebate,val_sub,val_pay A x k h,val_scale,val_sq,shift]
  ring

theorem val_displace (k : κ) (h : (A k).Valid x) {p : ℝ} (hp : p ∈ Ioo 0 (π/2)) :
    0 ≤ val x (remainder A x) (displace A k p) := by
  have H := B_change (half_pi_mem h.1) hp h.2.1 h.2.2.1 h.2.2.2.1
  simp only [displace,val_add,val_const,val_scale,val_lin,val_sub,val_sq,val_pay A x k h]
  rw [shift] at H
  linarith

theorem val_split (k l m : κ) (h : ∀ i, (A i).Valid x)
    (h₁ : (A l).a + (A m).a = (A k).a)
    (h₂ : (A l).atX x + (A m).atX x = (A k).atX x) :
    0 ≤ val x (remainder A x) (splitCost A k l m) := by
  let f (i : Bool) := if i then l else m
  have H := transfer_bound (s := univ) (a := fun i => (A (f i)).a)
    (z := fun i => (A (f i)).atX x) (w := fun _ => 1)
    (fun i _ => half_pi_mem (h _).1) (fun i _ => half_pi_mem (h _).2.1)
    (fun _ _ => zero_le_one) (half_pi_mem (h k).1) (half_pi_mem (h k).2.1)
    (half_pi_mem (h k).2.2.1) (h k).2.2.2.1 (by simp [f,h₁]) (by simp [f,h₂])
  simp only [Fintype.sum_bool,f,ite_true,ite_false,Bool.false_eq_true,one_mul,shift] at H
  rw [splitCost,val_sub,val_add,val_add,val_scale,val_scale,val_scale,
    val_rebate A x l (h l),val_rebate A x m (h m),val_sq,val_pay A x k (h k)]
  simp only [shift]
  exact sub_nonneg.mpr H

end Span

end Erdos1045.Sine
