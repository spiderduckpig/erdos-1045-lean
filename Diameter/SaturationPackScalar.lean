module

public import Diameter.SaturationPackRadix
import Diameter.BuildAfterStationaryGrid16

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Radix

open SecantMatrix.Fixed Finset

/-- A signed center with an error radius and an upper bound on the absolute
center. All three components combine by polynomials, allowing simultaneous
evaluation of many entries by substituting a large integer for a variable. -/
structure Triple where
  c : ℤ
  r : ℤ
  m : ℤ

namespace Triple

variable {a b : Triple} {s t x y : ℝ}

instance : Zero Triple := ⟨⟨0,0,0⟩⟩
instance : Add Triple := ⟨fun a b => ⟨a.c+b.c,a.r+b.r,a.m+b.m⟩⟩
instance : Sub Triple := ⟨fun a b => ⟨a.c-b.c,a.r+b.r,a.m+b.m⟩⟩
instance : Mul Triple := ⟨fun a b =>
  ⟨a.c*b.c,a.m*b.r + a.r*b.m + a.r*b.r,a.m*b.m⟩⟩

def size (a : Triple) := a.m + a.r

def Valid (a : Triple) (s x : ℝ) : Prop :=
  Holds ⟨a.c,a.r⟩ s x ∧ |a.c| ≤ a.m

theorem valid_zero (s : ℝ) : Valid 0 s 0 := ⟨zero s,by decide⟩

theorem Valid.radius (h : a.Valid s x) : 0 ≤ a.r := by
  have hr : 0 ≤ (a.r : ℝ) := (abs_nonneg _).trans h.1
  exact_mod_cast hr

theorem Valid.magnitude (h : a.Valid s x) : 0 ≤ a.m :=
  (abs_nonneg a.c).trans h.2

theorem Valid.size_nonneg (h : a.Valid s x) : 0 ≤ a.size := add_nonneg h.magnitude h.radius

theorem Valid.add (ha : a.Valid s x) (hb : b.Valid s y) : (a+b).Valid s (x+y) :=
  ⟨ha.1.add hb.1,(abs_add_le a.c b.c).trans (add_le_add ha.2 hb.2)⟩

theorem Valid.sub (ha : a.Valid s x) (hb : b.Valid s y) : (a-b).Valid s (x-y) :=
  ⟨ha.1.sub hb.1,(abs_sub a.c b.c).trans (add_le_add ha.2 hb.2)⟩

theorem Valid.mul (ha : a.Valid s x) (hb : b.Valid t y) : (a*b).Valid (s*t) (x*y) := by
  have hm := ha.1.mul hb.1
  rw [mul_eq] at hm
  constructor
  · refine le_trans hm ?_
    change (((|a.c| * b.r + |b.c| * a.r + a.r * b.r:ℤ):ℝ)) ≤
      (((a.m*b.r + a.r*b.m + a.r*b.r:ℤ):ℝ))
    have h₁ := mul_le_mul_of_nonneg_right ha.2 hb.radius
    have h₂ := mul_le_mul_of_nonneg_right hb.2 ha.radius
    rw [mul_comm a.r b.m]
    exact_mod_cast add_le_add (add_le_add h₁ h₂) (le_refl (a.r*b.r))
  · change |a.c*b.c| ≤ a.m*b.m
    rw [abs_mul]
    exact mul_le_mul ha.2 hb.2 (abs_nonneg _) ha.magnitude

theorem size_add (a b : Triple) : (a+b).size = a.size+b.size := by
  change a.m+b.m+(a.r+b.r) = a.m+a.r+(b.m+b.r)
  ring

theorem size_sub (a b : Triple) : (a-b).size = a.size+b.size := size_add a b

theorem size_mul (a b : Triple) : (a*b).size = a.size*b.size := by
  change a.m*b.m+(a.m*b.r+a.r*b.m+a.r*b.r) = (a.m+a.r)*(b.m+b.r)
  ring

def box (b : Box) : Triple :=
  let a := quantize b.q
  ⟨a.c,a.r,|a.c|⟩

theorem valid_box {b : Box} (h : b.ok = true) : (box b).Valid scale b.x :=
  ⟨quantize_holds (b.sound h),le_rfl⟩

def shift (a : Triple) (j : ℕ) : Triple :=
  let w := (scale:ℤ)^j
  ⟨w*a.c,w*a.r,w*a.m⟩

theorem shift_size (a : Triple) (j : ℕ) : (a.shift j).size = (scale:ℤ)^j*a.size := by
  simp only [shift,size,mul_add]

theorem Valid.shift {s₀ : ℕ} (ha : a.Valid ((scale:ℝ)^s₀) x) {m : ℕ} (hm : s₀ ≤ m) :
    (a.shift (m-s₀)).Valid ((scale:ℝ)^m) x := by
  have hw : 0 ≤ (scale:ℤ)^(m-s₀) := by positivity
  constructor
  · change |(scale:ℝ)^m * x - (((scale:ℤ)^(m-s₀)*a.c:ℤ):ℝ)| ≤
      (((scale:ℤ)^(m-s₀)*a.r:ℤ):ℝ)
    push_cast
    have hs := mul_le_mul_of_nonneg_left ha.1
      (show 0 ≤ (scale:ℝ)^(m-s₀) by positivity)
    rw [← abs_of_nonneg (show 0 ≤ (scale:ℝ)^(m-s₀) by positivity),← abs_mul] at hs
    simp only [mul_sub,← mul_assoc,← pow_add,Nat.sub_add_cancel hm,
      abs_of_nonneg (show 0 ≤ (scale:ℝ)^(m-s₀) by positivity)] at hs
    exact hs
  · change |(scale:ℤ)^(m-s₀)*a.c| ≤ (scale:ℤ)^(m-s₀)*a.m
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ha.2 hw

end Triple

end Erdos1045.Sine.Radix
