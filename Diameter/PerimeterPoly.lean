module

public import Diameter.PerimeterSine

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

/-- Integer coefficients in increasing degree. -/
def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: p => c + x * horner x p

/-- Value at the left endpoint and a lower bound on the secant slope. -/
def line (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 0)
  | c :: p =>
    let r := line a b p
    (c + a*r.1, r.1 + min (a*r.2) (b*r.2))

private theorem min_mul {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (t : ℝ) :
    min (a*t) (b*t) ≤ x*t := by
  rcases le_total 0 t with ht | ht
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha ht)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb ht)

theorem line_le {a b : ℤ} {x : ℝ} (hx : 0 ≤ x) (ha : (a : ℝ) ≤ x) (hb : x ≤ b)
    (p : List ℤ) :
    ((line a b p).1 : ℝ) + (x - a) * (line a b p).2 ≤ horner x p := by
  induction p with
  | nil => simp [line, horner]
  | cons c p ih =>
    simp only [line, horner, Int.cast_add, Int.cast_mul, Int.cast_min]
    have hm := mul_le_mul_of_nonneg_left (min_mul ha hb ((line a b p).2 : ℝ))
      (sub_nonneg.mpr ha)
    linarith only [hm, mul_le_mul_of_nonneg_left ih hx]

def pass (p : List ℤ) (a b : ℤ) : Bool :=
  let r := line a b p
  decide (0 ≤ r.1) && decide (0 ≤ r.1 + (b-a)*r.2)

theorem pass_sound {a b : ℤ} {x : ℝ} (hx : 0 ≤ x) (ha : (a : ℝ) ≤ x) (hb : x ≤ b)
    {p : List ℤ} (h : pass p a b = true) : 0 ≤ horner x p := by
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₀ : (0 : ℝ) ≤ (line a b p).1 := by exact_mod_cast h.1
  have h₁ : (0 : ℝ) ≤ (line a b p).1 + ((b : ℝ) - a) * (line a b p).2 := by
    exact_mod_cast h.2
  refine le_trans ?_ (line_le hx ha hb p)
  rcases le_total 0 ((line a b p).2 : ℝ) with ht | ht
  · exact add_nonneg h₀ (mul_nonneg (sub_nonneg.mpr ha) ht)
  · exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right (sub_le_sub_right hb _) ht))

/-- A sequence of cuts specifies a covering by adjacent intervals. -/
def passes (p : List ℤ) (a b : ℤ) : List ℤ → Bool
  | [] => pass p a b
  | c :: cs => pass p a c && passes p c b cs

theorem horner_nonneg {p : List ℤ} {a b : ℤ} {cs : List ℤ} {x : ℝ} (hx : 0 ≤ x)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (h : passes p a b cs = true) :
    0 ≤ horner x p := by
  induction cs generalizing a with
  | nil => exact pass_sound hx ha hb h
  | cons c cs ih =>
    simp only [passes, Bool.and_eq_true] at h
    rcases le_total x (c : ℝ) with hxc | hcx
    · exact pass_sound hx ha hxc h.1
    · exact ih hcx h.2

end Erdos1045.Perimeter.Uniform
