module

public import Diameter.Defs
public import Diameter.IntervalTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Erdos1045.QI

namespace Taylor

/-- From the first omitted term onwards the ratio of consecutive norms is at most 1/2. -/
def Good (q : ℚ) (n : ℕ) : Prop := |q| / n.succ ≤ 1 / 2

instance (q : ℚ) (n : ℕ) : Decidable (Good q n) := by unfold Good; infer_instance

def err (q : ℚ) (n : ℕ) : ℚ := |q| ^ n / n.factorial * 2

def expVal (q : ℚ) (n : ℕ) : ℚ := (run q.num 0 q.den n).real

def cosVal (q : ℚ) (n : ℕ) : ℚ := (run 0 q.num q.den n).real

def sinVal (q : ℚ) (n : ℕ) : ℚ := (run 0 q.num q.den n).imag

theorem bounds (q : ℚ) (n : ℕ) (r i : ℤ) (w : ℂ) (hw : embed r i / q.den = w)
    (hn : ‖w‖ = |(q : ℝ)|) (h : Good q n) :
    |(Complex.exp w).re - ((run r i q.den n).real : ℝ)| ≤ (err q n : ℝ) ∧
    |(Complex.exp w).im - ((run r i q.den n).imag : ℝ)| ≤ (err q n : ℝ) := by
  have hg : ‖w‖ / n.succ ≤ 1 / 2 := by
    rw [hn]
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs]
      using (Rat.cast_le (K := ℝ)).mpr h
  have he := Complex.exp_bound' hg
  have hv := values r i q.den n q.pos
  dsimp only at hv
  rw [hw] at hv
  rw [hv.1, hv.2, ← Complex.sub_re, ← Complex.sub_im]
  rw [hn] at he
  simp only [err, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_abs, Rat.cast_natCast,
    Rat.cast_ofNat]
  exact ⟨(Complex.abs_re_le_norm _).trans he, (Complex.abs_im_le_norm _).trans he⟩

theorem exp_error {q : ℚ} {n : ℕ} (h : Good q n) :
    |Real.exp (q : ℝ) - (expVal q n : ℝ)| ≤ (err q n : ℝ) := by
  have he : embed q.num 0 / q.den = ((q : ℝ) : ℂ) := by
    rw [Complex.ofReal_ratCast, Rat.cast_def]
    simp only [embed, Int.cast_zero, zero_mul, add_zero]
  have hv := bounds q n q.num 0 ((q : ℝ) : ℂ) he (Complex.norm_ratCast q) h
  rw [Complex.exp_ofReal_re] at hv
  exact hv.1

theorem trig_error {q : ℚ} {n : ℕ} (h : Good q n) :
    |Real.cos (q : ℝ) - (cosVal q n : ℝ)| ≤ (err q n : ℝ) ∧
    |Real.sin (q : ℝ) - (sinVal q n : ℝ)| ≤ (err q n : ℝ) := by
  have he : embed 0 q.num / q.den = ((q : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_ratCast, Rat.cast_def, div_mul_eq_mul_div]
    simp only [embed, Int.cast_zero, zero_add]
  have hn : ‖((q : ℝ) : ℂ) * Complex.I‖ = |(q : ℝ)| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hv := bounds q n 0 q.num _ he hn h
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hv
  exact hv

end Taylor

open Taylor

def mid (a : QI) : ℚ := (a.lo + a.hi) / 2

def radius (a : QI) : ℚ := (a.hi - a.lo) / 2

def ExpOK (a : QI) (n : ℕ) : Prop := Good a.lo n ∧ Good a.hi n

instance (a : QI) (n : ℕ) : Decidable (a.ExpOK n) := by unfold ExpOK; infer_instance

def exp (a : QI) (n : ℕ) : QI :=
  ⟨expVal a.lo n - err a.lo n, expVal a.hi n + err a.hi n⟩

def cos (a : QI) (n : ℕ) : QI :=
  if Good a.mid n then around (cosVal a.mid n) (a.radius + err a.mid n)
  else ⟨-1, 1⟩

def sin (a : QI) (n : ℕ) : QI :=
  if Good a.mid n then around (sinVal a.mid n) (a.radius + err a.mid n)
  else ⟨-1, 1⟩

def tan (a : QI) (n : ℕ) : QI := a.sin n / a.cos n

variable {a : QI} {x : ℝ}

theorem Holds.midpoint (ha : a.Holds x) : |x - (a.mid : ℝ)| ≤ (a.radius : ℝ) := by
  simp only [mid, radius, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, abs_le]
  constructor <;> linarith [ha.1, ha.2]

theorem Holds.exp (ha : a.Holds x) (n : ℕ) (h : a.ExpOK n) :
    (a.exp n).Holds (Real.exp x) := by
  have hl := holds_around.mpr (exp_error h.1)
  have hu := holds_around.mpr (exp_error h.2)
  exact ⟨hl.1.trans (Real.exp_monotone ha.1), (Real.exp_monotone ha.2).trans hu.2⟩

theorem Holds.cos (ha : a.Holds x) (n : ℕ) : (a.cos n).Holds (Real.cos x) := by
  unfold QI.cos
  split
  next h =>
    rw [holds_around, Rat.cast_add]
    exact (abs_sub_le _ (Real.cos a.mid) _).trans (add_le_add
      ((Real.abs_cos_sub_cos_le _ _).trans ha.midpoint) (trig_error h).1)
  next =>
    simp only [Holds, Rat.cast_neg, Rat.cast_one]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem Holds.sin (ha : a.Holds x) (n : ℕ) : (a.sin n).Holds (Real.sin x) := by
  unfold QI.sin
  split
  next h =>
    rw [holds_around, Rat.cast_add]
    exact (abs_sub_le _ (Real.sin a.mid) _).trans (add_le_add
      ((Real.abs_sin_sub_sin_le _ _).trans ha.midpoint) (trig_error h).2)
  next =>
    simp only [Holds, Rat.cast_neg, Rat.cast_one]
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

theorem Holds.tan (ha : a.Holds x) (n : ℕ) (h : (a.cos n).Away) :
    (a.tan n).Holds (Real.tan x) := by
  rw [Real.tan_eq_sin_div_cos]
  exact (ha.sin n).div (ha.cos n) h

end Erdos1045.QI
