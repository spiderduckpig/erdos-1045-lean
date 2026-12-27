module

public import Diameter.Defs
public import Diameter.IntervalPi
public import Mathlib.Basic.Complex.BigOperators
import Diameter.BuildAfterConeCut

@[expose] public section

namespace Erdos1045

/-- Closed rectangle with rational endpoints in the complex plane. -/
structure CQI where
  re : QI
  im : QI
  deriving DecidableEq, Repr

namespace CQI

def Holds (a : CQI) (z : ℂ) : Prop := a.re.Holds z.re ∧ a.im.Holds z.im

def point (r i : ℚ) : CQI := ⟨QI.point r, QI.point i⟩

instance : Add CQI := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩

instance : Neg CQI := ⟨fun a => ⟨-a.re, -a.im⟩⟩

instance : Sub CQI := ⟨fun a b => a + -b⟩

instance : Mul CQI := ⟨fun a b =>
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

def normSq (a : CQI) : QI := a.re.sq + a.im.sq

def norm (a : CQI) (d : ℕ) : QI := a.normSq.sqrt d

instance : Inv CQI := ⟨fun a => ⟨a.re / a.normSq, (-a.im) / a.normSq⟩⟩

instance : Div CQI := ⟨fun a b => a * b⁻¹⟩

def conj (a : CQI) : CQI := ⟨a.re, -a.im⟩

def scale (a : CQI) (c : QI) : CQI := ⟨c * a.re, c * a.im⟩

def round (a : CQI) (d : ℕ) : CQI := ⟨a.re.round d, a.im.round d⟩

def sum {ι : Type*} (s : Finset ι) (f : ι → CQI) : CQI :=
  ⟨QI.sum s (fun i => (f i).re), QI.sum s (fun i => (f i).im)⟩

def cis (u : QI) (n : ℕ) : CQI := ⟨u.cos n, u.sin n⟩

def cisPi (q : ℚ) (n : ℕ) : CQI := ⟨QI.cosPi q n, QI.sinPi q n⟩

variable {a b : CQI} {z w : ℂ} {c : QI} {x : ℝ}

theorem holds_point (r i : ℚ) : (point r i).Holds ⟨r, i⟩ :=
  ⟨QI.holds_point _, QI.holds_point _⟩

theorem Holds.add (ha : a.Holds z) (hb : b.Holds w) : (a + b).Holds (z + w) :=
  ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem Holds.neg (ha : a.Holds z) : (-a).Holds (-z) :=
  ⟨ha.1.neg, ha.2.neg⟩

theorem Holds.sub (ha : a.Holds z) (hb : b.Holds w) : (a - b).Holds (z - w) :=
  ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩

theorem Holds.mul (ha : a.Holds z) (hb : b.Holds w) : (a * b).Holds (z * w) := by
  unfold Holds
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨(ha.1.mul hb.1).sub (ha.2.mul hb.2), (ha.1.mul hb.2).add (ha.2.mul hb.1)⟩

theorem Holds.normSq (ha : a.Holds z) : a.normSq.Holds (Complex.normSq z) := by
  rw [Complex.normSq_apply, ← sq, ← sq]
  exact ha.1.sq.add ha.2.sq

theorem Holds.sq_norm (ha : a.Holds z) : a.normSq.Holds (‖z‖ ^ 2) := by
  rw [Complex.sq_norm]
  exact ha.normSq

theorem Holds.norm (ha : a.Holds z) (d : ℕ) (hd : 0 < d) : (a.norm d).Holds ‖z‖ := by
  rw [Complex.norm_def]
  exact ha.normSq.sqrt d hd

theorem Holds.ne_zero (ha : a.Holds z) (h : 0 < a.normSq.lo) : z ≠ 0 :=
  Complex.normSq_pos.mp (ha.normSq.pos h)

theorem Holds.inv (ha : a.Holds z) (h : a.normSq.Away) : (a⁻¹).Holds (z⁻¹) := by
  unfold Holds
  rw [Complex.inv_re, Complex.inv_im]
  exact ⟨ha.1.div ha.normSq h, ha.2.neg.div ha.normSq h⟩

theorem Holds.div (ha : a.Holds z) (hb : b.Holds w) (h : b.normSq.Away) :
    (a / b).Holds (z / w) := by
  rw [div_eq_mul_inv z w]
  exact ha.mul (hb.inv h)

theorem Holds.conj (ha : a.Holds z) : a.conj.Holds (starRingEnd ℂ z) :=
  ⟨ha.1, ha.2.neg⟩

theorem Holds.scale (ha : a.Holds z) (hc : c.Holds x) : (a.scale c).Holds ((x : ℂ) * z) := by
  unfold Holds
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨hc.mul ha.1, hc.mul ha.2⟩

theorem Holds.round (ha : a.Holds z) (d : ℕ) (hd : 0 < d) : (a.round d).Holds z :=
  ⟨ha.1.round d hd, ha.2.round d hd⟩

theorem holds_sum {ι : Type*} {s : Finset ι} {f : ι → CQI} {g : ι → ℂ}
    (h : ∀ i ∈ s, (f i).Holds (g i)) : (sum s f).Holds (∑ i ∈ s, g i) := by
  unfold Holds
  rw [Complex.re_sum, Complex.im_sum]
  exact ⟨QI.holds_sum (fun i hi => (h i hi).1), QI.holds_sum (fun i hi => (h i hi).2)⟩

theorem holds_cis (hc : c.Holds x) (n : ℕ) :
    (cis c n).Holds (Complex.exp ((x : ℂ) * Complex.I)) := by
  unfold Holds
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨hc.cos n, hc.sin n⟩

theorem holds_cisPi (q : ℚ) (n : ℕ) :
    (cisPi q n).Holds (Complex.exp (((q * Real.pi : ℝ) : ℂ) * Complex.I)) := by
  unfold Holds
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨QI.holds_cosPi q n, QI.holds_sinPi q n⟩

end CQI
end Erdos1045
