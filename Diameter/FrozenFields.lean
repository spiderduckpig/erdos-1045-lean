module

public import Diameter.Defs
public import Diameter.FrozenError
public import Diameter.FrozenEstimate
public import Diameter.FrozenRMS
import Diameter.BuildAfterConeUpper

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Tail (mean mean_le mean_add mean_mul mean_const omegaField)

structure Fields (n : ℕ) where
  word : Fin n → Bool
  θ : Fin n → ℝ
  q : Fin n → ℝ
  p : Fin n → ℝ
  b : Fin n → ℝ

variable {n : ℕ} [NeZero n] {a : State} {r : Row} {f : Fields n}

def Fields.ω (f : Fields n) := omegaField f.θ
def Fields.h (f : Fields n) (i : Fin n) := (f.θ i + f.θ (i + 1)) / 2
def Fields.sign (f : Fields n) (i : Fin n) : ℝ := if f.word i then 1 else -1
def Fields.E (f : Fields n) (r : Row) (i : Fin n) := r.slotError (f.ω i) (f.h i) (f.p i)
def Fields.J (f : Fields n) (r : Row) (i : Fin n) := |f.p i| + r.t * |f.q i|
def Fields.signedE (f : Fields n) (r : Row) (i : Fin n) :=
  f.E r i + 1.58 / (n : ℝ) ^ 2 * (f.J r i) ^ 2

structure FieldData (a : State) (f : Fields n) : Prop where
  order : a.n = (n : ℝ)
  angle : Erdos1045.Spectral.energy (Tail.realList (Tail.grid f.θ)) ≤ a.S ^ 2
  slots : ∀ i, Slot n (f.sign i) (f.q i) (f.p i) (f.ω i) (f.h i) (f.b i)
  radial : mean (fun i => f.q i ^ 2) = a.Q ^ 2
  omega : RMS f.ω (0.25 * a.S)
  omegaMax : ∀ i, |f.ω i| ≤ 2 * a.S
  mid : mean (fun i => f.h i ^ 2) ≤ (2 * 0.509) * (a.S / a.n) ^ 2
  midMax : ∀ i, |f.h i| ≤ 4.32 * kappa a.n * a.S / a.n
  transverse : RMS f.p (a.P + 0.0815 * (a.n * a.W))
  transMax : ∀ i, |f.p i| ≤ 1.415 * a.P + 0.653 * (a.n * a.W)

theorem Fields.omega_zero (f : Fields n) : mean f.ω = 0 := by
  have h : (∑ i, f.θ (i + 1)) = ∑ i, f.θ i := Equiv.sum_comp (Equiv.addRight 1) f.θ
  unfold Fields.ω omegaField
  rw [mean_mul, Tail.mean_sub]
  simp only [mean, h, sub_self, mul_zero]

theorem Row.Valid.D₀ (hr : r.Valid) : 0 ≤ r.D := by
  have h := hr.s₀
  unfold Row.D
  positivity

theorem Row.Valid.den₀ (hr : r.Valid) : 0 < 1 - r.t ^ 2 / 2 := by
  nlinarith only [hr.nonneg_t, hr.t₁]

namespace FieldData

theorem order_ge (h : FieldData a f) (ha : Spectral a) : 128 ≤ n := by
  have hh := ha.order
  rw [h.order] at hh
  exact_mod_cast hh

theorem h_rms (h : FieldData a f) (ha : Spectral a) : RMS f.h (1.01 * (a.S / a.n)) := by
  refine ⟨mul_nonneg (by norm_num) (div_nonneg ha.angle₀ ha.pos.le), ?_⟩
  linarith only [h.mid, sq_nonneg (a.S / a.n)]

theorem h_le (h : FieldData a f) (ha : Spectral a) (hb : Ready a r) (i : Fin n) :
    |f.h i| ≤ r.t := by
  apply (h.midMax i).trans
  rw [div_le_iff₀ ha.pos]
  unfold Row.t
  linarith only [mul_le_mul_of_nonneg_right (kappa_scale ha.order) ha.angle₀,
    mul_le_mul_of_nonneg_left hb.angle ha.pos.le]

theorem h_le' (h : FieldData a f) (ha : Spectral a) (hb : Ready a r)
    (hn : r.initial = false) (i : Fin n) : |f.h i| ≤ 4.32 * r.box.s / a.n := by
  apply (h.midMax i).trans
  exact div_le_div_of_nonneg_right (by linarith only [hb.scaled hn]) ha.pos.le

theorem w_le (h : FieldData a f) (hb : Ready a r) (i : Fin n) :
    |f.ω i| ≤ 2 * r.box.s := (h.omegaMax i).trans (by linarith only [hb.angle])

theorem p_rms (h : FieldData a f) (hb : Ready a r) : RMS f.p (r.box.p + 0.0815 * (a.n * a.W)) :=
  h.transverse.mono (add_le_add hb.first le_rfl)

theorem p_peak (h : FieldData a f) (ha : Spectral a) (hb : Ready a r) (i : Fin n) :
    |f.p i| ≤ 1.415 * r.box.p + 0.653 * (a.n * r.box.w) :=
  (h.transMax i).trans (by linarith only [hb.first, mul_le_mul_of_nonneg_left hb.free ha.pos.le])

theorem error₀ (hr : r.Valid) (f : Fields n) (i : Fin n) : 0 ≤ f.E r i := by
  have hD := hr.D₀
  have hH := hr.sec_pos
  unfold Fields.E Row.slotError
  positivity

theorem unsigned_error (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (i : Fin n) : |f.q i| - Box.amplitude n - f.ω i ≤ f.E r i := by
  unfold Fields.E
  linarith only [(h.slots i).amplitude (h.order_ge ha) hr (h.w_le hb i) (h.h_le ha hb i)]

theorem signed_error (h : FieldData a f) (ha : Spectral a) (hr : r.Valid) (hb : Ready a r)
    (i : Fin n) :
    |f.q i - Box.field f.word i - (if f.word i then 1 else -1) * f.ω i| ≤ f.signedE r i := by
  have he : Box.field f.word i = f.sign i * Box.amplitude n := by
    unfold Box.field Fields.sign
    split <;> simp
  rw [he]
  exact (h.slots i).signed (h.order_ge ha) hr (h.w_le hb i) (h.h_le ha hb i)

end FieldData

end Erdos1045.Frozen
