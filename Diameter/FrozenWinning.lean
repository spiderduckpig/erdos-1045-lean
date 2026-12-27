module

public import Diameter.Defs
public import Diameter.FrozenControl
import Diameter.BuildGroup0373

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (grid mean edgeReal first ratios Pair Split)
open Erdos1045.Spectral (V angleField)
open Word (matchDirection)
open Secant (center diameter)

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}
  {X v : ZMod (2 * m) → ℂ} {τ : ℝ}

theorem actual_chords (hn : 128 ≤ 2 * m) (hz : Optimal z) (hc : Word.Contacts s z)
    (ha : AngleData (matchDirection z) τ) (hu : Controlled z) (hs : Split (grid (center z)) X v m) :
    ChordData (state z s v) (frame z hs) (aD (matchDirection z)) τ where
  angle₀ := ha.pos
  angle := ha.scaled
  deficit₀ := aD₀ _
  deficit := ha.deficit
  linear := by rw [Frame.linear, frame_angular hc hs]; exact ha.linear
  real := by rw [frame_angular hc hs]; exact ha.components.1
  imag := by rw [frame_angular hc hs]; exact ha.components.2.1
  size := by rw [frame_angular hc hs]; exact ha.components.2.2
  peak := by rw [frame_angular hc hs]; exact ha.ratio_peak
  free := Tail.frame_free rfl (diameter_period z) hs (state_W z s v)
  freeImag := Tail.frame_free_imag rfl (diameter_period z) hs hn (state_W z s v)
  freePeak := Tail.frame_free_peak rfl (diameter_period z) hs hn (sqrt_nonneg _) (state_W z s v)
  model := Tail.frame_model rfl (diameter_period z) hs
  mass := Tail.frame_mass rfl (diameter_period z) hs hn (state_P z s v)
  orthogonal := Tail.frame_cross rfl (diameter_period z) hs
  distinct := by
    intro p
    rw [frame_ratio hs]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.47) (hu.radius p).1)
  radius := by intro p; rw [frame_ratio hs]; exact (hu.radius p).2
  sector := by intro p; rw [frame_ratio hs]; exact hu.sector p
  trial := by rw [frame_opt hz hs]; exact EvenTrial.trial_large hn

theorem actual_cut (hu : Controlled z) (hs : Split (grid (center z)) X v m) :
    sizeSq (frame z hs).move ≤ 3.5 := by
  have he : (frame z hs).move = fun i => ratios (grid z) i - 1 := by
    funext i
    rw [Frame.move, ← frame_ratio hs i]
    ring
  rw [he]
  exact hu.cut

theorem FieldData.after_peak {n : ℕ} [NeZero n] {a : State} {f : Fields n}
    (h : FieldData a f) (ha : Spectral a) (hS : a.S < 7 / a.n) (hW : a.W < 4 / a.n)
    (hQ : a.Q ≤ 2.05) (i : Fin n) : |f.q i| ≤ 1.79 := by
  rw [lt_div_iff₀ ha.pos] at hS hW
  have hs : a.S ≤ 0.055 := by
    linarith only [hS, mul_le_mul_of_nonneg_right ha.order ha.angle₀]
  have hω : |f.ω i| ≤ 2 * r₆.box.s := by
    norm_num [r₆]
    linarith only [h.omegaMax i, hs]
  have hh : |f.h i| ≤ r₆.t := by
    apply (h.midMax i).trans
    rw [div_le_iff₀ ha.pos]
    norm_num [r₆, Row.t]
    linarith only [mul_le_mul_of_nonneg_right (kappa_scale ha.order) ha.angle₀,
      mul_le_mul_of_nonneg_left hs ha.pos.le]
  have hp : |f.p i| ≤ 5.52 := by
    linarith only [h.transMax i, ha.first_le, hQ, hW]
  have h₁ := (h.slots i).profile (h.order_ge ha) valid₆ hω hh
  have h₂ := (h.slots i).radial_bounds (h.order_ge ha) valid₆ hω
  have h₃ := mul_le_mul hh hp (abs_nonneg _) valid₆.nonneg_t
  rw [← abs_mul] at h₃
  have h₄ := h₂.2.2
  norm_num [r₆, Row.t, Row.D] at h₁ h₃ h₄
  linarith only [h₁, h₃, h₄]

/-- Every ordered optimum with the matching and the word-model inequalities
has balanced crossings and lies in the small neighborhood of the chart. -/
theorem winning (hn : 128 ≤ 2 * m) (ho : BoundaryOrder z)
    (hz : Optimal z) (hg : Word.Gauge z) (hw : Word.Anti s) (hc : Word.Contacts s z)
    (ht : SignTest m) :
    Word.Balanced s ∧
      ∃ X v, Split (grid (center z)) X v m ∧
        aS (matchDirection z) < 7 / ((2 * m : ℕ) : ℝ) ∧
        √(V (edgeReal v)) < 4 / ((2 * m : ℕ) : ℝ) ∧
        (∀ i, |Tail.radial (grid (center z)) i| ≤ 1.79) ∧
        ((2 * m : ℕ) : ℝ) ^ 2 * mean (fun i => matchDirection z i ^ 2) ≤
          1.018 * Erdos1045.Spectral.energy (Tail.realList (grid (matchDirection z))) := by
  obtain ⟨τ, hθ, hτ⟩ := angle_data hn ho hz hg hc
  obtain ⟨X, v, hs⟩ := Tail.exists_split rfl (by omega) (center_period z)
  have hu := control hn ho hz hg
  have he := edge_budget hn hz.injective ho hz.1 (Cone.optimal_localized hn ho hz hg)
  have hf := field_data hn hc hz.1 hθ hs
  have hd := actual_edges hn hc hz.1 hθ.upper
  have hsc : ScoreData (state z s v) (data z s) := ⟨ht.best, rfl, rfl⟩
  have ha := hf.spectral hsc (by change (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ); exact_mod_cast hn)
    (aS₀ _) (sqrt_nonneg _) (sqrt_nonneg _) rfl ht.trial hw
  obtain ⟨hQ,hq⟩ := hd.bounds he hτ hθ.midpoint_le hf ha
  obtain ⟨hb,hS,hW⟩ := sign_of_arcs ht hf (forced hn s hs)
    (actual_chords hn hz hc hθ hu hs) ha.order ha.angle₀ ha.free₀ ha.radial₀
    rfl rfl rfl rfl hw hθ.cap (actual_cut hu hs) hQ hq
  exact ⟨hb, X, v, hs, hS, hW, hf.after_peak ha hS hW hQ, by
    rw [← aS_sq]
    exact hθ.angle_rms⟩

end Erdos1045.Frozen
