module

public import Diameter.SaturationSinePath
public import Diameter.SmallTransfer

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Set

def three (x y : ℝ) := 8 * sin x * sin y * cos (x+y)

theorem three_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : x+y < π/2) :
    0 < three x y := by
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have ht := sin_pos_of_pos_of_lt_pi hy (by linarith [pi_pos])
  have hc := cos_pos (show x+y ∈ Set.Ioo 0 (π/2) from ⟨add_pos hx hy,hh⟩)
  unfold three
  positivity

/-- The squared norm of a three-step chord, with alternating orientations. -/
theorem three_eq (a b c : ℝ) :
    ‖ray a - ray b + ray c‖^2 = 1 - three ((b-a)/2) ((c-b)/2) := by
  have he : ‖ray a - ray b + ray c‖^2 =
      ‖ray a‖^2 - ‖ray b‖^2 + ‖ray c‖^2 - 2 * planeDot (segment a b) (segment b c) := by
    simp only [segment,planeDot,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [he,norm_ray,norm_ray,norm_ray,dot_segment,three,
    show (b+c)/2-(a+b)/2=(b-a)/2+(c-b)/2 by ring]
  ring

theorem three_tangent {x y a b d r : ℝ} (hd : 0 < d) (he : d^2 = 1-three x y)
    (hz : 0 < three x y) (ha : 0 < three a b) (ha' : three a b < 1) (hr : 0 < r) :
    let u := three a b
    let R := radius r u
    log d ≤ log ((1-u)/R)/2 + cost r u u * (log (r/R) - log (three x y/u)) := by
  have h := tangent (s := ({()} : Finset Unit)) (t := fun _ => three x y)
    (u := fun _ => three a b) hd zero_lt_one (by simpa using he) (fun _ _ => hz)
    (fun _ _ => ha) (by simpa using ha') hr
  simpa using h

theorem three_log {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hh : x+y < π/2)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < π/2) :
    log (three x y / three a b) =
      (cos a / sin a) * (x-a) + (cos b / sin b) * (y-b) -
      (sin (a+b) / cos (a+b)) * ((x-a)+(y-b)) -
      B a x - B b y - C (a+b) (x+y) := by
  have h₁ := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have h₂ := sin_pos_of_pos_of_lt_pi hy (by linarith [pi_pos])
  have h₃ := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have h₄ := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  have h₅ := cos_pos (show x+y ∈ Ioo 0 (π/2) from ⟨add_pos hx hy,hh⟩)
  have h₆ := cos_pos (show a+b ∈ Ioo 0 (π/2) from ⟨add_pos ha hb,hab⟩)
  rw [log_div (three_pos hx hy hh).ne' (three_pos ha hb hab).ne']
  unfold three B C
  rw [log_div h₃.ne' h₁.ne',log_div h₄.ne' h₂.ne',log_div h₆.ne' h₅.ne']
  repeat rw [log_mul (by positivity) (by positivity)]
  ring

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem S_interval (d : Chart z) {a b : ℕ} (hab : a ≤ b) :
    d.S (Finset.Ico a b) = (d.t b-d.t a)/2 := by
  have h := sum_range_add_sum_Ico d.q hab
  rw [S,d.t_eq_sum a,d.t_eq_sum b,← h]
  ring

theorem three_chord (d : Chart z) {i j a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (he : d.site i - d.site j = d.u a - d.u b + d.u c ∨
      d.site j - d.site i = d.u a - d.u b + d.u c) :
    ‖d.site i - d.site j‖ ^ 2 =
      1 - three (d.S (Finset.Ico a b)) (d.S (Finset.Ico b c)) := by
  rw [d.S_interval hab,d.S_interval hbc]
  rcases he with he|he
  · rw [he]
    exact three_eq _ _ _
  · rw [norm_sub_rev,he]
    exact three_eq _ _ _

end Chart

end Erdos1045.Sine
