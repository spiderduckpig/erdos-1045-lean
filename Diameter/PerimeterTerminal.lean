module

public import Diameter.PerimeterProfile

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

set_option maxHeartbeats 1500000 in
theorem boundary0 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/256) :
    0 ≤ profile ((1 - 0*x)/4) * (1 - 0*x + 4*x)^3 - profile ((1 - 0*x + 4*x)/4) * (1 - 0*x)^3 := by
  let p : List ℤ :=
    [0, 5330054414336, -5084654075904, -163686645760, -2497482752, -19032064, -60131, 0, 0, 0]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 68719476736000000 * (profile ((1 - 0*x)/4) * (1 - 0*x + 4*x)^3 - profile ((1 - 0*x + 4*x)/4) * (1 - 0*x)^3) := by
    simp only [p, horner, profile]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem boundary1 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/256) :
    0 ≤ profile ((1 - 1*x)/4) * (1 - 1*x + 4*x)^3 - profile ((1 - 1*x + 4*x)/4) * (1 - 1*x)^3 := by
  let p : List ℤ :=
    [0, 91569637581894214221824, -43676845934961563271168, -449968149569468366848, -1017582618343899136, 26379306879942656, 162035023216640, -441007865856, -4201583616, 11364759]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 1180591620717411303424000000 * (profile ((1 - 1*x)/4) * (1 - 1*x + 4*x)^3 - profile ((1 - 1*x + 4*x)/4) * (1 - 1*x)^3) := by
    simp only [p, horner, profile]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem boundary2 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/256) :
    0 ≤ profile ((1 - 2*x)/4) * (1 - 2*x + 4*x)^3 - profile ((1 - 2*x + 4*x)/4) * (1 - 2*x)^3 := by
  let p : List ℤ :=
    [0, 357693896804274274304, 0, 1318024170633691136, 0, -10292083818496, 0, -1671135232, 0, 60131]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 4611686018427387904000000 * (profile ((1 - 2*x)/4) * (1 - 2*x + 4*x)^3 - profile ((1 - 2*x + 4*x)/4) * (1 - 2*x)^3) := by
    simp only [p, horner, profile]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem boundary3 {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/256) :
    0 ≤ profile ((1 - 3*x)/4) * (1 - 3*x + 4*x)^3 - profile ((1 - 3*x + 4*x)/4) * (1 - 3*x)^3 := by
  let p : List ℤ :=
    [0, 91569637581894214221824, 43676845934961563271168, -449968149569468366848, 1017582618343899136, 26379306879942656, -162035023216640, -441007865856, 4201583616, 11364759]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 256 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (256 * x) p = 1180591620717411303424000000 * (profile ((1 - 3*x)/4) * (1 - 3*x + 4*x)^3 - profile ((1 - 3*x + 4*x)/4) * (1 - 3*x)^3) := by
    simp only [p, horner, profile]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Erdos1045.Perimeter.Uniform
