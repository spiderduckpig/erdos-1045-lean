module

public import Diameter.PerimeterPoly

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform


/-- Polynomial profile for the local supersolution, in the variable x = k/n. -/
def profile (x : ℝ) : ℝ :=
  0.056110 - 0.050711*(4*x) + 0.016451*(4*x)^2 - 0.043367*(4*x)^3 +
  0.024822*(4*x)^4 - 0.063410*(4*x)^5 + 0.060131*(4*x)^6

def curvature (x : ℝ) : ℝ :=
  12*0.056110 - 6*0.050711*(4*x) + 2*0.016451*(4*x)^2 -
  2*0.063410*(4*x)^5 + 6*0.060131*(4*x)^6

def corr (x : ℝ) : ℝ := 1 + 0.6579*x^2

def sineSq (x : ℝ) : ℝ := (3.14159 * sineLower x)^2

def numer (x : ℝ) : ℝ :=
  12 * (profile x * sineSq x + x * (1 + 1.5*x^2*sineSq x))

def denom (x : ℝ) : ℝ := 3.14159 * corr x * sineSq x

def amplitude (x : ℝ) : ℝ := numer x / (Real.pi * corr x * sineSq x)

def majorant (x y : ℝ) : ℝ :=
  0.08417 - 0.8545*x + (0.57775 + 0.75*x)*y + 1.201 * max 0 (y - 0.202)

set_option maxHeartbeats 1500000 in
theorem profile_pos {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 65/256) :
    0 ≤ profile x := by
  let p : List ℤ :=
    [1085325243817229487884216565760, -59868981678200644607934464, 1185419479517952475136, -190730083047047168, 6663104888832, -1038909440, 60131]
  have hp : passes p 0 16640 [8320, 12480, 14560, 15600, 15860, 16120, 16250, 16380, 16445, 16510] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 65536 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (65536 * x) p = 19342813113834066795298816000000 * (profile x) := by
    simp only [p, horner, profile]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem profile_upper {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/4) :
    0 ≤ 0.057 - profile x := by
  let p : List ℤ :=
    [890, 50711, -16451, 43367, -24822, 63410, -60131]
  have hp : passes p 0 1 [] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 4 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (4 * x) p = 1000000 * (0.057 - profile x) := by
    simp only [p, horner, profile]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem floor_gap {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/4) :
    0 ≤ 0.215*denom x - numer x := by
  let p : List ℤ :=
    [449721402480023896378572800000000, 32276249296300375076241408000000000, -9011753765414859125091645521920000, 3020907839982459373611909120000000, -3483187668991268941020785593548800, 4780992844237303245887058739200000, -2196105759534385583117427462161408, -253135072093932851748495360000000, 118837960365844923037770121089344, 5165498178647989799978726400000, -2439330607479241333071496930473, -48480084109110365488022400000, 22953289601234412967008000000, 178106370116465746032000000, -84448148095514917005600000]
  have hp : passes p 0 2 [1] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 8 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (8 * x) p = 21474836480000000000000000000000000 * (0.215*denom x - numer x) := by
    simp only [p, horner, numer, denom, profile, corr, sineSq, sineLower]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

set_option maxHeartbeats 1500000 in
theorem force_gap {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1/4) :
    0 ≤ corr x * (curvature x + 39.47*x^2*profile x) * sineSq x - numer x := by
  let p : List ℤ :=
    [0, 1475614463898122075452853222409997815644160000000000, 486406980623613844257389939208602098996346880000000, 744160837618981600607455587907344572157526016000000, -298963508814430877000252512435748716744697446400000, 37744234657541570279824052432291006233895239680000, -1148430989565216124363385826831917738098688000000, -79196352851028352549985974119881211677927014400, 4056147101143476393871902711247322941929553920, 41313294669393656621933449181850026626777088, -2329556439504760728853139637246834851708928, -7792970437552757603548717872957305651200, 465573116051928527740629132416825425920, 12721948925159434038339056121675776, -4346933109737471349525767823622144, 167925369845450150181271305261056, -9636747675922074373312624355840, -15416479533693708269971506720, 913704789111079060855599147]
  have hp : passes p 0 16 [2, 4, 6, 8, 10, 12, 13, 14, 15] = true := by
    unfold p
    decide +kernel
  have hh := horner_nonneg (x := 64 * x) (by linarith)
    (by norm_num; linarith) (by norm_num; linarith) hp
  have he : horner (64 * x) p = 7922816251426433759354395033600000000000000000000000000 * (corr x * (curvature x + 39.47*x^2*profile x) * sineSq x - numer x) := by
    simp only [p, horner, numer, curvature, profile, corr, sineSq, sineLower]
    push_cast
    ring
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Erdos1045.Perimeter.Uniform
