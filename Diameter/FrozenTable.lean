module

public import Diameter.FrozenChain
import Diameter.BuildAfterIntervalNodesE

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

def r₀ : Row := ⟨⟨2.3, 3.5, 2.05, 0, false⟩, true, false, 2.05, 8.3, 12.0315, 0.60, 1.27, 12⟩
def r₁ : Row := ⟨⟨0.82, 0.58, 1.57, 0.22, false⟩, false, false, 1.8104, 7.268, 7.6113, 0.60, 1.27, 12⟩
def r₂ : Row := ⟨⟨0.4, 0.3, 1.16, 0.245, false⟩, false, false, 1.6347, 4.4758, 3.8305, 0.61, 1.29, 16⟩
def r₃ : Row := ⟨⟨0.2, 0.14, 0.82, 0.253, false⟩, false, true, 1.5878, 3.2438, 2.5893, 0.77, 1.23, 20⟩
def r₄ : Row := ⟨⟨0.11, 0.07, 0.703, 0.255, true⟩, false, true, 1.5768, 2.819, 2.2104, 0.885, 1.115, 40⟩
def r₅ : Row := ⟨⟨0.08, 0.05, 0.231, 0.255, true⟩, false, true, 1.5733, 2.0742, 1.4651, 0.93, 1.07, 55⟩
def r₆ : Row := ⟨⟨0.055, 0.032, 0.231, 0.255, true⟩, false, true, 1.5722, 2.0154, 1.4226, 0.955, 1.045, 65⟩

open Row

theorem valid₀ : r₀.Valid := by
  constructor <;> norm_num [r₀, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem link₀ : r₀.Link r₁.box 0 := by
  norm_num [Link, top, det, r₀, r₁, A, B, P, Q, R, corr, ell, kap, x, t, diff, a₁, a₂,
    a₃, p₂, peak, D, sec]

theorem test₀ : r₀.Test (128 * r₁.box.s) (128 * r₁.box.w) 0 := by
  norm_num [Test, top, det, coord, r₀, r₁, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

theorem valid₁ : r₁.Valid := by
  constructor <;> norm_num [r₁, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem link₁ : r₁.Link r₂.box 0 := by
  norm_num [Link, top, det, r₁, r₂, A, B, P, Q, R, corr, ell, kap, x, t, diff, a₁, a₂,
    a₃, p₂, peak, D, sec]

theorem test₁ : r₁.Test (128 * r₂.box.s) (128 * r₂.box.w) 0 := by
  norm_num [Test, top, det, coord, r₁, r₂, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

theorem valid₂ : r₂.Valid := by
  constructor <;> norm_num [r₂, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem link₂ : r₂.Link r₃.box 0 := by
  norm_num [Link, top, det, r₂, r₃, A, B, P, Q, R, corr, ell, kap, x, t, diff, a₁, a₂,
    a₃, p₂, peak, D, sec]

theorem test₂ : r₂.Test (128 * r₃.box.s) (128 * r₃.box.w) 0 := by
  norm_num [Test, top, det, coord, r₂, r₃, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

theorem valid₃ : r₃.Valid := by
  constructor <;> norm_num [r₃, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem link₃ : r₃.Link r₄.box 50 := by
  norm_num [Link, top, det, r₃, r₄, A, B, P, Q, R, corr, ell, kap, x, t, diff, a₁, a₂,
    a₃, p₂, peak, D, sec]

theorem test₃ : r₃.Test (128 * r₄.box.s) (128 * r₄.box.w) 50 := by
  norm_num [Test, top, det, coord, r₃, r₄, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

theorem valid₄ : r₄.Valid := by
  constructor <;> norm_num [r₄, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem link₄ : r₄.Link r₅.box 27 := by
  norm_num [Link, top, det, r₄, r₅, A, B, P, Q, R, corr, ell, kap, x, t, diff, a₁, a₂,
    a₃, p₂, peak, D, sec]

theorem test₄ : r₄.Test (128 * r₅.box.s) (128 * r₅.box.w) 27 := by
  norm_num [Test, top, det, coord, r₄, r₅, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

theorem valid₅ : r₅.Valid := by
  constructor <;> norm_num [r₅, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem link₅ : r₅.Link r₆.box 13 := by
  norm_num [Link, top, det, r₅, r₆, A, B, P, Q, R, corr, ell, kap, x, t, diff, a₁, a₂,
    a₃, p₂, peak, D, sec]

theorem test₅ : r₅.Test (128 * r₆.box.s) (128 * r₆.box.w) 13 := by
  norm_num [Test, top, det, coord, r₅, r₆, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

theorem valid₆ : r₆.Valid := by
  constructor <;> norm_num [r₆, t, sec, D, x, amp, ampSq, size, massV, massP, Sector, Disk,
    rad, ell, kap, corr]

theorem test₆ : r₆.Test 7 4 11.4 := by
  norm_num [Test, top, det, coord, r₆, alpha, A', B', C', P', Q', R', A, B, P, Q, R,
    G, theta, mix, slope, a₁, a₂, a₃, p₂, peak, corr, ell, kap, x, t, sec, D]

/-- Seven comparisons suffice, using the threshold 27 only once. -/
theorem bootstrap {a : State} (ha : Inputs a) (hs : a.S ≤ 2.3) (hw : a.W ≤ 3.5)
    (hp : a.P ≤ 2.05) (hv : 0 ≤ a.V) :
    a.n * a.S < 7 ∧ a.n * a.W < 4 ∧ a.d < 11.4 := by
  have h₀ : Ready a r₀ := ⟨⟨hs, hw, hp, hv, by simp [r₀]⟩, by simp [r₀]⟩
  have h₁ : Ready a r₁ := ready_next (advance ha valid₀ h₀ test₀ link₀)
  have h₂ : Ready a r₂ := ready_next (advance ha valid₁ h₁ test₁ link₁)
  have h₃ : Ready a r₃ := ready_next (advance ha valid₂ h₂ test₂ link₂)
  have h₄ : Ready a r₄ := ready_next (advance ha valid₃ h₃ test₃ link₃)
  have h₅ : Ready a r₅ := ready_next (advance ha valid₄ h₄ test₄ link₄)
  have h₆ : Ready a r₆ := ready_next (advance ha valid₅ h₅ test₅ link₅)
  obtain ⟨hy, hz, hd⟩ := test_sound ha valid₆ h₆ test₆
  exact ⟨hy, hz, hd rfl⟩

theorem balanced {a : State} (ha : Inputs a) (hs : a.S ≤ 2.3) (hw : a.W ≤ 3.5)
    (hp : a.P ≤ 2.05) (hv : 0 ≤ a.V) {good : Prop} (gap : ¬good → 11.4 ≤ a.d) :
    good ∧ a.S < 7 / a.n ∧ a.W < 4 / a.n := by
  obtain ⟨h₁, h₂, h₃⟩ := bootstrap ha hs hw hp hv
  have hn : 0 < a.n := by linarith only [ha.order]
  exact ⟨Classical.byContradiction fun h => h₃.not_ge (gap h),
    (lt_div_iff₀ hn).mpr (by rwa [mul_comm]), (lt_div_iff₀ hn).mpr (by rwa [mul_comm])⟩

end Erdos1045.Frozen
