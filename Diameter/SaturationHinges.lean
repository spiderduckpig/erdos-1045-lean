module

public import Diameter.Convex
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
import Diameter.BuildAfterSaturationMotions

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n : ℕ} {p : Fin n → ℂ}

/-- A height function induced by an affine functional on the plane. -/
def Plane (p : Fin n → ℂ) (x : Fin n → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ i, x i = a + b * (p i).re + c * (p i).im

theorem Plane.add {x y : Fin n → ℝ} (hx : Plane p x) (hy : Plane p y) : Plane p (x + y) := by
  obtain ⟨a,b,c,hx⟩ := hx
  obtain ⟨d,e,f,hy⟩ := hy
  refine ⟨a+d, b+e, c+f, fun i => ?_⟩
  rw [Pi.add_apply, hx, hy]
  ring

theorem Plane.smul {x : Fin n → ℝ} (hx : Plane p x) (t : ℝ) : Plane p (t • x) := by
  obtain ⟨a,b,c,hx⟩ := hx
  refine ⟨t*a, t*b, t*c, fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hx]
  ring

/-- The signed height is positive on the open index interval between the endpoints. -/
def chordHeight (p : Fin n → ℂ) (a b : Fin n) (i : Fin n) : ℝ :=
  orient (p a) (p i) (p b)

theorem chord_plane (p : Fin n → ℂ) (a b : Fin n) : Plane p (chordHeight p a b) := by
  refine ⟨(p a).im * (p b).re - (p a).re * (p b).im, (p b).im - (p a).im,
    (p a).re - (p b).re, fun i => ?_⟩
  simp only [chordHeight, orient, planeDet, Complex.sub_re, Complex.sub_im]
  ring

theorem chord_left (p : Fin n → ℂ) (a b : Fin n) : chordHeight p a b a = 0 := by
  simp [chordHeight, orient, planeDet]

theorem chord_right (p : Fin n → ℂ) (a b : Fin n) : chordHeight p a b b = 0 := by
  simp [chordHeight, orient, planeDet, mul_comm]

theorem chord_pos (ho : BoundaryOrder p) {a b i : Fin n} (hai : a < i) (hib : i < b) :
    0 < chordHeight p a b i := ho hai hib

theorem chord_neg (ho : BoundaryOrder p) {a b i : Fin n} (hab : a < b)
    (hi : i < a ∨ b < i) : chordHeight p a b i < 0 := by
  rw [chordHeight, orient_swap, neg_lt_zero]
  rcases hi with h | h
  · exact ho.of_cyclic (Or.inr (Or.inr ⟨h,hab⟩))
  · exact ho hab h

/-- Opposite choices of side differ by a plane. -/
def posHinge (p : Fin n → ℂ) (a b : Fin n) (i : Fin n) : ℝ :=
  max (chordHeight p a b i) 0

def negHinge (p : Fin n → ℂ) (a b : Fin n) (i : Fin n) : ℝ :=
  max (-chordHeight p a b i) 0

theorem hinge_diff (p : Fin n → ℂ) (a b : Fin n) :
    posHinge p a b - negHinge p a b = chordHeight p a b := by
  funext i
  simp only [Pi.sub_apply, posHinge, negHinge]
  rcases le_total (chordHeight p a b i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

theorem posHinge_pos (ho : BoundaryOrder p) {a b : Fin n} (hab : a < b) (i : Fin n) :
    0 < posHinge p a b i ↔ a < i ∧ i < b := by
  simp only [posHinge, lt_max_iff, lt_self_iff_false, or_false]
  constructor
  · intro h
    rcases lt_trichotomy i a with h' | rfl | h'
    · exact ((chord_neg ho hab (.inl h')).not_ge h.le).elim
    · simp [chord_left] at h
    rcases lt_trichotomy i b with h'' | rfl | h''
    · exact ⟨h',h''⟩
    · simp [chord_right] at h
    · exact ((chord_neg ho hab (.inr h'')).not_ge h.le).elim
  · exact fun h => chord_pos ho h.1 h.2

theorem negHinge_pos (ho : BoundaryOrder p) {a b : Fin n} (hab : a < b) (i : Fin n) :
    0 < negHinge p a b i ↔ i < a ∨ b < i := by
  simp only [negHinge, lt_max_iff, lt_self_iff_false, or_false, neg_pos]
  constructor
  · intro h
    rcases lt_trichotomy i a with h' | rfl | h'
    · exact .inl h'
    · simp [chord_left] at h
    rcases lt_trichotomy i b with h'' | rfl | h''
    · exact ((chord_pos ho h' h'').not_ge h.le).elim
    · simp [chord_right] at h
    · exact .inr h''
  · exact chord_neg ho hab

/-- A minimum ratio over a nonempty positive support. -/
theorem scale_to_zero (x y : Fin n → ℝ) (hy : ∃ i, 0 < y i) :
    ∃ c : ℝ, (∀ i, 0 < y i → c * y i ≤ x i) ∧ ∃ i, 0 < y i ∧ c * y i = x i := by
  obtain ⟨j,hj⟩ := hy
  let s := univ.filter (fun i => 0 < y i)
  have hmem (i : Fin n) : i ∈ s ↔ 0 < y i := by simp [s]
  obtain ⟨i,hi,h⟩ := s.exists_min_image (fun k => x k / y k) ⟨j,(hmem _).mpr hj⟩
  have hp := (hmem i).mp hi
  exact ⟨x i / y i, fun k hk => (le_div_iff₀ hk).mp (h k ((hmem _).mpr hk)),
    i, hp, div_mul_cancel₀ _ hp.ne'⟩

/-- Tilt a plane through the first and last lifted vertices until one further
vertex lies on it, leaving every height on or above the plane. -/
theorem normalize_heights (ho : BoundaryOrder p) (hn : 3 ≤ n) (x : Fin n → ℝ) :
    ∃ (u : Fin n → ℝ) (l c r : Fin n), Plane p u ∧ (∀ i, l ≤ i ∧ i ≤ r) ∧
      l < c ∧ c < r ∧ (∀ i, u i ≤ x i) ∧ u l = x l ∧ u c = x c ∧ u r = x r := by
  let l : Fin n := ⟨0,by omega⟩
  let r : Fin n := ⟨n-1,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hlj : l < j := by simp [l,j,Fin.lt_def]
  have hjr : j < r := by simp only [r,j,Fin.lt_def]; omega
  have hlr := hlj.trans hjr
  have hends (i : Fin n) : l ≤ i ∧ i ≤ r := by simp only [l,r,Fin.le_def]; omega
  have hne : p r ≠ p l := by
    intro he
    have hh := ho hlj hjr
    simp [he, orient, planeDet] at hh
  let d := p r - p l
  let v := fun i => x l + (x r - x l) * ((p i - p l) / d).re
  have hv : Plane p v := by
    refine ⟨x l - (x r - x l) * (p l / d).re,
      (x r - x l) * d.re / Complex.normSq d,
      (x r - x l) * d.im / Complex.normSq d, fun i => ?_⟩
    simp only [v, Complex.div_re, Complex.sub_re, Complex.sub_im]
    ring
  have hvl : v l = x l := by simp [v]
  have hvr : v r = x r := by simp [v, d, div_self (sub_ne_zero.mpr hne)]
  obtain ⟨t, ht, c, hc, htc⟩ := scale_to_zero (x - v) (chordHeight p l r)
    ⟨j, chord_pos ho hlj hjr⟩
  have hcl : l < c := (hends c).1.lt_of_ne (by intro he; rw [← he, chord_left] at hc; exact lt_irrefl _ hc)
  have hcr : c < r := (hends c).2.lt_of_ne (by intro he; rw [he, chord_right] at hc; exact lt_irrefl _ hc)
  let u := v + t • chordHeight p l r
  have hul : u l = x l := by simp [u, hvl, chord_left]
  have hur : u r = x r := by simp [u, hvr, chord_right]
  refine ⟨u,l,c,r,hv.add ((chord_plane _ _ _).smul t),hends,hcl,hcr,?_,hul,?_,hur⟩
  · intro i
    rcases (hends i).1.eq_or_lt with h | h
    · rw [← h]; exact hul.le
    rcases (hends i).2.eq_or_lt with h' | h'
    · rw [h']; exact hur.le
    have hh := ht i (chord_pos ho h h')
    change v i + t * chordHeight p l r i ≤ x i
    exact add_le_of_le_sub_left (by simpa only [Pi.sub_apply] using hh)
  · change v c + t * chordHeight p l r c = x c
    rw [htc, Pi.sub_apply]
    ring

end Erdos1045.Saturation
