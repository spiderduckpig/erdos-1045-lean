module

public import Diameter.PerimeterPrice
import Diameter.BuildAfterSmallPoles

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set

/-- The first and second derivatives on an interval of interest. -/
structure Law (D : Set ℝ) (f d h : ℝ → ℝ) : Prop where
  domain : Convex ℝ D
  first : ∀ x ∈ D, HasDerivAt f (d x) x
  second : ∀ x ∈ D, HasDerivAt d (h x) x

def rem (f d : ℝ → ℝ) (a z : ℝ) := f z - f a - d a * (z-a)

namespace Law

variable {D E : Set ℝ} {f d h g e k : ℝ → ℝ} {a b z w : ℝ}

theorem sub (F : Law D f d h) (G : Law D g e k) :
    Law D (fun x => f x - g x) (fun x => d x - e x) (fun x => h x - k x) :=
  ⟨F.domain,fun x hx => (F.first x hx).sub (G.first x hx),
    fun x hx => (F.second x hx).sub (G.second x hx)⟩

theorem neg (F : Law D f d h) :
    Law D (fun x => -f x) (fun x => -d x) (fun x => -h x) :=
  ⟨F.domain,fun x hx => (F.first x hx).neg,fun x hx => (F.second x hx).neg⟩

theorem chord_mem (F : Law D f d h) (ha : a ∈ D) (hz : z ∈ D)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : a+(z-a)*t ∈ D := by
  have hm := F.domain ha hz (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simpa only [smul_eq_mul,show a+(z-a)*t = (1-t)*a+t*z by ring] using hm

/-- Compare two normalized remainders by applying the mean value theorem twice
to their difference on the same segment parameter. -/
theorem compare (F : Law D f d h) (G : Law E g e k)
    (ha : a ∈ D) (hz : z ∈ D) (hb : b ∈ E) (hw : w ∈ E)
    (u v : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, u*(z-a)^2*h (a+(z-a)*t) ≤ v*(w-b)^2*k (b+(w-b)*t)) :
    u * rem f d a z ≤ v * rem g e b w := by
  let x (t : ℝ) := a+(z-a)*t
  let y (t : ℝ) := b+(w-b)*t
  let r (t : ℝ) := v * rem g e b (y t) - u * rem f d a (x t)
  let s (t : ℝ) := v*(w-b)*(e (y t)-e b) - u*(z-a)*(d (x t)-d a)
  let q (t : ℝ) := v*(w-b)^2*k (y t) - u*(z-a)^2*h (x t)
  have dx (t : ℝ) : HasDerivAt x (z-a) t := by
    exact (((hasDerivAt_id' t).const_mul (z-a)).const_add a).congr_deriv (by ring)
  have dy (t : ℝ) : HasDerivAt y (w-b) t := by
    exact (((hasDerivAt_id' t).const_mul (w-b)).const_add b).congr_deriv (by ring)
  have dr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt r (s t) t := by
    have px := (F.first (x t) (F.chord_mem ha hz ht)).comp t (dx t)
    have py := (G.first (y t) (G.chord_mem hb hw ht)).comp t (dy t)
    refine ((((py.sub_const (g b)).sub (((dy t).sub_const b).const_mul (e b))).const_mul v).sub
      (((px.sub_const (f a)).sub (((dx t).sub_const a).const_mul (d a))).const_mul u)).congr_deriv ?_
    unfold s
    ring
  have ds (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt s (q t) t := by
    have px := (F.second (x t) (F.chord_mem ha hz ht)).comp t (dx t)
    have py := (G.second (y t) (G.chord_mem hb hw ht)).comp t (dy t)
    refine (((py.sub_const (e b)).const_mul (v*(w-b))).sub
      ((px.sub_const (d a)).const_mul (u*(z-a)))).congr_deriv ?_
    unfold q
    ring
  obtain ⟨t,ht,hr⟩ := Perimeter.mean_value zero_le_one dr
  obtain ⟨l,hl,hs⟩ := Perimeter.mean_value ht.1
    (fun l hl => ds l ⟨hl.1,hl.2.trans ht.2⟩)
  have hq : 0 ≤ q l := sub_nonneg.mpr (hf l ⟨hl.1,hl.2.trans ht.2⟩)
  have hs' : 0 ≤ s t - s 0 := hs.symm ▸ mul_nonneg hq (sub_nonneg.mpr ht.1)
  have h₀ : s 0 = 0 := by simp [s,x,y]
  rw [h₀,sub_zero] at hs'
  have hr' : 0 ≤ r 1 - r 0 := hr.symm ▸ mul_nonneg hs' (sub_nonneg.mpr zero_le_one)
  have hx : x 1 = z := by unfold x; ring
  have hy : y 1 = w := by unfold y; ring
  unfold r at hr'
  rw [hx,hy] at hr'
  simpa [rem,x,y,sub_nonneg] using hr'

theorem quadratic (p : ℝ) :
    Law univ (fun x => p*x^2) (fun x => 2*p*x) (fun _ => 2*p) := by
  refine ⟨convex_univ,fun x _ => ?_,fun x _ => ?_⟩
  · exact (((hasDerivAt_id' x).pow 2).const_mul p).congr_deriv (by ring)
  · exact ((hasDerivAt_id' x).const_mul (2*p)).congr_deriv (by ring)

theorem upper (F : Law D f d h) (ha : a ∈ D) (hz : z ∈ D) (p : ℝ)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, h (a+(z-a)*t) ≤ 2*p) :
    rem f d a z ≤ p*(z-a)^2 := by
  have hr := F.compare (quadratic p) ha hz (mem_univ a) (mem_univ z) 1 1
    fun t ht => mul_le_mul_of_nonneg_left (hk t ht) (by positivity)
  simp only [one_mul,rem] at *
  linarith

theorem lower (F : Law D f d h) (ha : a ∈ D) (hz : z ∈ D) (p : ℝ)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, 2*p ≤ h (a+(z-a)*t)) :
    p*(z-a)^2 ≤ rem f d a z := by
  have hr := (quadratic p).compare F (mem_univ a) (mem_univ z) ha hz 1 1
    fun t ht => mul_le_mul_of_nonneg_left (hk t ht) (by positivity)
  simp only [one_mul,rem] at *
  linarith

theorem increasing (F : Law D f d h) (ha : a ∈ D) (hz : z ∈ D) (hb : b ∈ D)
    (hzb : z ≤ b) (hab : b ≠ a) (hm : MonotoneOn h D) :
    rem f d a z ≤ rem f d a b / (b-a)^2 * (z-a)^2 := by
  have hr := F.compare F ha hz ha hb ((b-a)^2) ((z-a)^2) fun t ht => by
    have hc := hm (F.chord_mem ha hz ht) (F.chord_mem ha hb ht)
      (add_le_add_right (mul_le_mul_of_nonneg_right (show z-a ≤ b-a by linarith) ht.1) a)
    rw [mul_comm ((b-a)^2) ((z-a)^2)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))]
  linarith

theorem decreasing (F : Law D f d h) (ha : a ∈ D) (hz : z ∈ D) (hb : b ∈ D)
    (hzb : z ≤ b) (hab : b ≠ a) (hm : AntitoneOn h D) :
    rem f d a b / (b-a)^2 * (z-a)^2 ≤ rem f d a z := by
  have hr := F.neg.increasing ha hz hb hzb hab
    (fun _ hu _ hv huv => neg_le_neg (hm hu hv huv))
  unfold rem at *
  simp only [neg_mul,sub_neg_eq_add] at hr
  rw [show -f b + f a + d a * (b-a) = -(f b - f a - d a * (b-a)) by ring,
    neg_div,neg_mul] at hr
  linarith

end Law

end Erdos1045.Sine
