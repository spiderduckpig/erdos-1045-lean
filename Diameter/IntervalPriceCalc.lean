module

public import Diameter.Defs
public import Diameter.IntervalPlainBounds
public import Diameter.GraphConstantsData

@[expose] public section

namespace Erdos1045.Cone.Plain

open Finset Real Perimeter

/-- Controlled rational upper bound for the balanced score. -/
def scoreCap (n : ℕ) : ℚ :=
  if n = 16 then 23651/100000 else if n = 22 then 241/1000 else
  GridTrial.target n + (299369/1000000) / (n : ℚ)^2

def multiplierSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => multiplierSum f k + f (k+1)

theorem multiplierSum_eq (f : ℕ → ℤ) (m : ℕ) :
    (multiplierSum f m : ℝ) = ∑ k ∈ Icc 1 m, (f k : ℝ) := by
  induction m with
  | zero => simp [multiplierSum]
  | succ m ih =>
    rw [multiplierSum, Int.cast_add, ih, sum_Icc_succ_top (by omega)]

def boxD (D C : ℚ) (a : ℕ × ℕ × ℕ) : ℚ :=
  ((a.2.2 : ℚ) / 10^13) * (2 * D * C) /
    (4 * ((a.2.1 : ℚ) / 1000) * ((a.1 : ℚ) / 1000))

def boxCost (B : ℚ) (a : ℕ × ℕ × ℕ) : ℚ := ((a.2.2 : ℚ) / 10^13) * B

noncomputable def boxReal (a : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  ((a.1 : ℝ)/1000, (a.2.1 : ℝ)/1000, (a.2.2 : ℝ)/10^13)

theorem boxD_eq (l : List (ℕ × ℕ × ℕ)) (D C : ℚ) :
    ((l.map (boxD D C)).sum : ℝ) =
    ((l.map boxReal).map (fun a ↦ a.2.2 * (2*(D:ℝ)*C) / (4*a.2.1*a.1))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Rat.cast_add, ih, List.map_cons,
      List.map_cons, List.sum_cons]
    simp only [boxD, boxReal, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_mul, Rat.cast_natCast]

theorem boxCost_le (l : List (ℕ × ℕ × ℕ)) {B : ℝ} {b : ℚ} (hb : B ≤ (b : ℝ)) :
    ((l.map boxReal).map (fun a ↦ a.2.2 * B)).sum ≤ ((l.map (boxCost b)).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Rat.cast_add]
    apply add_le_add _ ih
    simp only [boxCost, boxReal, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_mul, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

def qC (n : ℕ) : ℚ := (constant1Ticks n : ℚ) / 10^24

def qD (w : DualInput) (n : ℕ) (D : ℚ) (b : Bool) : ℚ :=
  -((w.edge : ℚ)/10^13) + ((w.log : ℚ)/10^13) * ((n:ℚ)-1) / n -
  ((w.mean : ℚ)/10^13) * D / (n:ℚ)^2 - ((w.far : ℚ)/10^13) -
  (162/100) * ((w.proj : ℚ)/10^13) -
  ((multiplierSum (fun k => w.radial k) (n/2) : ℚ)/10^13) * (2 * D / (n:ℚ)^2) -
  (w.boxes.map (boxD D (qC n))).sum - (if b then 0 else 2)

def qZ (w : DualInput) (n : ℕ) : ℚ :=
  ((w.mean : ℚ)/10^13) + (81/100) * ((w.proj : ℚ)/10^13) -
  ((multiplierSum w.xiX (n/2) : ℚ)/10^13)

theorem qC_eq (n : ℕ) : (qC n : ℝ) = constants1 n := by
  rw [constants1_eq, qC, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

theorem qD_eq (w : DualInput) (n : ℕ) (D : ℚ) (b : Bool) :
    (qD w n D b : ℝ) = w.real.d n D (constants1 n) b := by
  rw [qD, Rat.cast_sub, Rat.cast_sub, boxD_eq, qC_eq]
  have hb : (((if b then 0 else 2) : ℚ) : ℝ) = if b then 0 else 2 := by
    cases b <;> norm_num
  rw [hb]
  simp only [Dual.d, DualInput.real, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_neg,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_one, Rat.cast_pow, Rat.cast_intCast,
    multiplierSum_eq, Int.cast_natCast, layers, ← sum_div,
    show (1.62 : ℝ) = 162/100 by norm_num]
  rfl

theorem qZ_eq (w : DualInput) (n : ℕ) : (qZ w n : ℝ) = w.real.zeta n := by
  simp only [qZ, Dual.zeta, DualInput.real, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast,
    multiplierSum_eq, layers, ← sum_div, show (0.81 : ℝ) = 81/100 by norm_num]

def halfCos (n : ℕ) : QI := ((GridAngle.stepBox n).scale (1/2)).cos 16

def secCap (n : ℕ) : ℚ := (((halfCos n)⁻¹).round (10^18)).hi

theorem sec_le (n : ℕ) (h : (halfCos n).Away) :
    (cos (π / (2*n)))⁻¹ ≤ (secCap n : ℝ) := by
  have hc := ((GridAngle.step_holds n).scale (1/2)).cos 16
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    show (1 : ℝ) / 2 * (π / n) = π / (2*n) by ring] at hc
  exact ((hc.inv h).round (10^18) (by decide)).2

def qTotal (w : DualInput) (n : ℕ) : ℚ :=
  ((w.edge : ℚ)/10^13) * (n:ℚ)^2 * (secCap n - 1) / 2 -
  ((w.log : ℚ)/10^13) * ((mu0 n : ℚ)/1000000) / 2 +
  (w.boxes.map (boxCost (scoreCap n))).sum

theorem total_le (w : DualInput) (n : ℕ) (h : (halfCos n).Away)
    {B : ℝ} (hb : B ≤ (scoreCap n : ℝ)) :
    w.real.total n ((mu0 n : ℝ)/1000000) B ≤ (qTotal w n : ℝ) := by
  rw [Dual.total, qTotal, Rat.cast_add]
  refine add_le_add ?_ (boxCost_le w.boxes hb)
  simp only [DualInput.real, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_sub, Rat.cast_one]
  exact sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (sec_le n h) le_rfl) (by positivity)) (by norm_num)) le_rfl

def testPrices (n j : ℕ) (b : Bool) : Prop :=
  0 ≤ qD (input n j b) n ((prev n j false : ℚ) / 10000) b ∧
  0 ≤ qZ (input n j b) n ∧ qTotal (input n j b) n ≤ (target n j b : ℚ) / 10000

instance (n j : ℕ) (b : Bool) : Decidable (testPrices n j b) := by
  unfold testPrices
  infer_instance

def tests (n : ℕ) : Prop :=
  (halfCos n).Away ∧
  QI.allN (fun j ↦ decide (testPrices n j false ∧ testPrices n j true)) (stages n) = true

instance (n : ℕ) : Decidable (tests n) := by unfold tests; infer_instance

variable {n j : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem all_prices (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) : tests n := by
  obtain ⟨m,rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m <;> decide +kernel

theorem prices_of_le (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hj : j < stages n) (b : Bool) {B : ℝ} (hb : B ≤ (scoreCap n : ℝ)) :
    let w := (input n j b).real
    0 ≤ w.d n ((prev n j false : ℝ)/10000) (constants1 n) b ∧
    0 ≤ w.zeta n ∧ w.total n ((mu0 n : ℝ)/1000000) B ≤ (target n j b : ℝ)/10000 := by
  obtain ⟨h, hs⟩ := all_prices he hl hu
  obtain ⟨hf, ht⟩ := of_decide_eq_true (QI.allN_iff.mp hs j hj)
  have hv : testPrices n j b := by
    cases b
    · exact hf
    · exact ht
  obtain ⟨hd, hz, hT⟩ := hv
  have hd' := (Rat.cast_nonneg (K := ℝ)).mpr hd
  have hz' := (Rat.cast_nonneg (K := ℝ)).mpr hz
  have ht' := (total_le _ n h hb).trans (Rat.cast_le.mpr hT)
  rw [qD_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hd'
  rw [qZ_eq] at hz'
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at ht'
  exact ⟨hd', hz', ht'⟩

end Erdos1045.Cone.Plain
