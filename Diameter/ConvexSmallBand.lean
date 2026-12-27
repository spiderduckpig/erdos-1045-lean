module

public import Diameter.ConvexSmallCheck
public import Diameter.FourierSine
import Diameter.BuildGroup0190

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps.Band

open Spectral.Grid Real

def Holds (a : Band) (x : ℝ) : Prop := (a.lo : ℝ) ≤ sc*x ∧ sc*x ≤ (a.hi : ℝ)

variable {a b : Band} {x y : ℝ}

theorem Holds.nonneg (h : a.Holds x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h.1) sc_pos

theorem Holds.pos (h : a.Holds x) (ha : 0 < a.lo) : 0 < x :=
  pos_of_mul_pos_right ((Nat.cast_pos.mpr ha).trans_le h.1) sc_pos.le

theorem Holds.cmp (h : a.Holds x) (g : b.Holds y) (hc : a.hi ≤ b.lo) : x ≤ y :=
  (mul_le_mul_iff_right₀ sc_pos).mp (h.2.trans ((Nat.cast_le.mpr hc).trans g.1))

theorem Holds.lt (h : a.Holds x) (g : b.Holds y) (hc : a.hi < b.lo) : x < y :=
  (mul_lt_mul_iff_right₀ sc_pos).mp (h.2.trans_lt ((Nat.cast_lt.mpr hc).trans_le g.1))

theorem holds_nat (j : ℕ) : (nat j).Holds j := by simp [Holds, nat]

theorem holds_tick (j : ℕ) : (tick j).Holds (j / (sc : ℝ)) := by
  simp [Holds, tick, mul_div_cancel₀ _ sc_pos.ne']

theorem holds_frac (j n : ℕ) (hn : 0 < n) : (frac j n).Holds (j / (n : ℝ)) := by
  have h := div_bounds (sc*j) n hn
  simp only [Nat.cast_mul] at h
  simp only [Holds, frac, Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
  exact ⟨h.1,h.2.le⟩

theorem Holds.add (h : a.Holds x) (g : b.Holds y) : (a+b).Holds (x+y) := by
  change ((a.lo+b.lo : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi+b.hi : ℕ) : ℝ)
  rw [mul_add, Nat.cast_add, Nat.cast_add]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem Holds.mul (h : a.Holds x) (g : b.Holds y) : (a*b).Holds (x*y) := by
  have hl := (div_bounds (a.lo*b.lo) sc (by decide)).1
  have hu := (div_bounds (a.hi*b.hi) sc (by decide)).2.le
  rw [Nat.cast_mul] at hl hu
  change ((a.lo*b.lo/sc : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi*b.hi/sc+1 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨hl.trans ((div_le_iff₀ sc_pos).mpr ?_), le_trans ((le_div_iff₀ sc_pos).mpr ?_) hu⟩
  · exact (mul_le_mul h.1 g.1 (Nat.cast_nonneg _) (mul_nonneg sc_pos.le h.nonneg)).trans_eq (by ring)
  · rw [show sc * (x*y) * sc = (sc*x) * (sc*y) by ring]
    exact mul_le_mul h.2 g.2 (mul_nonneg sc_pos.le g.nonneg) (Nat.cast_nonneg _)

theorem Holds.div (h : a.Holds x) (g : b.Holds y) (hb : 0 < b.lo) :
    (a/b).Holds (x/y) := by
  have hy := g.pos hb
  have hy' : 0 < (b.hi : ℝ) := (mul_pos sc_pos hy).trans_le g.2
  have hl := (div_bounds (a.lo*sc) b.hi (Nat.cast_pos.mp hy')).1
  have hu := (div_bounds (a.hi*sc) b.lo hb).2.le
  rw [Nat.cast_mul] at hl hu
  change ((a.lo*sc/b.hi : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi*sc/b.lo+1 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨hl.trans ?_, le_trans ?_ hu⟩
  · rw [div_le_iff₀ hy', ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hy]
    rw [mul_assoc]
    exact mul_le_mul h.1 g.2 (mul_nonneg sc_pos.le hy.le) (mul_nonneg sc_pos.le h.nonneg)
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb : 0 < (b.lo : ℝ)), ← mul_div_assoc,
      div_mul_eq_mul_div, div_le_iff₀ hy, mul_assoc (a.hi : ℝ)]
    exact mul_le_mul h.2 g.1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem cast_minus (i j : ℕ) :
    ((i-j : ℕ) : ℝ) = max ((i : ℝ)-j) 0 := by
  rcases le_total j i with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem Holds.clip (h : a.Holds x) (g : b.Holds y) : (a-b).Holds (max (x-y) 0) := by
  change ((a.lo-b.hi : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi-b.lo : ℕ) : ℝ)
  rw [cast_minus, cast_minus, mul_max_of_nonneg _ _ sc_pos.le, mul_zero, mul_sub]
  exact ⟨max_le_max (sub_le_sub h.1 g.2) le_rfl, max_le_max (sub_le_sub h.2 g.1) le_rfl⟩

theorem Holds.sub (h : a.Holds x) (g : b.Holds y) (hp : 0 ≤ x-y) : (a-b).Holds (x-y) := by
  simpa only [max_eq_left hp] using h.clip g

theorem Holds.join (h : a.Holds x) (g : b.Holds y) : (a.join b).Holds (max x y) := by
  simp only [Holds, Band.join, Nat.cast_max, mul_max_of_nonneg _ _ sc_pos.le]
  exact ⟨max_le_max h.1 g.1, max_le_max h.2 g.2⟩

theorem Holds.root (h : a.Holds x) : a.root.Holds √x := by
  have hh := mul_le_mul_of_nonneg_left h.2 sc_pos.le
  rw [← mul_assoc, ← sq, ← Nat.cast_mul] at hh
  refine ⟨by change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]; positivity, ?_⟩
  rw [← Real.sqrt_sq sc_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  exact (Real.sqrt_le_sqrt hh).trans (by
    apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    exact_mod_cast (Nat.lt_succ_sqrt' (sc*a.hi)).le)

end Erdos1045.Cone.SmallCaps.Band

