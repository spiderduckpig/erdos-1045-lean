module

public import Diameter.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Set.Finite.Lemmas
import Diameter.BuildAfterProjectionBalancedPacked

@[expose] public section

namespace Erdos1045.Filters

/-- A half-word uses the least significant bit for slot zero, and a set bit for a
negative sign. The second half is obtained by reversing every sign. -/
def sign (m x i : ℕ) : Bool :=
  if i < m then !(x.testBit i) else x.testBit (i - m)

/-- The orientation-preserving generator reads the next window of the sign list. -/
def turn (m x : ℕ) : ℕ :=
  (x >>> 1) ^^^ (if x.testBit 0 then 0 else 2 ^ (m - 1))

/-- Reflection about the midpoint of the half-word. -/
def mirror : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, x => Nat.bit (x.testBit m) (mirror m x)

/-- Witness of equivalence using only forward rotations and reflections. -/
inductive Orbit (m x : ℕ) : ℕ → Prop
  | refl : Orbit m x x
  | turn {y} (h : Orbit m x y) : Orbit m x (Filters.turn m y)
  | mirror {y} (h : Orbit m x y) : Orbit m x (Filters.mirror m y)

theorem Orbit.trans {m x y z : ℕ} (h : Orbit m x y) (g : Orbit m y z) :
    Orbit m x z := by
  induction g with
  | refl => exact h
  | turn _ ih => exact ih.turn
  | mirror _ ih => exact ih.mirror

/-- Positive forward distance strictly smaller than n/24, where n = 2m. -/
def Short (m i j : ℕ) : Prop :=
  (i < j ∧ 12 * (j - i) < m) ∨ (j < i ∧ 12 * (m + j - i) < m)

/-- A single slot flip or a simultaneous flip of two nearby slots. In the full
word their antipodes change at the same time. -/
inductive Flip (m x : ℕ) : ℕ → Prop
  | one (i : ℕ) (hi : i < m) : Flip m x (x ^^^ 2 ^ i)
  | two (i j : ℕ) (hi : i < m) (hj : j < m) (h : Short m i j) :
      Flip m x ((x ^^^ 2 ^ i) ^^^ 2 ^ j)

theorem Flip.symm {m x y : ℕ} (h : Flip m x y) : Flip m y x := by
  cases h with
  | one i hi =>
    simpa only [Nat.xor_xor_cancel_right] using
      Flip.one (x := x ^^^ 2 ^ i) i hi
  | two i j hi hj hij =>
    have hc (a b c : ℕ) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
      rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm b c]
    have h := Flip.two (x := (x ^^^ 2 ^ i) ^^^ 2 ^ j) i j hi hj hij
    rwa [hc (x ^^^ 2 ^ i), Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_right] at h

/-- The cutoff applies to the scaled loss n²(B − V). Orders at most 32
have no energy restriction. -/
def cutoff (n : ℕ) : ℕ :=
  if n ≤ 32 then 0 else if n = 34 then 70 else if n = 36 then 55
  else if n ≤ 40 then 48 else if n ≤ 46 then 43 else 52

def Covered (m : ℕ) (reps : List ℕ) (x : ℕ) : Prop :=
  ∃ r ∈ reps, Orbit m x r

theorem Covered.of_orbit {m x y : ℕ} {reps : List ℕ}
    (h : Orbit m x y) (hc : Covered m reps y) : Covered m reps x := by
  obtain ⟨r, hr, g⟩ := hc
  exact ⟨r, hr, h.trans g⟩

/-- A finite improving system can be certified by checking the reverse
boundary at the listed representatives. The loss may have ties. -/
theorem cover_of_improvement {m : ℕ} {reps : List ℕ} {loss : ℕ → ℝ} {L : ℝ}
    (transport : ∀ ⦃x y r⦄, x < 2 ^ m → Flip m y x → Orbit m y r →
      ∃ s, Flip m r s ∧ Orbit m x s ∧ loss s = loss x)
    (improve : ∀ x < 2 ^ m, loss x < L → Covered m reps x ∨
      ∃ y < 2 ^ m, Flip m x y ∧ loss y < loss x)
    (closed : ∀ r ∈ reps, ∀ s, Flip m r s → loss s < L → Covered m reps s)
    (x : ℕ) (hx : x < 2 ^ m) (hL : loss x < L) : Covered m reps x := by
  classical
  by_contra hbad
  let S := (Finset.range (2 ^ m)).filter fun t => loss t < L ∧ ¬ Covered m reps t
  have hmem (t : ℕ) : t ∈ S ↔ t < 2 ^ m ∧ loss t < L ∧ ¬ Covered m reps t := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image loss ⟨x, (hmem x).mpr ⟨hx, hL, hbad⟩⟩
  obtain ⟨ha', haL, hna⟩ := (hmem a).mp ha
  rcases improve a ha' haL with h | ⟨b, hb, hab, hlt⟩
  · exact hna h
  have hbC : Covered m reps b := by
    by_contra hnb
    exact (not_le.mpr hlt) (hmin b ((hmem b).mpr ⟨hb, hlt.trans haL, hnb⟩))
  obtain ⟨r, hr, horb⟩ := hbC
  obtain ⟨s, hrs, has, heq⟩ := transport ha' hab.symm horb
  exact hna ((closed r hr s hrs (heq.trans_lt haL)).of_orbit has)

/-- For exhaustive small orders one may discard a word as soon as any strictly
smaller member of its orbit has been exhibited. -/
theorem cover_of_descent {m : ℕ} {reps : List ℕ} {keep : ℕ → Prop}
    (step : ∀ x < 2 ^ m, keep x → Covered m reps x ∨
      ∃ y < x, Orbit m x y ∧ keep y)
    (x : ℕ) (hx : x < 2 ^ m) (hk : keep x) : Covered m reps x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases step x hx hk with h | ⟨y, hy, hxy, hyk⟩
    · exact h
    exact (ih y hy (hy.trans hx) hyk).of_orbit hxy

end Erdos1045.Filters
