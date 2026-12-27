module

public import Diameter.FiltersMoves
import Diameter.BuildAfterSecantTicks16

@[expose] public section

namespace Erdos1045.Filters

/-- Bit x of the mask stands for the half-word with code x. -/
def allMask (m : ℕ) : ℕ := 2 ^ (2 ^ m) - 1

theorem allMask_bit (m x : ℕ) : (allMask m).testBit x = decide (x < 2 ^ m) :=
  Nat.testBit_two_pow_sub_one _ _

/-- The bit plane for a given slot, in increasing order of half-words. -/
def plane (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if i = m then allMask m <<< 2 ^ m
    else let t := plane i m; t ||| (t <<< 2 ^ m)

theorem high_bit {m x : ℕ} (lo : 2 ^ m ≤ x) (hi : x < 2 ^ m * 2) :
    x.testBit m = true := by
  have hd : x / 2 ^ m = 1 := by
    have h₁ : 1 ≤ x / 2 ^ m :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
    have h₂ : x / 2 ^ m < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm])
    omega
  simp [Nat.testBit_eq_decide_div_mod_eq, hd]

theorem other_bits {m i x : ℕ} (lo : 2 ^ m ≤ x) (hi : x < 2 ^ m * 2) (hne : i ≠ m) :
    (x - 2 ^ m).testBit i = x.testBit i := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hr : x % 2 ^ m = x - 2 ^ m := by
      rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (by omega)]
    rw [← hr, Nat.testBit_mod_two_pow]
    simp [h]
  · have h' : x < 2 ^ (m + 1) := by rwa [pow_succ]
    rw [bit_above (x := x - 2 ^ m) (m := m) (by omega) h.le,
      bit_above h' h]

theorem plane_bit (i m x : ℕ) :
    (plane i m).testBit x = (decide (x < 2 ^ m) && x.testBit i) := by
  induction m generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [plane, h]
    · simp [plane, show ¬x < 1 by omega]
  | succ m ih =>
    rw [plane, pow_succ]
    by_cases hi : i = m
    · subst i
      rw [ite_eq_left rfl, Nat.testBit_shiftLeft, allMask_bit]
      by_cases hx : x < 2 ^ m
      · simp [Nat.testBit_lt_two_pow hx, not_le.mpr hx]
      · by_cases h : x < 2 ^ m * 2
        · simp [high_bit (le_of_not_gt hx) h, h, le_of_not_gt hx,
            show x - 2 ^ m < 2 ^ m by omega]
        · simp [h, show ¬ x - 2 ^ m < 2 ^ m by omega]
    · rw [ite_eq_right hi]
      simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, ih]
      by_cases hx : x < 2 ^ m
      · simp [hx, not_le.mpr hx, show x < 2 ^ m * 2 by omega]
      · by_cases h : x < 2 ^ m * 2
        · simp [hx, h, le_of_not_gt hx, show x - 2 ^ m < 2 ^ m by omega,
            other_bits (le_of_not_gt hx) h hi]
        · simp [h, hx, show ¬ x - 2 ^ m < 2 ^ m by omega]

/-- The i-th bit of each transformed word occupies a separate plane. -/
def Represents (m x y : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ i < m, (p i).testBit x = y.testBit i

def columns (m i : ℕ) := plane i m

theorem columns_represents {m x : ℕ} (hx : x < 2 ^ m) :
    Represents m x x (columns m) := by
  intro i _
  simp [columns, plane_bit, hx]

def nextPlane (m : ℕ) (p : ℕ → ℕ) (i : ℕ) :=
  if i = m - 1 then allMask m ^^^ p 0 else p (i + 1)

def reflect (m : ℕ) (p : ℕ → ℕ) (i : ℕ) := p (m - 1 - i)

theorem Represents.nextPlane {m x y : ℕ} {p : ℕ → ℕ} (h : Represents m x y p)
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    Represents m x (turn m y) (Filters.nextPlane m p) := by
  intro i hi
  rw [Filters.nextPlane, bit_turn]
  by_cases he : i = m - 1
  · have ha : i + 1 = m := by omega
    rw [ite_eq_left he, Nat.testBit_xor, allMask_bit, h 0 (by omega), ha,
      Nat.testBit_lt_two_pow hy]
    cases y.testBit 0 <;> simp [he, hx]
  · simp [he, h (i + 1) (by omega)]

theorem Represents.reflect {m x y : ℕ} {p : ℕ → ℕ} (h : Represents m x y p) :
    Represents m x (mirror m y) (Filters.reflect m p) := by
  intro i hi
  rw [Filters.reflect, h _ (by omega), bit_mirror, ite_eq_left hi]

/-- A parallel strict comparison of the low k bits with the transformed word. -/
def larger (m : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let a := columns m k
    let b := p k
    (a &&& (allMask m ^^^ b)) |||
      ((allMask m ^^^ (a ^^^ b)) &&& larger m p k)

theorem lt_of_larger {m x y : ℕ} {p : ℕ → ℕ} (h : Represents m x y p)
    (hx : x < 2 ^ m) (k : ℕ) (hk : k ≤ m) (eq : ∀ i, k ≤ i → y.testBit i = x.testBit i)
    (hg : (larger m p k).testBit x = true) : y < x := by
  induction k with
  | zero => simp [larger] at hg
  | succ k ih =>
    have hk' : k < m := hk
    simp only [larger, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor,
      columns_represents hx k hk', allMask_bit, decide_eq_true hx, h k hk',
      Bool.or_eq_true, Bool.and_eq_true] at hg
    rcases hg with ⟨hxk, hyk⟩ | ⟨hek, hlt⟩
    · exact Nat.lt_of_testBit k (by cases e : y.testBit k <;> simp_all) hxk
        (fun j hj => eq j hj)
    · refine ih (by omega) ?_ hlt
      intro i hi
      rcases hi.eq_or_lt with rfl | hi'
      · cases e : x.testBit k <;> cases f : y.testBit k <;> simp_all
      · exact eq i hi'

/-- Compare every word to k consecutive rotated windows. -/
def sweep (m : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, p => larger m p m ||| sweep m k (nextPlane m p)

theorem sweep_sound {m x : ℕ} (hm : 0 < m) (hx : x < 2 ^ m) (k : ℕ)
    {p : ℕ → ℕ} {y : ℕ} (rep : Represents m x y p) (orb : Orbit m x y)
    (h : (sweep m k p).testBit x = true) : ∃ z < x, Orbit m x z := by
  induction k generalizing p y with
  | zero => simp [sweep] at h
  | succ k ih =>
    have hy := orb.bound hm hx
    rw [sweep, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with hg | h'
    · exact ⟨y, lt_of_larger rep hx m le_rfl
        (fun _ hi => (bit_above hy hi).trans (bit_above hx hi).symm) hg, orb⟩
    · exact ih (rep.nextPlane hx hy) orb.turn h'

/-- Bit x is set only with a witness strictly decreasing x in its orbit. -/
def nonminimal (m : ℕ) :=
  sweep m (2 * m - 1) (nextPlane m (columns m)) |||
  sweep m (2 * m) (reflect m (columns m))

theorem nonminimal_sound {m x : ℕ} (hm : 0 < m) (hx : x < 2 ^ m)
    (h : (nonminimal m).testBit x = true) : ∃ z < x, Orbit m x z := by
  rw [nonminimal, Nat.testBit_lor, Bool.or_eq_true] at h
  have c := columns_represents hx
  rcases h with h | h
  · exact sweep_sound hm hx _ (c.nextPlane hx hx) (.turn .refl) h
  · exact sweep_sound hm hx _ c.reflect (.mirror .refl) h

def support : List ℕ → ℕ
  | [] => 0
  | r :: rs => 2 ^ r ||| support rs

theorem mem_of_support {rs : List ℕ} {x : ℕ} (h : (support rs).testBit x = true) :
    x ∈ rs := by
  induction rs with
  | nil => simp [support] at h
  | cons r rs ih =>
    by_cases hr : x = r
    · exact List.mem_cons.mpr (.inl hr)
    · rw [support, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm hr),
        Bool.false_or] at h
      exact List.mem_cons.mpr (.inr (ih h))

/-- One integer identity can certify the orbit coverage of all half-words. -/
theorem cover_of_masks {m : ℕ} (hm : 0 < m) {rs : List ℕ}
    (check : (nonminimal m ||| support rs) = allMask m)
    (x : ℕ) (hx : x < 2 ^ m) : Covered m rs x := by
  refine cover_of_descent (keep := fun _ => True) ?_ x hx trivial
  intro y hy _
  have hb := congrArg (fun t : ℕ => t.testBit y) check
  change (nonminimal m ||| support rs).testBit y = (allMask m).testBit y at hb
  rw [Nat.testBit_lor, allMask_bit, decide_eq_true hy, Bool.or_eq_true] at hb
  rcases hb with h | h
  · obtain ⟨z, hz, h'⟩ := nonminimal_sound hm hy h
    exact .inr ⟨z, hz, h', trivial⟩
  · exact .inl ⟨y, mem_of_support h, .refl⟩

end Erdos1045.Filters
