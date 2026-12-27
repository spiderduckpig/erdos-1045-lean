module

public import Diameter.Word
import Diameter.BuildAfterSaturationSinePivot

/-!
# Classification of balanced antiperiodic triples

Starting the word after a run and a half-turn cyclically permutes the
three lengths. Every balanced triple therefore admits a cyclic shift
to the palindromic half-word, without using a reflection.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m a b c : ℕ}

/-- The canonical lengths are positive and differ by at most one. -/
theorem canonical_lengths (hm : 3 ≤ m) :
    Lengths m (width m) (m - 2 * width m) (width m) := by
  unfold Lengths width
  omega

theorem Lengths.classify (h : Lengths m a b c) :
    (a = width m ∧ b = m - 2 * width m ∧ c = width m) ∨
    (b = width m ∧ c = m - 2 * width m ∧ a = width m) ∨
    (c = width m ∧ a = m - 2 * width m ∧ b = width m) := by
  unfold Lengths at h
  unfold width
  have hpair : a = c ∨ a = b ∨ b = c := by omega
  rcases hpair with hac | hab | hbc
  · left; omega
  · right; left; omega
  · right; right; omega

theorem Lengths.rotate (h : Lengths m a b c) : Lengths m b c a := by
  unfold Lengths at *
  omega

theorem Lengths.min_half (h : Lengths m a b c) : 3 ≤ m := by
  unfold Lengths at h
  omega

theorem sign_eq_iff {x y : Bool} : x = y ↔ (x = true ↔ y = true) := by
  cases x <;> cases y <;> decide

theorem sign_flip_iff {x y : Bool} : (!x) = y ↔ (x = true ↔ ¬ y = true) := by
  cases x <;> cases y <;> decide

theorem triple_true (i : Fin (2 * m)) :
    triple m a b i = true ↔
      (i.val < m ∧ (i.val < a ∨ a + b ≤ i.val)) ∨
      (m + a ≤ i.val ∧ i.val < m + a + b) := by
  unfold triple extend run
  split <;> simp <;> omega

theorem canonical_true (i : Fin (2 * m)) :
    canonical m i = true ↔
      i.val < width m ∨ (m - width m ≤ i.val ∧ i.val < m) ∨
      (m + width m ≤ i.val ∧ i.val < 2 * m - width m) := by
  unfold canonical
  rw [triple_true]
  unfold width
  omega

variable [NeZero m] {s u : Fin (2 * m) → Bool}

theorem Anti.shift (h : Anti s) (t : Fin (2 * m)) :
    Anti (fun i => s (i + t)) := by
  intro i
  change s (i + half m + t) = !(s (i + t))
  rw [add_right_comm, h (i + t)]

theorem Anti.ext (hs : Anti s) (hu : Anti u)
    (h : ∀ i : Fin (2 * m), i.val < m → s i = u i) : s = u := by
  funext i
  by_cases hi : i.val < m
  · exact h i hi
  have hj : (i + half m).val < m := by rw [val_add_half, ite_eq_right hi]; omega
  have he := h (i + half m) hj
  rw [hs i, hu i] at he
  simpa using he

theorem Runs.of_half (hs : Anti s) (t : Fin (2 * m))
    (h : ∀ i : Fin (2 * m), i.val < m → s (i + t) = run a b i.val) :
    Runs s a b := by
  refine ⟨t, congrFun (Anti.ext (hs.shift t) (anti_triple m a b) ?_)⟩
  intro i hi
  simp only [triple, extend, ite_eq_left hi, h i hi]

theorem Runs.of_neg_half (hs : Anti s) (t : Fin (2 * m))
    (h : ∀ i : Fin (2 * m), i.val < m → s (i + t) = !(run a b i.val)) :
    Runs s a b := by
  apply Runs.of_half hs (t + half m)
  intro i hi
  rw [← add_assoc, hs (i + t), h i hi, Bool.not_not]

theorem Runs.anti (h : Runs s a b) : Anti s := by
  obtain ⟨t, ht⟩ := h
  intro i
  calc
    s (i + half m) = s (i - t + half m + t) := by congr 1; abel
    _ = !(s (i - t + t)) := by rw [ht, ht, anti_triple m a b (i - t)]
    _ = !(s i) := by rw [sub_add_cancel]

/-- A cyclic permutation of the lengths amounts to a change of origin. -/
theorem Runs.rotate (h : Runs s a b) (hs : a + b + c = m) : Runs s b c := by
  have hm := NeZero.ne m
  let j : Fin (2 * m) := ⟨a, by omega⟩
  have hj : j.val = a := rfl
  obtain ⟨t, ht⟩ := h
  refine ⟨j + half m + t, fun i => ?_⟩
  rw [← add_assoc, ← add_assoc, ht, anti_triple m a b (i + j),
      sign_flip_iff, triple_true, triple_true, Fin.val_add_eq_ite, hj]
  split <;> omega

theorem Balanced.anti (h : Balanced s) : Anti s := by
  obtain ⟨_, _, _, _, hr⟩ := h
  exact hr.anti

theorem Balanced.to_canonical (h : Balanced s) :
    ∃ t : Fin (2 * m), ∀ i, s (i + t) = canonical m i := by
  obtain ⟨a, b, c, hl, hr⟩ := h
  have hs : a + b + c = m := hl.2.2.2.1
  have hr' := hr.rotate hs
  have hr'' := hr'.rotate (show b + c + a = m by omega)
  rcases hl.classify with ⟨ha, hb, _⟩ | ⟨hb, hc, _⟩ | ⟨hc, ha, _⟩
  · rw [ha, hb] at hr
    exact hr
  · rw [hb, hc] at hr'
    exact hr'
  · rw [hc, ha] at hr''
    exact hr''

theorem Balanced.iff_canonical (hm : 3 ≤ m) :
    Balanced s ↔ ∃ t : Fin (2 * m), ∀ i, s (i + t) = canonical m i :=
  ⟨Balanced.to_canonical, fun ht => ⟨_, _, _, canonical_lengths hm, ht⟩⟩

theorem balanced_canonical (hm : 3 ≤ m) : Balanced (canonical m) := by
  apply (Balanced.iff_canonical hm).mpr
  exact ⟨0, fun i => by rw [add_zero]⟩

theorem rev_slot {n : ℕ} [NeZero n] (i : Fin n) : i.rev = -i - 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [← Fin.last_sub, ← neg_neg (Fin.last n), Fin.neg_last]
    abel

/-- Reflection of the labels negates the sign at the reversed slot. -/
theorem canonical_reflect (i : Fin (2 * m)) :
    (!(canonical m (-i - 1))) = canonical m i := by
  rw [← rev_slot, sign_flip_iff, canonical_true, canonical_true, Fin.val_rev]
  unfold width
  omega

omit [NeZero m] in
/-- For equal lengths a third of a turn preserves the word. -/
theorem canonical_third (hm : 3 ∣ m) (t : Fin (2 * m)) (ht : t.val = 2 * m / 3)
    (i : Fin (2 * m)) : canonical m (i + t) = canonical m i := by
  obtain ⟨k, hk⟩ := hm
  rw [sign_eq_iff, canonical_true, canonical_true, Fin.val_add_eq_ite, ht]
  unfold width
  split <;> omega

end Erdos1045.Word
