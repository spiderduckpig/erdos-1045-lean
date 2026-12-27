module

public import Diameter.WordAction
public import Diameter.FiltersWord
import Diameter.BuildAfterProjectionPenalty

/-!
# From orbit representatives to balanced geometry

The finite word tables place a balanced orbit first. Its representative
has a middle run of length `m / 3`, which need not equal the middle run
in the canonical, palindromic half-word.
-/

@[expose] public section

namespace Erdos1045.Word

open Filters

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem Balanced.shift (hs : Balanced s) (t : Fin (2 * m)) :
    Balanced (fun i => s (i + t)) := by
  obtain ⟨a, b, c, hl, u, hu⟩ := hs
  refine ⟨a, b, c, hl, u - t, fun i => ?_⟩
  change s (i + (u - t) + t) = _
  rw [add_assoc, sub_add_cancel, hu]

theorem balanced_shift_iff (s : Fin (2 * m) → Bool) (t : Fin (2 * m)) :
    Balanced (fun i => s (i + t)) ↔ Balanced s := by
  refine ⟨fun h => ?_, fun h => h.shift t⟩
  simpa only [add_assoc, neg_add_cancel, add_zero] using h.shift (-t)

theorem Balanced.mirror (hs : Balanced s) : Balanced (Word.mirror s) := by
  obtain ⟨t, ht⟩ := hs.to_canonical
  obtain ⟨_, _, _, hl, _⟩ := hs
  apply (Balanced.iff_canonical hl.min_half).mpr
  refine ⟨-t, fun i => ?_⟩
  rw [Word.mirror, show -(i + -t) - 1 = -i - 1 + t by abel, ht, canonical_reflect]

theorem mirror_twice (s : Fin (2 * m) → Bool) : Word.mirror (Word.mirror s) = s := by
  funext i
  rw [Word.mirror, Word.mirror, show -(-i - 1) - 1 = i by abel, Bool.not_not]

theorem balanced_mirror_iff (s : Fin (2 * m) → Bool) :
    Balanced (Word.mirror s) ↔ Balanced s := by
  refine ⟨fun h => ?_, Balanced.mirror⟩
  simpa only [mirror_twice] using h.mirror

theorem word_mirror_eq (x : ℕ) :
    word m (Filters.mirror m x) = Word.mirror (word m x) := by
  funext i
  rw [word_mirror, Word.mirror, rev_slot]

theorem balanced_orbit_iff {x y : ℕ} (hx : x < 2 ^ m) (g : Orbit m x y) :
    Balanced (word m y) ↔ Balanced (word m x) := by
  induction g with
  | refl => rfl
  | turn h ih => rw [word_turn (h.bound (NeZero.pos m) hx), balanced_shift_iff, ih]
  | mirror _ ih => rw [word_mirror_eq, balanced_mirror_iff, ih]

/-- An orbit step is implemented by a permutation of the original
configuration and an isometry, preserving the centered positive gauge. -/
theorem Realization.orbit {x y : ℕ} (h : Realization (word m x) z)
    (hx : x < 2 ^ m) (g : Orbit m x y) :
    ∃ (e : Equiv.Perm (Fin (2 * m))) (w : Fin (2 * m) → ℂ),
      Realization (word m y) w ∧ SameDistances (z ∘ e) w := by
  induction g with
  | refl => exact ⟨Equiv.refl _, z, h, fun _ _ => rfl⟩
  | turn g ih =>
    obtain ⟨e, w, hw, hd⟩ := ih
    rw [word_turn (g.bound (NeZero.pos m) hx)]
    exact ⟨(Equiv.addRight 1).trans e, _, hw.rotate 1,
      (hd.reindex _).trans (rotate_distances w 1)⟩
  | mirror _ ih =>
    obtain ⟨e, w, hw, hd⟩ := ih
    rw [word_mirror_eq]
    exact ⟨(Equiv.neg _).trans e, _, hw.reflect, (hd.reindex _).trans (reflect_distances w)⟩

/-- Code of the first entry of the representative lists. -/
def firstCode (m : ℕ) : ℕ := (2 ^ (m / 3) - 1) <<< width m

theorem word_firstCode (m : ℕ) [NeZero m] :
    word m (firstCode m) = triple m (width m) (m / 3) := by
  refine (anti_word m _).ext (anti_triple m _ _) ?_
  intro i hi
  rw [word_low hi, firstCode, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    sign_flip_iff, triple_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem firstCode_balanced (hm : 3 ≤ m) : Balanced (word m (firstCode m)) := by
  rw [word_firstCode]
  refine ⟨width m, m / 3, m - width m - m / 3, ?_, 0, fun i => by rw [add_zero]⟩
  unfold Lengths width
  omega

/-- A comparison has ruled out all optimal realizations of this code. -/
def Excluded (m r : ℕ) [NeZero m] : Prop :=
  ∀ z, Realization (word m r) z → ¬ Optimal z

theorem excluded_of_log {r : ℕ} {t : ℝ} (hlo : t ≤ Real.log (M (2 * m)))
    (hu : ∀ z, Optimal z → Realization (word m r) z → Real.log (Δ z) < t) : Excluded m r := by
  intro w hw ho
  have he := hu w ho hw
  rw [ho.2] at he
  exact he.not_ge hlo

theorem Realization.balanced_of_coverage (h : Realization s z) (hm : 3 ≤ m) (ho : Optimal z)
    {rs : List ℕ} (hcov : ∀ x < 2 ^ m, word m x = s → Covered m rs x)
    (hex : ∀ r ∈ rs, r ≠ firstCode m → Excluded m r) : Balanced s := by
  obtain ⟨x, hx, rfl⟩ := word_surjective h.anti
  obtain ⟨r, hr, g⟩ := hcov x hx rfl
  apply (balanced_orbit_iff hx g).mp
  by_cases he : r = firstCode m
  · exact he.symm ▸ firstCode_balanced hm
  obtain ⟨e, w, hw, hd⟩ := h.orbit hx g
  exact (hex r hr he w hw (hd.optimal (ho.comp_perm e))).elim

theorem Realization.balanced_of_tail (h : Realization s z) (hm : 3 ≤ m) (ho : Optimal z)
    {rs : List ℕ} (hhead : rs.head? = some (firstCode m))
    (hcov : ∀ x < 2 ^ m, word m x = s → Covered m rs x)
    (hex : ∀ r ∈ rs.tail, Excluded m r) : Balanced s := by
  apply h.balanced_of_coverage hm ho hcov
  intro r hr hne
  cases rs with
  | nil => contradiction
  | cons a rs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.mem_cons, hhead, hne, false_or] at hr
    exact hex r hr

end Erdos1045.Word
