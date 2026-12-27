module

public import Diameter.WordContacts
public import Mathlib.Data.Fintype.Card
import Diameter.BuildGroup0049

/-!
# A cycle with three pendant edges

Number the cycle from zero to `h-1`, then number the three leaves
`h,h+1,h+2`. In this order the successor is addition of one on the
cycle and sends each leaf to its attachment. The construction works
for arbitrary positive three-run lengths, even before balancing.
-/

@[expose] public section

namespace Erdos1045.Word

/-- Successors on a cycle of length `h` with leaves attached at `0,p,q`. -/
def cycleNext (h p q k : ℕ) : ℕ :=
  if k + 1 < h then k + 1 else if k ≤ h then 0 else if k = h + 1 then p else q

/-- An explicit vertex permutation that describes all diameter pairs.
The paths between successive attachments have lengths `p,q,r`. -/
def ThreeLeaf {n : ℕ} (z : Fin n → ℂ) (p q r : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧ 0 < r ∧ p + q + r + 3 = n ∧
  ∃ e : Equiv.Perm (Fin n), ∀ i j,
    ‖z (e i) - z (e j)‖ = 2 ↔
      cycleNext (p + q + r) p (p + q) i.val = j.val ∨
      cycleNext (p + q + r) p (p + q) j.val = i.val

/-- Number of a boundary vertex in cycle order. The omitted labels
are `0`, `m+a`, `a+b`, which form the last three entries. -/
def cycleIndex (m a b i : ℕ) : ℕ :=
  if i = 0 then 2 * m - 3
  else if i < a + b then 2 * i - 1
  else if i = a + b then 2 * m - 1
  else if i < m then 2 * i - 3
  else if i < m + a then 2 * (i - m)
  else if i = m + a then 2 * m - 2
  else 2 * (i - m) - 2

variable {m a b c : ℕ}

theorem cycleIndex_lt (ha : 0 < a) (hb : 0 < b) (hab : a + b < m)
    {i : ℕ} (hi : i < 2 * m) : cycleIndex m a b i < 2 * m := by
  unfold cycleIndex
  split_ifs <;> omega

theorem cycleIndex_inj (ha : 0 < a) (hb : 0 < b) (hab : a + b < m)
    {i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m)
    (h : cycleIndex m a b i = cycleIndex m a b j) : i = j := by
  unfold cycleIndex at h
  split_ifs at h <;> omega

/-- Permutation from boundary labels to cycle labels. -/
noncomputable def cyclePerm (ha : 0 < a) (hb : 0 < b) (hab : a + b < m) :
    Equiv.Perm (Fin (2 * m)) :=
  Equiv.ofBijective
    (fun i => (⟨cycleIndex m a b i.val, cycleIndex_lt ha hb hab i.isLt⟩ : Fin (2 * m)))
    (Finite.injective_iff_bijective.mp fun i j h => Fin.ext
      (cycleIndex_inj ha hb hab i.isLt j.isLt (congrArg Fin.val h)))

variable [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem val_succ (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    (succ s i).val =
      if s i then (if i.val < m then i.val + m else i.val - m)
      else if i.val < m then (if i.val + 1 = m then 0 else i.val + m + 1)
      else i.val - m + 1 := by
  have hm := NeZero.ne m
  unfold succ
  split
  · exact val_add_half i
  · rw [Fin.val_add_eq_ite, val_add_half, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
    split_ifs <;> omega

theorem cycleIndex_succ (ha : 0 < a) (hb : 0 < b) (hab : a + b < m)
    (i : Fin (2 * m)) :
    cycleIndex m a b (succ (triple m a b) i).val =
    cycleNext (2 * m - 3) (2 * a - 1) (2 * (a + b) - 2) (cycleIndex m a b i.val) := by
  rw [val_succ]
  simp only [triple_true]
  unfold cycleIndex
  repeat' (split <;> try omega)
  all_goals unfold cycleNext
  all_goals split_ifs <;> omega

theorem Contacts.threeLeaf_triple (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = m) (h : Contacts (triple m a b) z) :
    ThreeLeaf z (2 * a - 1) (2 * b - 1) (2 * c - 1) := by
  have hab : a + b < m := by omega
  let e := cyclePerm ha hb hab
  have he (i : Fin (2 * m)) : (e i).val = cycleIndex m a b i.val := rfl
  have hstep (i j : Fin (2 * m)) :
      succ (triple m a b) i = j ↔
        cycleNext (2 * m - 3) (2 * a - 1) (2 * (a + b) - 2) (e i).val = (e j).val := by
    rw [← e.injective.eq_iff, Fin.ext_iff, he, cycleIndex_succ ha hb hab, he i]
  refine ⟨by omega, by omega, by omega, by omega, e.symm, fun i j => ?_⟩
  rw [h, adj_iff_succ (anti_triple m a b), hstep, hstep, e.apply_symm_apply,
    e.apply_symm_apply, show 2 * a - 1 + (2 * b - 1) + (2 * c - 1) = 2 * m - 3 by omega,
    show 2 * a - 1 + (2 * b - 1) = 2 * (a + b) - 2 by omega]

theorem ThreeLeaf.reindex {n : ℕ} {w : Fin n → ℂ} {p q r : ℕ} (e : Equiv.Perm (Fin n))
    (h : ThreeLeaf (w ∘ e) p q r) : ThreeLeaf w p q r := by
  obtain ⟨hp, hq, hr, hn, d, hd⟩ := h
  exact ⟨hp, hq, hr, hn, d.trans e, hd⟩

theorem Contacts.threeLeaf (h : Contacts s z) (hs : Balanced s) :
    ThreeLeaf z (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1) := by
  obtain ⟨t, ht⟩ := h.canonicalize hs
  obtain ⟨_, _, _, hl, _⟩ := hs
  obtain ⟨ha, hb, hc, he, _⟩ := canonical_lengths hl.min_half
  exact ThreeLeaf.reindex (Equiv.addRight t) (Contacts.threeLeaf_triple ha hb hc he ht)

theorem Canonical.threeLeaf (h : Canonical z) (hm : 3 ≤ m) :
    ThreeLeaf z (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1) :=
  h.2.2.threeLeaf (balanced_canonical hm)

end Erdos1045.Word
