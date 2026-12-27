module

public import Diameter.MatrixDirect

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

/-- Enlarge an integer enclosure, with an exact check on its endpoints. -/
def Within (a b : Ball) : Prop := |a.c - b.c| + a.r ≤ b.r

instance (a b : Ball) : Decidable (Within a b) := by unfold Within; infer_instance

theorem Within.holds {a b : Ball} {s x : ℝ} (h : Within a b) (ha : Holds a s x) :
    Holds b s x := by
  have ht : |(a.c : ℝ) - b.c| + (a.r : ℝ) ≤ b.r := by
    unfold Within at h
    exact_mod_cast h
  unfold Holds
  rw [← sub_add_sub_cancel (s*x) (a.c : ℝ) b.c, add_comm]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl ha).trans ht)

namespace Direct

open Enclosure

variable {m : ℕ} [NeZero m]
    {S : SectorBoxes m} {V : Data m (Coord (2*m))}
    {w v : Fin (2*m) → Bool} {p q : Coord (2*m)}

def base (S : SectorBoxes m) (V : Data m (Coord (2*m))) (w : Fin (2*m) → Bool) :=
  correction (Sparse.flat m) w S V -
    gauge (Sparse.flat m).idx (trans (2*m) false) (trans (2*m) true) V.T

def extra (S : SectorBoxes m) (V : Data m (Coord (2*m))) (w : Fin (2*m) → Bool)
    (b : Fin m → Ball) :=
  correction (Sparse.flat m).shift w S (V.shift b) -
    gauge (Sparse.flat m).shift.idx (aff 0 (trans (2*m) false))
      (aff 0 (trans (2*m) true)) (V.shift b).T

theorem interior (b : Fin m → Ball) :
    extra S V w b (some p) (some q) = base S V w p q := by
  simp only [extra, base, correction, gauge, energy, Sparse.pairSum, Sparse.localSum,
    Sparse.Sites.adj, Sparse.Sites.shift, Pi.sub_apply, Pi.add_apply, weighted, Data.shift,
    aff, Option.elim_some, oriented, ite_apply, Pi.neg_apply, omega]
  rfl

theorem base_eq (h : ∀ i ∈ (Sparse.flat m).adj p ∩ (Sparse.flat m).adj q,
    w (Secant.slot i) = v (Secant.slot i)) :
    base S V w p q = base S V v p q := by
  simp only [base, correction, Pi.add_apply, Pi.sub_apply]
  congr 1
  congr 1
  unfold Sparse.localSum sum
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [oriented, h i hi]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [oriented, h i hi]

end Direct

namespace Reuse

open Enclosure

variable {m : ℕ} [NeZero m]

/-- A single entry sees only the signs of its two incident slots. -/
def prototype (u : Fin m) (a b : Bool) (k : Fin (2*m)) : Bool :=
  if k = Secant.slot u then a else b

def visible (u : Fin m) (q : Coord (2*m)) (w : Fin (2*m) → Bool) : Bool :=
  if u ∈ (Sparse.flat m).adj q then w (Secant.slot u) else false

def first (p q : Coord (2*m)) (w : Fin (2*m) → Bool) :=
  visible ((Sparse.flat m).idx p) q w

def second (p q : Coord (2*m)) (w : Fin (2*m) → Bool) :=
  visible ((Sparse.flat m).idx p - 1) q w

theorem prototype_eq (S : SectorBoxes m) (V : Direct.Data m (Coord (2*m)))
    (p q : Coord (2*m)) (w : Fin (2*m) → Bool) :
    Direct.base S V w p q = Direct.base S V
      (prototype ((Sparse.flat m).idx p) (first p q w) (second p q w)) p q := by
  apply Direct.base_eq
  intro i hi
  obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hi
  rw [prototype]
  split
  · next he =>
    have ht : i = (Sparse.flat m).idx p := by
      apply_fun Secant.halfIndex at he
      simpa only [Secant.halfIndex_slot] using he
    subst i
    rw [first, visible, ite_eq_left hq]
  · next he =>
    have ht : i = (Sparse.flat m).idx p - 1 := by
      change i ∈ {(Sparse.flat m).idx p, (Sparse.flat m).idx p - 1} at hp
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hp).resolve_left
        (fun he' => he (congrArg Secant.slot he')))
    subst i
    rw [second, visible, ite_eq_left hq]

end Reuse

end Erdos1045.SecantMatrix.Fixed
