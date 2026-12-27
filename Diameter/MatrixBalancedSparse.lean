module

public import Diameter.MatrixBalanced

@[expose] public section

namespace Erdos1045.SecantMatrix.Balanced

open Fixed

variable {m : ℕ} [NeZero m] {n : ℕ}

def NearContact (u v : Fin (2*m)) : Prop :=
  u = v ∨ u + Word.half m = v ∨ u + Word.half m + 1 = v ∨ u + Word.half m = v + 1

instance (u v : Fin (2*m)) : Decidable (NearContact u v) := by unfold NearContact; infer_instance

theorem near_contact {u v i : Fin (2*m)} {w : Fin (2*m) → Bool}
    (h : Sparse.incident u v (Word.endpoints w i).1 (Word.endpoints w i).2) :
    NearContact u v := by
  rw [Word.endpoints] at h
  split at h
  · rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> simp [NearContact]
  · rw [Word.crossing] at h
    split at h <;> rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;>
      simp [NearContact, add_right_comm _ (1 : Fin (2*m)) (Word.half m)]

def Input.localContact (X : Input m) (p q : Coord (2*m)) : Ball :=
  if p.2 = q.2 ∧ NearContact p.1 q.1 then X.contact p q else 0

def pairValue (A : Digits.Input n) (b c : Bool) (i j : Fin n) : Ball :=
  let z := A.entry i j
  Digits.enlarge (select b c z.r z.q z.t)

def logs (A : Digits.Input n) (p q : Coord n) : Ball :=
  if p.1 = q.1 then
    sum (Finset.Iio p.1) (pairValue A p.2 q.2 p.1) +
      sum (Finset.Ioi p.1) (fun i => pairValue A p.2 q.2 i p.1)
  else -pairValue A p.2 q.2 (max p.1 q.1) (min p.1 q.1)

theorem sum_eq {ι : Type*} {s : Finset ι} {f g : ι → Ball}
    (h : ∀ i ∈ s, f i = g i) : sum s f = sum s g := by
  unfold sum
  congr 1 <;> exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem twice_neg (x : Ball) : - -x = x := by
  rcases x with ⟨c,r⟩
  change (⟨- -c,r⟩ : Ball) = _
  rw [neg_neg]

theorem logs_eq (A : Digits.Input n) (p q : Coord n) :
    logs A p q = Sparse.pairSum Prod.fst (Digits.logTerm A) p q := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  simp only [logs, Sparse.pairSum, Sparse.pairs]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    congr 1
    · exact sum_eq fun a _ => by simp [Digits.logTerm, Fast.signed, pairValue]
    · refine sum_eq fun a ha => ?_
      have h := (Finset.mem_Ioi.mp ha).ne
      simp only [Digits.logTerm, Fast.signed, pairValue, h, ↓reduceIte, twice_neg]
  · rw [ite_eq_right hij, ite_eq_right hij]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, Digits.logTerm, Fast.signed, hij, pairValue]
    · simp [min_eq_right h.le, max_eq_left h.le, Digits.logTerm, Fast.signed, Ne.symm hij, pairValue]

variable {X : Input m} {y : Stationary.State (2*m)}

theorem valid_localContact
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    Valid X.localContact (∑ i,
      contactBlock (Word.endpoints (Word.canonical m)) (Stationary.weights y) i) := by
  rintro ⟨p,b⟩ ⟨q,c⟩
  rw [Input.localContact, Finset.sum_apply, Finset.sum_apply]
  split
  · next h =>
    rw [Input.contact, ite_eq_left h.1]
    exact Sparse.holds_subset (fun i => edge_holds hy i (p,b) (q,c))
      (fun i hi => Sparse.edge_mem (Sparse.pair_incident hi).1)
  · next h =>
    rw [Finset.sum_eq_zero]
    · exact zero _
    intro i _
    by_contra hne
    have hn := near_contact (Sparse.pair_incident hne)
    have he : b ≠ c := fun hbc => h ⟨hbc,hn⟩
    cases b <;> cases c
    · exact he rfl
    · exact hne (by simp [contactBlock, pair_apply, select])
    · exact hne (by simp [contactBlock, pair_apply, select])
    · exact he rfl

def Input.fastMain (X : Input m) : FTable (Coord (2*m)) :=
  logs X.pairs - X.localContact

theorem valid_fastMain (hr : X.Ready)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    Valid X.fastMain (homMatrix (Stationary.points y) (X.family.L X.code) (X.family.K X.code)
      (Word.endpoints (Word.canonical m)) (Stationary.weights y)) := by
  have hlog : logs X.pairs = Sparse.pairSum Prod.fst (Digits.logTerm X.pairs) :=
    funext fun i => funext fun j => logs_eq _ i j
  rw [Input.fastMain, hlog]
  exact (Sparse.valid_pairSum (fun _ _ hji => Digits.valid_log (prices hr hy) hji)
    (fun _ _ _ _ _ hne => Sparse.pair_incident hne)).sub (valid_localContact hy)

end Erdos1045.SecantMatrix.Balanced
