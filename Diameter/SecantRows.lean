module

public import Diameter.Defs
public import Diameter.SecantReductionCore

/-!
# Independent stationary and comparison certificates

At a given center, uniqueness of the stationary solution makes the
comparison independent of the choice of its existence proof. Thus the
two parts may be proved by separate checks or by direct arguments, in
any combination from one order to another.
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

open Stationary (Proposal Selected)

variable {m : ℕ} [NeZero m] {p : Proposal m}

def Compares (Y : Stationary.Grid.Input (2*m)) : Prop :=
  ∀ r : Selected m, r.center = Y → Wins r

theorem accepted_iff : Accepted p ↔ p.Realized ∧ Compares p.center := by
  constructor
  · rintro ⟨r,hr,hw⟩
    refine ⟨⟨r,hr⟩, ?_⟩
    intro s hs
    unfold Wins at hw ⊢
    rw [p.unique s r hs hr]
    exact hw
  · rintro ⟨⟨r,hr⟩,hc⟩
    exact ⟨r,hr,hc r hr⟩

theorem compares_of_winner {Y : Stationary.Grid.Input (2*m)} {L K : PairArray (2*m)}
    (h : ∀ r : Selected m, r.center = Y →
      Winner (Word.canonical m) r.root L K Price.Family.B Price.Family.U
        (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta 0.02 0.10) :
    Compares Y :=
  fun r he ↦ ⟨L,K,h r he⟩

theorem Data.compare_of_checks {a : Data m}
    (ht : (1/50 : ℚ) ≤ (GridAngle.table (2*m)).tau)
    (hc : (GridAngle.table (2*m)).tau + (GridAngle.table (2*m)).delta +
      2 * (1/50 : ℚ) ≤ 3)
    (hb : a.family.checkBasis = true) (hp : a.family.checkPrices a.code = true)
    (hs : (a.input p).certify a.factor = true) : a.compare p = true := by
  simp only [Data.compare, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨ht,hc⟩,hb⟩,hp⟩,hs⟩

theorem Data.compares {a : Data m} (hu : m ≤ 63) (h : a.compare p = true) :
    Compares p.center :=
  Data.wins hu h

/-- A Jacobian and inverse supplied externally are subject to the
same stationarity, enclosure, and value requirements. -/
theorem accepted_of_pass {a b : Stationary.Grid.Table}
    (hr : p.pass a b = true) (hc : Compares p.center) : Accepted p :=
  accepted_iff.mpr ⟨p.realized_of_pass hr, hc⟩

def Roots : Prop :=
  ∀ (m : ℕ) [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 63),
    (Proposal.choose m hl hu).Realized

def Comparisons : Prop :=
  ∀ (m : ℕ) [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 63),
    Compares (Proposal.choose m hl hu).center

def AllAccepted : Prop :=
  ∀ (m : ℕ) [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 63),
    Accepted (Proposal.choose m hl hu)

theorem all_accepted_iff : AllAccepted ↔ Roots ∧ Comparisons := by
  constructor
  · intro h
    constructor
    · intro k _ hl hu
      exact (accepted_iff.mp (h k hl hu)).1
    · intro k _ hl hu
      exact (accepted_iff.mp (h k hl hu)).2
  · rintro ⟨hr,hc⟩ k _ hl hu
    exact accepted_iff.mpr ⟨hr k hl hu, hc k hl hu⟩

theorem all_accepted_of_check {data : ∀ k : ℕ, Data k} (h : check data = true) :
    AllAccepted := by
  intro k _ hl hu
  exact sound h hl hu

end Erdos1045.Secant.Replay
