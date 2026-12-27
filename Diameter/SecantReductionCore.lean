module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.MatrixBalancedData
public import Diameter.StationaryCenter
public import Diameter.StationaryReduction
public import Diameter.IntervalAngles

/-!
# Finite tests for the balanced configurations

The stationary test and the comparison test can be replayed separately.
Each step also accepts a direct proof of its conclusion. The reduction
below does not assume any sign of the matrix or validity of its inputs.
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

open Stationary (Proposal Selected)
open GridAngle (table)

structure Data (m : ℕ) where
  frame : SecantMatrix.Enclosure.FrameData
  family : Price.Family (2*m)
  code : ℕ
  factor : ℕ → ℕ → ℤ

variable {m : ℕ} [NeZero m]

def Data.input (a : Data m) (p : Proposal m) : SecantMatrix.Balanced.Input m where
  F := a.frame
  center := p.center
  family := a.family
  code := a.code
  tau := (table (2*m)).tau
  delta := (table (2*m)).delta

def Data.compare (a : Data m) (p : Proposal m) : Bool :=
  decide ((1/50 : ℚ) ≤ (table (2*m)).tau ∧
    (table (2*m)).tau + (table (2*m)).delta + 2*(1/50 : ℚ) ≤ 3) &&
  a.family.checkBasis && a.family.checkPrices a.code &&
  (a.input p).certify a.factor

def Data.test (a : Data m) (p : Proposal m) : Bool := p.check && a.compare p

def Wins (r : Selected m) : Prop :=
  ∃ L K : PairArray (2*m),
    Winner (Word.canonical m) r.root L K Price.Family.B Price.Family.U
      (table (2*m)).tau (table (2*m)).delta 0.02 0.10

def Accepted (p : Proposal m) : Prop := ∃ r : Selected m, r.center = p.center ∧ Wins r

theorem Data.wins {a : Data m} {p : Proposal m} (hu : m ≤ 63) (h : a.compare p = true)
    (r : Selected m) (he : r.center = p.center) : Wins r := by
  simp only [Data.compare, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ht,hc⟩,hb⟩,hp⟩,hs⟩ := h
  have hx : (a.input p).Ready := by
    have hh := hs
    simp only [SecantMatrix.Balanced.Input.certify, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1.2
  have hh := r.mem_of_center he
  have hn := SecantMatrix.Balanced.Input.negative_of_certify
    (X := a.input p) (C := a.factor) (by omega) hs hh
  have hr : a.family.checkRoot a.code p.center = true := hx.1
  have hπ := Price.Family.root_prices hb hp hr hh
  refine ⟨a.family.L a.code, a.family.K a.code, r.winner hπ ?_ ?_ hn⟩
  · have h' := (Rat.cast_le (K := ℝ)).mpr ht
    norm_num at h' ⊢
    exact h'
  · have h' := (Rat.cast_le (K := ℝ)).mpr hc
    norm_num at h'
    apply lt_of_le_of_lt _ Real.pi_gt_three
    linarith only [h']

theorem Data.accepted {a : Data m} {p : Proposal m} (hu : m ≤ 63)
    (h : a.compare p = true) (hr : ∃ r : Selected m, r.center = p.center) : Accepted p := by
  obtain ⟨r,he⟩ := hr
  exact ⟨r,he,Data.wins hu h r he⟩

theorem Data.sound {a : Data m} {p : Proposal m} (hu : m ≤ 63)
    (h : a.test p = true) : Accepted p := by
  obtain ⟨hs,hc⟩ := (Bool.and_eq_true _ _).mp h
  exact Data.accepted hu hc (p.realized_of_check hs)

/-- Values outside the finite range are ignored. -/
def row (data : ∀ k : ℕ, Data k) (k : ℕ) : Bool :=
  if h : 24 ≤ k ∧ k ≤ 63 then
    letI : NeZero k := ⟨by omega⟩
    (data k).test (Proposal.choose k h.1 h.2)
  else true

def check (data : ∀ k : ℕ, Data k) : Bool := (List.range 64).all (row data)

theorem sound {data : ∀ k : ℕ, Data k} (h : check data = true) (hl : 24 ≤ m) (hu : m ≤ 63) :
    Accepted (Proposal.choose m hl hu) := by
  unfold check at h
  have hp := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  rw [row, dif_pos ⟨hl,hu⟩] at hp
  exact Data.sound (a := data m) hu hp

end Erdos1045.Secant.Replay
