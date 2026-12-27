module

public import Diameter.MatrixJointIndex
public import Diameter.MatrixDirect
import Diameter.BuildAfterMatrixJointMix

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Fixed

def dim (m : ℕ) := 2*(2*m) + 2*m + 2 + m

variable {m : ℕ} [NeZero m]

noncomputable def encode : Index m → Fin (dim m)
  | .inl p => ⟨(order (2*m) p).val, by unfold dim; omega⟩
  | .inr (.inl p) => ⟨2*(2*m)+(order m p).val, by unfold dim; omega⟩
  | .inr (.inr (.inl b)) =>
    ⟨2*(2*m)+2*m+(if b then 1 else 0), by unfold dim; split <;> omega⟩
  | .inr (.inr (.inr i)) => ⟨2*(2*m)+2*m+2+i.val, by unfold dim; omega⟩

def decode (m : ℕ) [NeZero m] (i : ℕ) : Index m :=
  match coordinate (2*m) i with
  | some p => .inl p
  | none =>
    match coordinate m (i - 2*(2*m)) with
    | some p => .inr (.inl p)
    | none =>
      let j := i - 2*(2*m) - 2*m
      if j < 2 then .inr (.inr (.inl (decide (j = 1))))
      else .inr (.inr (.inr ⟨(j-2) % m, Nat.mod_lt _ (NeZero.pos m)⟩))

theorem decode_encode (p : Index m) : decode m (encode p).val = p := by
  have h (a b : ℕ) : coordinate a (2*a+b) = none :=
    by rw [coordinate, dite_eq_right (by omega)]
  have hh (a : ℕ) : coordinate a (2*a) = none := by rw [coordinate, dite_eq_right (by omega)]
  rcases p with p | p | b | i
  · simp only [encode, decode, coordinate_order]
  · simp only [encode, decode, h, Nat.add_sub_cancel_left, coordinate_order]
  · cases b <;> simp [encode, decode, h, hh, add_assoc]
  · simp [encode, decode, h, add_assoc, Nat.mod_eq_of_lt i.isLt]
    omega

noncomputable def layout (m : ℕ) [NeZero m] : Index m ≃ Fin (dim m) :=
  Equiv.ofBijective encode <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Function.LeftInverse.injective (g := fun i : Fin (dim m) => decode m i.val) decode_encode,
      by rw [Fintype.card_fin]; simp [Index, Coord, dim]; omega⟩

def inOrder (F : FTable (Index m)) (i j : ℕ) : Ball := F (decode m i) (decode m j)

theorem negative_of_scan {A : Mat (Index m)} {F : FTable (Index m)} {C : ℕ → ℕ → ℤ}
    (hC : VerifiedGrid (dim m) C) (hA : Sym A) (hF : Valid F A)
    (h : scan (inOrder F) C 0 (dim m) = true) : NegDef A := by
  apply hC.negative (e := layout m) hA
  refine onGrid_of_scan hF ?_ h
  intro i j
  change F (decode m (encode i).val) (decode m (encode j).val) = _
  rw [decode_encode, decode_encode]

end Erdos1045.SecantMatrix.Joint
