module

public import Diameter.WordJointDefs
public import Diameter.FiltersMoves
import Diameter.BuildAfterFourierReplay126

/-!
# Verifying the count of differing signs in two packed half-words
-/

@[expose] public section

namespace Erdos1045.Word.Joint

open Finset

set_option maxRecDepth 10000 in
private theorem byte_table :
    ∀ i : Fin 256, (byteCounts >>> (4 * i.val)) % 16 =
      ∑ k ∈ range 8, (i.val.testBit k).toNat := by
  decide +kernel

theorem byteCount_eq (x : ℕ) : byteCount x = ∑ i ∈ range 8, (x.testBit i).toNat := by
  refine (byte_table ⟨x % 256, Nat.mod_lt _ (by decide)⟩).trans ?_
  apply sum_congr rfl
  intro i hi
  change ((x % 2 ^ 8).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow]
  simp [mem_range.mp hi]

theorem bytes_eq (b x : ℕ) : bytes b x = ∑ i ∈ range (8*b), (x.testBit i).toNat := by
  induction b generalizing x with
  | zero => simp [bytes]
  | succ b ih =>
    rw [bytes, byteCount_eq, ih, show 8 * (b+1) = 8 + 8*b by omega, sum_range_add]
    simp only [Nat.testBit_shiftRight, Nat.add_comm 8]

theorem count_eq (m x : ℕ) : count m x = ∑ i ∈ range m, (x.testBit i).toNat := by
  rw [count, bytes_eq]
  have h : m ≤ 8 * ((m + 7) / 8) := by omega
  rw [← sum_range_add_sum_Ico _ h]
  have hz : (∑ i ∈ Ico m (8 * ((m + 7) / 8)), ((x % 2 ^ m).testBit i).toNat) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [Nat.testBit_mod_two_pow, not_lt.mpr (mem_Ico.mp hi).1]
  rw [hz, add_zero]
  exact sum_congr rfl fun i hi => by simp [Nat.testBit_mod_two_pow, mem_range.mp hi]

end Erdos1045.Word.Joint
