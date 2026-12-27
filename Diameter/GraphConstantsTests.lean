module

public import Diameter.GraphConstantsData
public import Diameter.RegularGridData
public import Diameter.IntervalFinite
import Diameter.BuildAfterIntervalNodesB

/-!
# Integer tests for the two box constants
-/

@[expose] public section

namespace Erdos1045.Cone.BoxTest

open RegularGrid

def upperG (n j : ℕ) : ℕ :=
  if j % 2 = 1 then (G n (min j (n-j))).toNat + 1 else 0

def upperS (n j : ℕ) : ℕ := S n (min j (n-j)) + 2

def piLo : ℕ := 314159265358979323846

def totalG (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => totalG n k + upperG n k

theorem totalG_eq (n k : ℕ) :
    totalG n k = ∑ j ∈ Finset.range k, upperG n j := by
  induction k with
  | zero => simp [totalG]
  | succ k ih => rw [totalG,ih,Finset.sum_range_succ]

def tableCheck (n : ℕ) : Bool :=
  decide (2 * totalG n n * 10^40 ≤ piLo^2 * constant1Ticks n) &&
    QI.allN (fun j => decide (4 * n^3 * (upperS n j)^2 * upperG n j ≤
      constant2Ticks n * (j * (n-j)) * D^2)) n

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem table : QI.allN (fun m => tableCheck (16 + 2*m)) 56 = true := by
  decide +kernel

theorem table_spec {n : ℕ} (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n) :
    2 * totalG n n * 10^40 ≤ piLo^2 * constant1Ticks n ∧
      ∀ j < n, 4 * n^3 * (upperS n j)^2 * upperG n j ≤
        constant2Ticks n * (j * (n-j)) * D^2 := by
  have ht := QI.allN_iff.mp table ((n-16)/2) (by omega)
  have hs : 16 + 2 * ((n-16)/2) = n := by obtain ⟨m,hm⟩ := he; omega
  simp only [hs,tableCheck,Bool.and_eq_true,decide_eq_true_eq,QI.allN_iff] at ht
  exact ht

end Erdos1045.Cone.BoxTest
