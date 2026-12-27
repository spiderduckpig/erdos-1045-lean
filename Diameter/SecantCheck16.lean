module

public import Diameter.Defs
public import Diameter.SecantPriceTable
public import Diameter.SecantTicks16
import Diameter.BuildAfterSecantRootPrices14

/-!
# Triangular price certificates at order 16
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Price

def Cprice (i j : Fin 16) : ℤ := cDigit (layer i j)
def Sprice (i j : Fin 16) : ℤ := sDigit (layer i j)
def Uprice (i j : Fin 16) : ℤ := uDigit (layer i j)

def Lprice (code : ℕ) (i j : Fin 16) : ℤ := digit (Ldigits code) (pair i j)
def Kprice (code : ℕ) (i j : Fin 16) : ℤ := digit (Kdigits code) (pair i j)

def check (code : ℕ) : Bool :=
  ticksCheck 10000000000000000 1000000000000000 (Z code) W
    Cprice Sprice Uprice (Lprice code) (Kprice code)

def checkLayers : Bool :=
  (List.finRange 8).all fun i ↦
    trigCheck 10000000000000000 (cDigit i.val) (sDigit i.val)
      ((bDigit i.val : ℚ) / 10000000000000000) 32

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem layers : checkLayers = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked24 : check 24 = true := by decide +kernel

theorem layer_bound (i j : Fin 16) (hj : j < i) : layer i j < 8 := by
  unfold layer
  omega

theorem trig (i j : Fin 16) (hj : j < i) :
    (B i j : ℝ) < Real.pi / 2 ∧
    (Cprice i j : ℝ) ≤ ((10000000000000000 : ℤ) : ℝ) * Real.cos (B i j) ∧
    ((10000000000000000 : ℤ) : ℝ) * Real.sin (B i j) ≤ Sprice i j := by
  let t : Fin 8 := ⟨layer i j, layer_bound i j hj⟩
  have h := List.all_eq_true.mp layers t (List.mem_finRange _)
  exact trigCheck_sound (by decide : (0 : ℤ) < 10000000000000000) h

variable {code : ℕ} {z w : Fin 16 → ℂ}

theorem pairTests (ht : check code = true)
    (hz : ∀ i, (Z code i).Near (scale * z i) 1)
    (hw : ∀ i, (W i).Near (scale * w i) 1) :
    PairTests w z (fun i j ↦ (B i j : ℝ)) (fun i j ↦ (U i j : ℝ))
      (fun i j ↦ (L code i j : ℝ)) (fun i j ↦ (K code i j : ℝ)) := by
  have h := pairTests_of_ticks (p := 10000000000000000) (q := 1000000000000000)
    (c := Cprice) (s := Sprice) (r := Uprice) (l := Lprice code) (k := Kprice code)
    (b := B) ht (by decide : 0 < scale) (by decide) (by decide) hz hw trig
  simpa only [Uprice, U, Lprice, Kprice, L, K, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, Int.cast_natCast, Int.cast_ofNat] using h

end Erdos1045.Secant.Order16
