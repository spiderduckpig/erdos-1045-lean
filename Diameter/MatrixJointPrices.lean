module

public import Diameter.MatrixJointPairs
public import Diameter.MatrixDigits
public import Diameter.SecantPriceTable
import Diameter.BuildAfterMatrixJointUpper

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Fixed Enclosure Secant.Price
open Secant.Joint (scaled coeff ticks)

variable {m : ℕ} [NeZero m]

def gridTick (F : FrameData) (i : Fin (2*m)) : Tick :=
  ⟨(signedDigit 80 F.w₁ i.val + 5) / 10, (signedDigit 80 F.w₂ i.val + 5) / 10⟩

def price₁ (F : FrameData) (m : ℕ) [NeZero m] : Digits.Input (2*m) where
  z := gridTick F
  l _ _ := 1000000000000000
  k _ _ := 1000000000000000

def price₂ (F : FrameData) (m : ℕ) [NeZero m] : Digits.Input (2*m) where
  z := gridTick F
  l i j := ((ticks m).l (Word.layer i j) : ℤ) * 1000 - 1000000000000000
  k i j := ((ticks m).k (Word.layer i j) : ℤ) * 1000 - 1000000000000000

def price₃ (F : FrameData) (m : ℕ) [NeZero m] : Digits.Input (2*m) where
  z := gridTick F
  l i j := -(((ticks m).D (Word.layer i j) : ℤ) * 1000)
  k i j := ((ticks m).D (Word.layer i j) : ℤ) * 1000

def normPrice (F : FrameData) (m : ℕ) [NeZero m] (a : ℕ) : Digits.Input (2*m) where
  z := gridTick F
  l _ _ := -((a : ℤ)*250)
  k _ _ := (a : ℤ)*250

def PairReady (F : FrameData) (m : ℕ) [NeZero m] : Prop :=
  (∀ i : Fin (2*m), withinVertex 10000000000000000000 (gridTick F i) (F.vertex i) = true) ∧
  (price₁ F m).Safe ∧ (price₂ F m).Safe ∧ (price₃ F m).Safe ∧
  (normPrice F m (ticks m).ae).Safe ∧ (normPrice F m (ticks m).ao).Safe

instance (F : FrameData) (m : ℕ) [NeZero m] : Decidable (PairReady F m) := by
  unfold PairReady
  infer_instance

def logFixed (B : Digits.Input (2*m)) : FTable (Coord (2*m)) :=
  Sparse.pairSum Prod.fst (Digits.logTerm B)

theorem valid_logFixed {L K : Secant.PairArray (2*m)} {B : Digits.Input (2*m)}
    (h : B.Covers Secant.grid L K) : Valid (logFixed B) (logSum L K) :=
  Sparse.valid_pairSum (fun _ _ hji => Digits.valid_log h hji)
    (fun _ _ _ _ _ hne => Sparse.pair_incident hne)

def pairFixed (F : FrameData) (m : ℕ) [NeZero m] : FTable (Index m) :=
  total.pullFixed (logFixed (price₁ F m)) +
  direct.pullFixed (logFixed (price₂ F m)) +
  shared.pullFixed (logFixed (price₃ F m)) +
  even.pullFixed (logFixed (normPrice F m (ticks m).ae)) +
  odd.pullFixed (logFixed (normPrice F m (ticks m).ao))

noncomputable def pairForm (m : ℕ) [NeZero m] : Mat (Index m) :=
  let t := ticks m
  pairMatrix (coeff t.l) (coeff t.k) (coeff t.D) (scaled t.ae) (scaled t.ao)

theorem valid_pairFixed {F : FrameData} (hf : F.Good m 40) (hr : PairReady F m) :
    Valid (pairFixed F m) (pairForm m) := by
  obtain ⟨hw,h₁,h₂,h₃,he,ho⟩ := hr
  have hz (i : Fin (2*m)) : (gridTick F i).Near (10000000000000000000 * Secant.grid i) 1 := by
    simpa only [Nat.cast_ofNat] using
      withinVertex_sound (hw i) ((hf.1 i).holds (Regular.vertices_hold 40 i))
  have hn (a : ℕ) (h : (normPrice F m a).Safe) :
      (normPrice F m a).Covers Secant.grid (fun _ _ => -(scaled a/4)) (fun _ _ => scaled a/4) := by
    apply Digits.covers h hz
    · intro i j; norm_num [normPrice, scaled]; ring
    · intro i j; norm_num [normPrice, scaled]; ring
  unfold pairFixed pairForm pairMatrix
  apply Valid.add
  · apply Valid.add
    · apply Valid.add
      · apply Valid.add
        · apply total.valid_pull
          apply valid_logFixed
          apply Digits.covers h₁ hz <;> intro i j <;> norm_num [price₁]
        · apply direct.valid_pull
          apply valid_logFixed
          apply Digits.covers h₂ hz <;> intro i j <;> norm_num [price₂, coeff, scaled] <;> ring
      · apply shared.valid_pull
        apply valid_logFixed
        apply Digits.covers h₃ hz <;> intro i j <;> norm_num [price₃, coeff, scaled] <;> ring
    · exact even.valid_pull (valid_logFixed (hn _ he))
  · exact odd.valid_pull (valid_logFixed (hn _ ho))

end Erdos1045.SecantMatrix.Joint
