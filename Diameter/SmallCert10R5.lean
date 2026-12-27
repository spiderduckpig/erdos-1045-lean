module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R4

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R5

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (43136173447424/100000000000000)
  | 2 => Box.pi / Box.exactRat 3
  | 3 => Box.exactRat (152531598187234/100000000000000)
  | 4 => Box.exactRat (189625831181535/100000000000000)
  | 5 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 6 => Box.exactRat (221127138222631/100000000000000)
  | 7 => Box.exactRat (245042827433535/100000000000000)
  | 8 => Box.exactRat (274177655065326/100000000000000)
  | 9 => Box.exactRat (300473350091446/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 1 => some 0
  | 3 => some 1
  | 4 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 38) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[1],true,false⟩
  | 2 => ⟨[1,5],false,false⟩
  | 3 => ⟨[5],true,false⟩
  | 4 => ⟨[2,3,4],true,true⟩
  | 5 => ⟨[1,5,6],false,false⟩
  | 6 => ⟨[5,6],true,false⟩
  | 7 => ⟨[1,5,6,7],false,false⟩
  | 8 => ⟨[5,6,7],true,false⟩
  | 9 => ⟨[5,6,7,8],true,false⟩
  | 10 => ⟨[6],true,false⟩
  | 11 => ⟨[6,7],true,false⟩
  | 12 => ⟨[6,7,8],true,false⟩
  | 13 => ⟨[6,7,8,9],true,false⟩
  | 14 => ⟨[7],true,false⟩
  | 15 => ⟨[7,8],true,false⟩
  | 16 => ⟨[7,8,9],true,false⟩
  | 17 => ⟨[2,7,8,9],false,false⟩
  | 18 => ⟨[2],true,false⟩
  | 19 => ⟨[0,1],true,true⟩
  | 20 => ⟨[2,3,7,8,9],false,false⟩
  | 21 => ⟨[2,3],true,false⟩
  | 22 => ⟨[8],true,false⟩
  | 23 => ⟨[8,9],true,false⟩
  | 24 => ⟨[2,8,9],false,false⟩
  | 25 => ⟨[2,3,8,9],false,false⟩
  | 26 => ⟨[9],true,false⟩
  | 27 => ⟨[2,9],false,false⟩
  | 28 => ⟨[2,3,9],false,false⟩
  | 29 => ⟨[3],true,false⟩
  | 30 => ⟨[3,4],true,false⟩
  | 31 => ⟨[0,3,4],false,false⟩
  | 32 => ⟨[5,6,7,8,9],true,true⟩
  | 33 => ⟨[4],true,false⟩
  | 34 => ⟨[0,4],false,false⟩
  | 35 => ⟨[1,5,6,7,8],false,false⟩
  | 36 => ⟨[2,6,7,8,9],false,false⟩
  | 37 => ⟨[2,3,6,7,8,9],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 38 := ⟨ref,free,coord,keys⟩

def rows : List (Row 38) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨5,1,100000000000000,100,.arc [1] [] 1 []⟩,
  ⟨6,1,100000000000000,100,.arc [1,5] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨7,1,100000000000000,100,.arc [1,5,6] [1] 5 [⟨1,6,4,[(1,1),(6,1),(4,1)],3,[]⟩]⟩,
  ⟨8,1,54016757040757,100,.arc [1,5,6,7] [1] 7 [⟨1,8,4,[(1,1),(8,1),(4,1)],3,[]⟩]⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 3 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 6 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 8 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 9 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 10 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 11 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 12 []⟩,
  ⟨6,2,100000000000000,100,.arc [6,7,8,9] [] 13 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 14 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 15 []⟩,
  ⟨7,2,100000000000000,100,.arc [7,8,9] [] 16 []⟩,
  ⟨7,3,56602603605670,100,.arc [7,8,9,12] [3] 17 [⟨16,18,19,[(16,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨7,4,33569824342966,100,.arc [7,8,9,12,13] [3] 20 [⟨16,21,19,[(16,1),(21,1),(19,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 22 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9] [] 23 []⟩,
  ⟨8,3,100000000000000,100,.arc [8,9,12] [2] 24 [⟨23,18,19,[(23,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨8,4,100000000000000,100,.arc [8,9,12,13] [2] 25 [⟨23,21,19,[(23,1),(21,1),(19,1)],3,[]⟩]⟩,
  ⟨9,2,100000000000000,100,.arc [9] [] 26 []⟩,
  ⟨9,3,100000000000000,100,.arc [9,12] [1] 27 [⟨26,18,19,[(26,1),(18,1),(19,1)],3,[]⟩]⟩,
  ⟨9,4,100000000000000,100,.arc [9,12,13] [1] 28 [⟨26,21,19,[(26,1),(21,1),(19,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 18 []⟩,
  ⟨4,2,100000000000000,100,.arc [2,3] [] 21 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 29 []⟩,
  ⟨3,0,100000000000000,100,.arc [3,4] [] 30 []⟩,
  ⟨3,1,100000000000000,100,.arc [3,4,10] [2] 31 [⟨30,0,32,[(30,1),(0,1),(32,1)],3,[]⟩]⟩,
  ⟨4,0,100000000000000,100,.arc [4] [] 33 []⟩,
  ⟨4,1,100000000000000,100,.arc [4,10] [1] 34 [⟨33,0,32,[(33,1),(0,1),(32,1)],3,[]⟩]⟩,
  ⟨8,1,45983242959243,100,.cross 8 10 11 23 0⟩,
  ⟨9,1,100000000000000,100,.cross 9 10 11 26 0⟩,
  ⟨6,3,100000000000000,100,.cross 3 5 6 30 3⟩,
  ⟨6,4,100000000000000,100,.cross 4 5 6 33 3⟩,
  ⟨7,3,43397396394330,100,.cross 3 5 7 30 6⟩,
  ⟨7,4,66430175657034,100,.cross 4 5 7 33 6⟩]

def extras : List (Bonus 38) := [
  ⟨10000000000,.transfer 35 22 7⟩,
  ⟨10000000000,.transfer 36 17 10⟩,
  ⟨10000000000,.transfer 37 20 10⟩,
  ⟨905855672817,.transfer 23 26 22⟩]

def pivots : List (Pivot) := []

def book : Plan 38 := ⟨[2,3,5],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 12671266909
  | 1,1 => 14466238780
  | 2,1 => -4112662256
  | 2,2 => 18364643517
  | 3,1 => -5765075865
  | 3,2 => -10872161687
  | 3,3 => 19169665922
  | 4,1 => -4179642102
  | 4,2 => -862287864
  | 4,3 => -1724857587
  | 4,4 => 31637561362
  | 5,1 => -4043801145
  | 5,2 => -2376654700
  | 5,3 => -3306077155
  | 5,4 => -10119900517
  | 5,5 => 25071350650
  | 6,1 => -1761535406
  | 6,2 => -4029305857
  | 6,3 => -5201164875
  | 6,4 => -4241086850
  | 6,5 => -12413263401
  | 6,6 => 22495360678
  | 7,1 => 80549608
  | 7,2 => -4233130832
  | 7,3 => -4643902381
  | 7,4 => -2572352281
  | 7,5 => -6364237271
  | 7,6 => -17509707574
  | 7,7 => 21888507737
  | _,_ => 0

def Z (i : Option (Fin 7)) (j : Fin 8) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

set_option Elab.async false

theorem passed : f.verified book = true := by decide +kernel


theorem paid : (f.budget book).chargeOK = true := by decide +kernel

theorem row0 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number none = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 0) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 1) = true := by
  decide +kernel

theorem row3 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 2) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 3) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 4) = true := by
  decide +kernel

theorem row6 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 5) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 6) = true := by
  decide +kernel

theorem negative : (f.budget book).losing_lower (boxLevel 10 (22469/100000)) Z 10000000000 100000000000000 = true := by
  refine BForm.losing_lower_of_rows paid ?_
  intro i
  cases i with
  | none => exact row0.1
  | some i =>
    fin_cases i
    · exact row0.2.1
    · exact row0.2.2
    · exact row3.1
    · exact row3.2.1
    · exact row3.2.2
    · exact row6.1
    · exact row6.2


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [2,3,5])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 2 = Real.pi/3 at ha
  change p.t 5 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R5
