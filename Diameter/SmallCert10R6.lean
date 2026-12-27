module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R5

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R6

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (52359877559831/100000000000000)
  | 2 => Box.pi / Box.exactRat 3
  | 3 => Box.exactRat (130720716091218/100000000000000)
  | 4 => Box.exactRat (165176523312057/100000000000000)
  | 5 => Box.exactRat (194586284467657/100000000000000)
  | 6 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 7 => Box.exactRat (224292736010984/100000000000000)
  | 8 => Box.exactRat (253702497166583/100000000000000)
  | 9 => Box.exactRat (288158304387422/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 1 => some 0
  | 3 => some 1
  | 4 => some 2
  | 5 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 38) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[1],true,false⟩
  | 2 => ⟨[1,6],false,false⟩
  | 3 => ⟨[6],true,false⟩
  | 4 => ⟨[2,3,4,5],true,true⟩
  | 5 => ⟨[6,7],true,false⟩
  | 6 => ⟨[6,7,8],true,false⟩
  | 7 => ⟨[7],true,false⟩
  | 8 => ⟨[7,8],true,false⟩
  | 9 => ⟨[7,8,9],true,false⟩
  | 10 => ⟨[2,3,4,7,8,9],false,false⟩
  | 11 => ⟨[2,3,4],true,false⟩
  | 12 => ⟨[0,1],true,true⟩
  | 13 => ⟨[8],true,false⟩
  | 14 => ⟨[8,9],true,false⟩
  | 15 => ⟨[9],true,false⟩
  | 16 => ⟨[2,9],false,false⟩
  | 17 => ⟨[2],true,false⟩
  | 18 => ⟨[2,3],true,false⟩
  | 19 => ⟨[3],true,false⟩
  | 20 => ⟨[3,4],true,false⟩
  | 21 => ⟨[3,4,5],true,false⟩
  | 22 => ⟨[4],true,false⟩
  | 23 => ⟨[4,5],true,false⟩
  | 24 => ⟨[0,4,5],false,false⟩
  | 25 => ⟨[6,7,8,9],true,true⟩
  | 26 => ⟨[5],true,false⟩
  | 27 => ⟨[0,5],false,false⟩
  | 28 => ⟨[1,6,7],false,false⟩
  | 29 => ⟨[1,6,7,8],false,false⟩
  | 30 => ⟨[2,7,8,9],false,false⟩
  | 31 => ⟨[2,3,7,8,9],false,false⟩
  | 32 => ⟨[2,3,9],false,false⟩
  | 33 => ⟨[2,8,9],false,false⟩
  | 34 => ⟨[2,3,8,9],false,false⟩
  | 35 => ⟨[2,3,4,8,9],false,false⟩
  | 36 => ⟨[2,3,4,9],false,false⟩
  | 37 => ⟨[0,3,4,5],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 38 := ⟨ref,free,coord,keys⟩

def rows : List (Row 38) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨6,1,100000000000000,100,.arc [1] [] 1 []⟩,
  ⟨7,1,97488229945313,100,.arc [1,6] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 3 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 5 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 6 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 7 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 8 []⟩,
  ⟨7,2,100000000000000,100,.arc [7,8,9] [] 9 []⟩,
  ⟨7,5,3905116031,100,.arc [7,8,9,12,13,14] [3] 10 [⟨9,11,12,[(9,1),(11,1),(12,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 13 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9] [] 14 []⟩,
  ⟨9,2,100000000000000,100,.arc [9] [] 15 []⟩,
  ⟨9,3,89347684631661,100,.arc [9,12] [1] 16 [⟨15,17,12,[(15,1),(17,1),(12,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 17 []⟩,
  ⟨4,2,100000000000000,100,.arc [2,3] [] 18 []⟩,
  ⟨5,2,100000000000000,100,.arc [2,3,4] [] 11 []⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 19 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 20 []⟩,
  ⟨3,0,100000000000000,100,.arc [3,4,5] [] 21 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 22 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5] [] 23 []⟩,
  ⟨4,1,10231513802347,100,.arc [4,5,10] [2] 24 [⟨23,0,25,[(23,1),(0,1),(25,1)],3,[]⟩]⟩,
  ⟨5,0,100000000000000,100,.arc [5] [] 26 []⟩,
  ⟨5,1,89281963309850,100,.arc [5,10] [1] 27 [⟨26,0,25,[(26,1),(0,1),(25,1)],3,[]⟩]⟩,
  ⟨7,1,2511770054687,100,.cross 7 10 11 9 0⟩,
  ⟨8,1,100000000000000,100,.cross 8 10 11 14 0⟩,
  ⟨9,1,100000000000000,100,.cross 9 10 11 15 0⟩,
  ⟨7,3,100000000000000,100,.cross 3 6 7 21 3⟩,
  ⟨7,4,100000000000000,100,.cross 4 6 7 23 3⟩,
  ⟨7,5,99996094883969,100,.cross 5 6 7 26 3⟩,
  ⟨8,3,100000000000000,100,.cross 3 6 8 21 5⟩,
  ⟨8,4,100000000000000,100,.cross 4 6 8 23 5⟩,
  ⟨8,5,100000000000000,100,.cross 5 6 8 26 5⟩,
  ⟨9,3,10652315368339,100,.cross 3 6 9 21 6⟩,
  ⟨9,4,100000000000000,100,.cross 4 6 9 23 6⟩,
  ⟨9,5,100000000000000,100,.cross 5 6 9 26 6⟩,
  ⟨3,1,100000000000000,100,.cross 1 2 3 1 17⟩,
  ⟨4,1,89768486197653,100,.cross 1 2 4 1 18⟩,
  ⟨5,1,10718036690150,100,.cross 1 2 5 1 11⟩]

def extras : List (Bonus 38) := [
  ⟨10000000000,.transfer 28 7 2⟩,
  ⟨10000000000,.transfer 29 8 2⟩,
  ⟨10000000000,.transfer 30 16 8⟩,
  ⟨10000000000,.transfer 31 32 8⟩,
  ⟨17150376356,.transfer 33 17 14⟩,
  ⟨10000000000,.transfer 34 19 33⟩,
  ⟨10000000000,.transfer 35 36 13⟩,
  ⟨15699093422991,.transfer 16 17 15⟩,
  ⟨73201864559814,.transfer 32 18 15⟩,
  ⟨117571891879726,.transfer 36 20 16⟩,
  ⟨10000000000,.transfer 37 24 19⟩]

def pivots : List (Pivot) := []

def book : Plan 38 := ⟨[2,4,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 11071005443
  | 1,1 => 7354863299
  | 2,1 => 448210662
  | 2,2 => 18539285626
  | 3,1 => 699137576
  | 3,2 => -10380171227
  | 3,3 => 16300216038
  | 4,1 => -8213084174
  | 4,2 => -1679976607
  | 4,3 => -14939361905
  | 4,4 => 19185496040
  | 5,1 => -9340063533
  | 5,2 => 372552287
  | 5,3 => 718919497
  | 5,4 => -3385909684
  | 5,5 => 24391074047
  | 6,1 => 1734912108
  | 6,2 => 776336068
  | 6,3 => 762160955
  | 6,4 => 1473029475
  | 6,5 => -8669439973
  | 6,6 => 17556710299
  | 7,1 => 448210662
  | 7,2 => -3467060111
  | 7,3 => -2892543668
  | 7,4 => -3730977757
  | 7,5 => -3949976129
  | 7,6 => -12346461428
  | 7,7 => 13953723176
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [2,4,4])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 2 = Real.pi/3 at ha
  change p.t 6 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R6
