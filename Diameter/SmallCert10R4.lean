module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R32

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R4

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (31707369751567/100000000000000)
  | 2 => Box.pi / Box.exactRat 3
  | 3 => Box.exactRat (177732140487753/100000000000000)
  | 4 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 5 => Box.exactRat (218481990093299/100000000000000)
  | 6 => Box.exactRat (237476878678070/100000000000000)
  | 7 => Box.exactRat (261799387799149/100000000000000)
  | 8 => Box.exactRat (286121896920228/100000000000000)
  | 9 => Box.exactRat (305116785505000/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 7)
  | 1 => some 0
  | 3 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | 9 => some 6
  | _ => none

def keys (i : Fin 38) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[1],true,false⟩
  | 2 => ⟨[1,4],false,false⟩
  | 3 => ⟨[4],true,false⟩
  | 4 => ⟨[2,3],true,true⟩
  | 5 => ⟨[1,4,5],false,false⟩
  | 6 => ⟨[4,5],true,false⟩
  | 7 => ⟨[1,4,5,6],false,false⟩
  | 8 => ⟨[4,5,6],true,false⟩
  | 9 => ⟨[4,5,6,7],true,false⟩
  | 10 => ⟨[4,5,6,7,8],true,false⟩
  | 11 => ⟨[5],true,false⟩
  | 12 => ⟨[5,6],true,false⟩
  | 13 => ⟨[5,6,7],true,false⟩
  | 14 => ⟨[5,6,7,8],true,false⟩
  | 15 => ⟨[5,6,7,8,9],true,false⟩
  | 16 => ⟨[6],true,false⟩
  | 17 => ⟨[6,7],true,false⟩
  | 18 => ⟨[6,7,8],true,false⟩
  | 19 => ⟨[6,7,8,9],true,false⟩
  | 20 => ⟨[7],true,false⟩
  | 21 => ⟨[7,8],true,false⟩
  | 22 => ⟨[7,8,9],true,false⟩
  | 23 => ⟨[2,7,8,9],false,false⟩
  | 24 => ⟨[2],true,false⟩
  | 25 => ⟨[0,1],true,true⟩
  | 26 => ⟨[8],true,false⟩
  | 27 => ⟨[8,9],true,false⟩
  | 28 => ⟨[2,8,9],false,false⟩
  | 29 => ⟨[9],true,false⟩
  | 30 => ⟨[2,9],false,false⟩
  | 31 => ⟨[3],true,false⟩
  | 32 => ⟨[0,3],false,false⟩
  | 33 => ⟨[4,5,6,7,8,9],true,true⟩
  | 34 => ⟨[1,4,5,6,7],false,false⟩
  | 35 => ⟨[1,4,5,6,7,8],false,false⟩
  | 36 => ⟨[2,5,6,7,8,9],false,false⟩
  | 37 => ⟨[2,6,7,8,9],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 0

def f : Frame 7 38 := ⟨ref,free,coord,keys⟩

def rows : List (Row 38) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 1 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,4] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨6,1,100000000000000,100,.arc [1,4,5] [1] 5 [⟨1,6,4,[(1,1),(6,1),(4,1)],3,[]⟩]⟩,
  ⟨7,1,75018405654150,100,.arc [1,4,5,6] [1] 7 [⟨1,8,4,[(1,1),(8,1),(4,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 3 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 6 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 8 []⟩,
  ⟨8,4,100000000000000,100,.arc [4,5,6,7] [] 9 []⟩,
  ⟨9,4,100000000000000,100,.arc [4,5,6,7,8] [] 10 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 11 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 12 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 13 []⟩,
  ⟨9,5,100000000000000,100,.arc [5,6,7,8] [] 14 []⟩,
  ⟨5,2,100000000000000,100,.arc [5,6,7,8,9] [] 15 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 16 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 17 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 18 []⟩,
  ⟨6,2,100000000000000,100,.arc [6,7,8,9] [] 19 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 20 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 21 []⟩,
  ⟨7,2,100000000000000,100,.arc [7,8,9] [] 22 []⟩,
  ⟨7,3,75018405654150,100,.arc [7,8,9,12] [3] 23 [⟨22,24,25,[(22,1),(24,1),(25,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 26 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9] [] 27 []⟩,
  ⟨8,3,100000000000000,100,.arc [8,9,12] [2] 28 [⟨27,24,25,[(27,1),(24,1),(25,1)],3,[]⟩]⟩,
  ⟨9,2,100000000000000,100,.arc [9] [] 29 []⟩,
  ⟨9,3,100000000000000,100,.arc [9,12] [1] 30 [⟨29,24,25,[(29,1),(24,1),(25,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 24 []⟩,
  ⟨3,0,100000000000000,100,.arc [3] [] 31 []⟩,
  ⟨3,1,100000000000000,100,.arc [3,10] [1] 32 [⟨31,0,33,[(31,1),(0,1),(33,1)],3,[]⟩]⟩,
  ⟨7,1,24981594345850,100,.cross 7 10 11 22 0⟩,
  ⟨8,1,100000000000000,100,.cross 8 10 11 27 0⟩,
  ⟨9,1,100000000000000,100,.cross 9 10 11 29 0⟩,
  ⟨5,3,100000000000000,100,.cross 3 4 5 31 3⟩,
  ⟨6,3,100000000000000,100,.cross 3 4 6 31 6⟩,
  ⟨7,3,24981594345850,100,.cross 3 4 7 31 8⟩]

def extras : List (Bonus 38) := [
  ⟨10000000000,.transfer 34 20 7⟩,
  ⟨10000000000,.transfer 35 21 7⟩,
  ⟨10000000000,.transfer 36 23 12⟩,
  ⟨10000000000,.transfer 37 23 16⟩]

def pivots : List (Pivot) := []

def book : Plan 38 := ⟨[2,2,6],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 19169731948
  | 1,1 => 14252906790
  | 2,1 => -6289979346
  | 2,2 => 12789898819
  | 3,1 => -3521433068
  | 3,2 => -1691425163
  | 3,3 => 37769250312
  | 4,1 => -3625343056
  | 4,2 => -1635336406
  | 4,3 => -10632457125
  | 4,4 => 30059863689
  | 5,1 => -2557116895
  | 5,2 => -4107191304
  | 5,3 => -4290366447
  | 5,4 => -11688632231
  | 5,5 => 27661139691
  | 6,1 => 132432338
  | 6,2 => -3974908692
  | 6,3 => -2419190408
  | 6,4 => -5281672242
  | 6,5 => -13660185237
  | 6,6 => 28218705585
  | 7,1 => 36244155
  | 7,2 => -3906417322
  | 7,3 => -1838085834
  | 7,4 => -3689783096
  | 7,5 => -7702448491
  | 7,6 => -18807797924
  | 7,7 => 31566790062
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [2,2,6])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 2 = Real.pi/3 at ha
  change p.t 4 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert10R4
