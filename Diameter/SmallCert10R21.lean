module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R20

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R21

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (37492198992198/100000000000000)
  | 2 => Box.exactRat (65195722130755/100000000000000)
  | 3 => Box.exactRat (92438384091763/100000000000000)
  | 4 => Box.exactRat (131098633842624/100000000000000)
  | 5 => Box.exactRat (173150420753007/100000000000000)
  | 6 => Box.exactRat (201055632039873/100000000000000)
  | 7 => Box.exactRat (233810872549465/100000000000000)
  | 8 => Box.exactRat (255315225448832/100000000000000)
  | 9 => Box.exactRat (277981494054994/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 9)
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | 6 => some 5
  | 7 => some 6
  | 8 => some 7
  | 9 => some 8
  | _ => none

def keys (i : Fin 40) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[0,3],false,false⟩
  | 2 => ⟨[3],true,false⟩
  | 3 => ⟨[1,2],true,false⟩
  | 4 => ⟨[3,4],true,false⟩
  | 5 => ⟨[3,4,8],false,false⟩
  | 6 => ⟨[8],true,false⟩
  | 7 => ⟨[5,6,7],true,false⟩
  | 8 => ⟨[4],true,false⟩
  | 9 => ⟨[4,8],false,false⟩
  | 10 => ⟨[4,8,9],false,false⟩
  | 11 => ⟨[8,9],true,false⟩
  | 12 => ⟨[1,8,9],false,false⟩
  | 13 => ⟨[1],true,false⟩
  | 14 => ⟨[9],true,false⟩
  | 15 => ⟨[1,9],false,false⟩
  | 16 => ⟨[1,2,9],false,false⟩
  | 17 => ⟨[2],true,false⟩
  | 18 => ⟨[2,5],false,false⟩
  | 19 => ⟨[5],true,false⟩
  | 20 => ⟨[2,5,6],false,false⟩
  | 21 => ⟨[5,6],true,false⟩
  | 22 => ⟨[6],true,false⟩
  | 23 => ⟨[6,7],true,false⟩
  | 24 => ⟨[7],true,false⟩
  | 25 => ⟨[0,7],false,false⟩
  | 26 => ⟨[0,3,7],false,false⟩
  | 27 => ⟨[0,3,4],false,false⟩
  | 28 => ⟨[1,4,8,9],false,false⟩
  | 29 => ⟨[1,2,5,9],false,false⟩
  | 30 => ⟨[1,2,5,6,9],false,false⟩
  | 31 => ⟨[1,2,5],false,false⟩
  | 32 => ⟨[1,2,5,6],false,false⟩
  | 33 => ⟨[2,5,6,7],false,false⟩
  | 34 => ⟨[0,6,7],false,false⟩
  | 35 => ⟨[0,3,6,7],false,false⟩
  | 36 => ⟨[3,4,8,9],false,false⟩
  | 37 => ⟨[1,2,8,9],false,false⟩
  | 38 => ⟨[1,2,5,6,7],false,false⟩
  | 39 => ⟨[0,5,6,7],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨3,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,0,91520945276355,100,.arc [0,3] [1] 1 [⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨4,3,100000000000000,100,.arc [3] [] 2 []⟩,
  ⟨8,3,100000000000000,100,.arc [3,4] [] 4 []⟩,
  ⟨9,3,39636256401823,100,.arc [3,4,8] [2] 5 [⟨4,6,7,[(4,1),(6,1),(7,1)],3,[]⟩]⟩,
  ⟨8,4,100000000000000,100,.arc [4] [] 8 []⟩,
  ⟨9,4,100000000000000,100,.arc [4,8] [1] 9 [⟨8,6,7,[(8,1),(6,1),(7,1)],3,[]⟩]⟩,
  ⟨4,1,6719222139,100,.arc [4,8,9] [1] 10 [⟨8,11,7,[(8,1),(11,1),(7,1)],3,[]⟩]⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 6 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 11 []⟩,
  ⟨8,2,100000000000000,100,.arc [8,9,11] [2] 12 [⟨11,13,0,[(11,1),(13,1),(0,1)],3,[]⟩]⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 14 []⟩,
  ⟨9,2,100000000000000,100,.arc [9,11] [1] 15 [⟨14,13,0,[(14,1),(13,1),(0,1)],3,[]⟩]⟩,
  ⟨9,5,42239576937285,100,.arc [9,11,12] [1] 16 [⟨14,3,0,[(14,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 13 []⟩,
  ⟨5,1,100000000000000,100,.arc [1,2] [] 3 []⟩,
  ⟨5,2,100000000000000,100,.arc [2] [] 17 []⟩,
  ⟨6,2,100000000000000,100,.arc [2,5] [1] 18 [⟨17,19,4,[(17,1),(19,1),(4,1)],3,[]⟩]⟩,
  ⟨7,2,100000000000000,100,.arc [2,5,6] [1] 20 [⟨17,21,4,[(17,1),(21,1),(4,1)],3,[]⟩]⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 19 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 21 []⟩,
  ⟨5,0,100000000000000,100,.arc [5,6,7] [] 7 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 22 []⟩,
  ⟨6,0,100000000000000,100,.arc [6,7] [] 23 []⟩,
  ⟨7,0,100000000000000,100,.arc [7] [] 24 []⟩,
  ⟨7,3,100000000000000,100,.arc [7,10] [1] 25 [⟨24,0,11,[(24,1),(0,1),(11,1)],3,[]⟩]⟩,
  ⟨7,4,6425766724,100,.arc [7,10,13] [2,1] 26 [⟨25,2,3,[(25,1),(2,1),(3,1)],3,[]⟩,⟨24,0,11,[(24,1),(0,1),(11,1)],3,[]⟩,⟨24,2,11,[(24,1),(2,1),(11,1),(0,2),(3,2)],5,[]⟩]⟩,
  ⟨8,0,246688710965819,100,.arc [0,3,4] [1] 27 [⟨0,4,3,[(0,1),(4,1),(3,1)],3,[]⟩]⟩,
  ⟨4,0,8479054723645,100,.cross 4 5 8 8 7⟩,
  ⟨9,3,60363743598177,100,.cross 9 10 11 14 0⟩,
  ⟨4,1,99993280777861,100,.cross 1 3 4 3 2⟩,
  ⟨4,2,100000000000000,100,.cross 2 3 4 17 2⟩,
  ⟨9,5,57760423062715,100,.cross 5 8 9 7 6⟩,
  ⟨9,6,100000000000000,100,.cross 6 8 9 23 6⟩,
  ⟨9,7,100000000000000,100,.cross 7 8 9 24 6⟩,
  ⟨6,1,100000000000000,100,.cross 6 8 10 23 11⟩,
  ⟨7,1,100000000000000,100,.cross 7 8 10 24 11⟩,
  ⟨2,0,100000000000000,100,.cross 0 1 2 0 13⟩,
  ⟨6,3,100000000000000,100,.cross 3 5 6 4 19⟩,
  ⟨6,4,100000000000000,100,.cross 4 5 6 8 19⟩,
  ⟨7,4,99993574233276,100,.cross 4 5 7 8 21⟩]

def extras : List (Bonus 40) := [
  ⟨35370115840361,.transfer 4 8 2⟩,
  ⟨221484141669436,.transfer 28 15 9⟩,
  ⟨18695591299324,.transfer 29 19 16⟩,
  ⟨55436116993157,.transfer 30 21 16⟩,
  ⟨10000000000,.transfer 31 19 3⟩,
  ⟨28991175451635,.transfer 32 21 3⟩,
  ⟨55429867858034,.transfer 18 19 17⟩,
  ⟨10000000000,.transfer 33 24 20⟩,
  ⟨10251741763838,.transfer 7 23 19⟩,
  ⟨17667899878,.transfer 34 25 22⟩,
  ⟨10000000000,.transfer 35 23 1⟩,
  ⟨10000000000,.transfer 36 14 5⟩,
  ⟨10000000000,.transfer 37 17 12⟩,
  ⟨10000000000,.transfer 38 24 32⟩,
  ⟨10000000000,.transfer 39 34 19⟩]

def pivots : List (Pivot) := [
  ⟨5520734783991,3,0⟩]

def book : Plan 40 := ⟨[1,2,2,3,2],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 7159851040
  | 1,0 => 4868024321
  | 1,1 => 21857633326
  | 2,1 => -12945559219
  | 2,2 => 18126404799
  | 3,0 => -8692300984
  | 3,1 => -5533693105
  | 3,2 => -16437576095
  | 3,3 => 8180227781
  | 4,1 => 4803493244
  | 4,2 => 925641040
  | 4,3 => -7124713684
  | 4,4 => 8145256385
  | 5,0 => 9531194538
  | 5,1 => 813474300
  | 5,2 => 12900429617
  | 5,3 => -404824647
  | 5,4 => -10847284257
  | 5,5 => 4982332232
  | 6,1 => -203941873
  | 6,2 => -6835611249
  | 6,3 => 2440671634
  | 6,4 => 3362953021
  | 6,5 => -489556876
  | 6,6 => 16187627185
  | 7,1 => -4049289271
  | 7,2 => -5785484154
  | 7,3 => -5779224815
  | 7,4 => -958837578
  | 7,5 => -1379438225
  | 7,6 => -14070065336
  | 7,7 => 16609779506
  | 8,0 => -4361186152
  | 8,1 => 8490559412
  | 8,2 => 993223274
  | 8,3 => 5191876337
  | 8,4 => 7489426294
  | 8,5 => -2458854869
  | 8,6 => -3519226305
  | 8,7 => -16824434105
  | 8,8 => 12092013011
  | 9,1 => 1036413718
  | 9,2 => 500756008
  | 9,3 => -2288190390
  | 9,4 => -4612497144
  | 9,5 => -1490311910
  | 9,6 => 1385861230
  | 9,7 => -110529413
  | 9,8 => -10496795371
  | 9,9 => 13039148227
  | _,_ => 0

def Z (i : Option (Fin 9)) (j : Fin 10) : ℤ :=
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
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 6) = true ∧
    lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 7) = true := by
  decide +kernel

theorem row9 : lowerRow ((f.budget book).aug (boxLevel 10 (22469/100000))) Z 10000000000 100000000000000 BForm.number (some 8) = true := by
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
    · exact row6.2.1
    · exact row6.2.2
    · exact row9


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,2,3,2])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R21
