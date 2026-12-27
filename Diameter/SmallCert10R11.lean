module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R10

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R11

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (19889223693353/100000000000000)
  | 2 => Box.exactRat (30900915443172/100000000000000)
  | 3 => Box.exactRat (60301626224581/100000000000000)
  | 4 => Box.exactRat (116888274162367/100000000000000)
  | 5 => Box.exactRat (219096097518144/100000000000000)
  | 6 => Box.exactRat (229349798641066/100000000000000)
  | 7 => Box.exactRat (250010928400052/100000000000000)
  | 8 => Box.exactRat (274723209867655/100000000000000)
  | 9 => Box.exactRat (297805100324228/100000000000000)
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
  | 1 => ⟨[2],true,false⟩
  | 2 => ⟨[2,3],true,false⟩
  | 3 => ⟨[3],true,false⟩
  | 4 => ⟨[5],true,false⟩
  | 5 => ⟨[5,6],true,false⟩
  | 6 => ⟨[5,6,7],true,false⟩
  | 7 => ⟨[6],true,false⟩
  | 8 => ⟨[6,7],true,false⟩
  | 9 => ⟨[6,7,8],true,false⟩
  | 10 => ⟨[6,7,8,9],true,false⟩
  | 11 => ⟨[7],true,false⟩
  | 12 => ⟨[7,8],true,false⟩
  | 13 => ⟨[7,8,9],true,false⟩
  | 14 => ⟨[8],true,false⟩
  | 15 => ⟨[8,9],true,false⟩
  | 16 => ⟨[9],true,false⟩
  | 17 => ⟨[1],true,false⟩
  | 18 => ⟨[4],true,false⟩
  | 19 => ⟨[0,2,3],false,false⟩
  | 20 => ⟨[1,4],false,false⟩
  | 21 => ⟨[0,4],false,false⟩
  | 22 => ⟨[5,6,7,8,9],true,false⟩
  | 23 => ⟨[2,3,5,6,7],false,false⟩
  | 24 => ⟨[2,3,5,6],false,false⟩
  | 25 => ⟨[2,3,5,6,7,8],false,false⟩
  | 26 => ⟨[3,5,6,7],false,false⟩
  | 27 => ⟨[3,5,6],false,false⟩
  | 28 => ⟨[3,5,6,7,8],false,false⟩
  | 29 => ⟨[3,5,6,7,8,9],false,false⟩
  | 30 => ⟨[5,6,7,8],true,false⟩
  | 31 => ⟨[1,6,7,8,9],false,false⟩
  | 32 => ⟨[1,8,9],false,false⟩
  | 33 => ⟨[1,7,8,9],false,false⟩
  | 34 => ⟨[2,3,5,6,7,8,9],false,false⟩
  | 35 => ⟨[1,5,6,7,8,9],false,false⟩
  | 36 => ⟨[0,2],false,false⟩
  | 37 => ⟨[2,3,5],false,false⟩
  | 38 => ⟨[3,5],false,false⟩
  | 39 => ⟨[1,9],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 1 []⟩,
  ⟨5,2,100000000000000,100,.arc [2,3] [] 2 []⟩,
  ⟨5,3,100000000000000,100,.arc [3] [] 3 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 4 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 5 []⟩,
  ⟨8,5,100000000000000,100,.arc [5,6,7] [] 6 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 7 []⟩,
  ⟨8,6,100000000000000,100,.arc [6,7] [] 8 []⟩,
  ⟨9,6,100000000000000,100,.arc [6,7,8] [] 9 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7,8,9] [] 10 []⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 11 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 12 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 13 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 14 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 15 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 16 []⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 17 []⟩,
  ⟨4,0,100000000000000,100,.arc [4] [] 18 []⟩,
  ⟨5,0,933515496669918,100,.arc [0,2,3] [1] 19 [⟨0,2,17,[(0,1),(2,1),(17,1)],3,[]⟩]⟩,
  ⟨1,0,411312891642288,100,.arc [1,4] [1] 20 [⟨17,18,2,[(17,1),(18,1),(2,1)],3,[]⟩]⟩,
  ⟨4,2,216385156044803,100,.arc [4,10] [1] 21 [⟨18,0,22,[(18,1),(0,1),(22,1)],3,[]⟩]⟩,
  ⟨3,0,100000000000000,0,.arc [0,2] [1] 36 [⟨0,1,17,[(0,1),(1,1),(17,1)],3,[]⟩]⟩,
  ⟨6,2,100000000000000,0,.arc [2,3,5] [2] 37 [⟨2,4,18,[(2,1),(4,1),(18,1)],3,[]⟩]⟩,
  ⟨7,2,75044251906991,0,.arc [2,3,5,6] [2] 24 [⟨2,5,18,[(2,1),(5,1),(18,1)],3,[]⟩]⟩,
  ⟨6,3,100000000000000,0,.arc [3,5] [1] 38 [⟨3,4,18,[(3,1),(4,1),(18,1)],3,[]⟩]⟩,
  ⟨7,3,100000000000000,0,.arc [3,5,6] [1] 27 [⟨3,5,18,[(3,1),(5,1),(18,1)],3,[]⟩]⟩,
  ⟨8,4,85943868666327,0,.arc [8,9,11] [2] 32 [⟨15,17,0,[(15,1),(17,1),(0,1)],3,[]⟩]⟩,
  ⟨9,4,67876966942090,0,.arc [9,11] [1] 39 [⟨16,17,0,[(16,1),(17,1),(0,1)],3,[]⟩]⟩,
  ⟨7,2,24955748093009,60,.cross 7 10 11 13 0⟩,
  ⟨8,2,100000000000000,60,.cross 8 10 11 15 0⟩,
  ⟨9,2,100000000000000,60,.cross 9 10 11 16 0⟩,
  ⟨3,1,100000000000000,30,.cross 1 2 3 17 1⟩,
  ⟨5,1,100000000000000,30,.cross 1 2 4 17 2⟩,
  ⟨6,4,100000000000000,30,.cross 4 5 6 18 4⟩,
  ⟨7,4,100000000000000,0,.cross 4 5 7 18 5⟩,
  ⟨8,4,14056131333673,0,.cross 4 5 8 18 6⟩,
  ⟨9,4,32123033057910,0,.cross 4 5 9 18 30⟩,
  ⟨8,3,100000000000000,0,.trivial⟩,
  ⟨9,3,100000000000000,0,.trivial⟩,
  ⟨9,5,100000000000000,0,.trivial⟩]

def extras : List (Bonus 40) := [
  ⟨151941779760223,.transfer 2 3 1⟩,
  ⟨10000000000,.transfer 23 11 24⟩,
  ⟨10000000000,.transfer 25 12 24⟩,
  ⟨10000000000,.transfer 26 11 27⟩,
  ⟨10000000000,.transfer 28 12 27⟩,
  ⟨10000000000,.transfer 29 13 27⟩,
  ⟨10000000000,.transfer 30 14 6⟩,
  ⟨39982633499137,.transfer 22 10 4⟩,
  ⟨8954173029649,.transfer 22 15 6⟩,
  ⟨43635784482107,.transfer 8 11 7⟩,
  ⟨10000000000,.transfer 31 32 8⟩,
  ⟨37081225521223,.transfer 12 14 11⟩,
  ⟨148074709165565,.transfer 13 15 11⟩,
  ⟨10000000000,.transfer 33 32 11⟩,
  ⟨116184403343450,.transfer 34 13 24⟩,
  ⟨180665205308920,.transfer 35 32 6⟩]

def pivots : List (Pivot) := [
  ⟨257986698652637,3,6⟩,
  ⟨393410157521107,3,7⟩]

def book : Plan 40 := ⟨[1,1,2,1,5],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 17623308944
  | 1,0 => 4219940638
  | 1,1 => 38000109320
  | 2,0 => -2819501895
  | 2,1 => -27461574371
  | 2,2 => 16187766501
  | 3,0 => -3127804708
  | 3,1 => 2318076853
  | 3,2 => -8099704011
  | 3,3 => 13918656283
  | 4,0 => -6259126575
  | 4,1 => 5586746306
  | 4,2 => -11054242353
  | 4,3 => -15738586308
  | 4,4 => 8310388578
  | 5,0 => 23941897620
  | 5,1 => -2965426252
  | 5,2 => 8234611570
  | 5,3 => 17334777232
  | 5,4 => -978932547
  | 5,5 => 23815196173
  | 6,0 => -6675844042
  | 6,1 => 741439800
  | 6,2 => -2110548458
  | 6,3 => -6676742016
  | 6,4 => -10190211342
  | 6,5 => -21956475497
  | 6,6 => 26907911974
  | 7,0 => -5994475480
  | 7,1 => 677758640
  | 7,2 => -87885523
  | 7,3 => -4354470610
  | 7,4 => -8195302478
  | 7,5 => -1995654779
  | 7,6 => -17788220564
  | 7,7 => 21278777391
  | 8,0 => 1183107767
  | 8,1 => -11300673
  | 8,2 => -34861037
  | 8,3 => 247279434
  | 8,4 => 1321152487
  | 8,5 => -1480022257
  | 8,6 => -7660634733
  | 8,7 => -5846982781
  | 8,8 => 18935968981
  | 9,0 => 1912812613
  | 9,1 => 2363506507
  | 9,2 => -1682452337
  | 9,3 => -942998449
  | 9,4 => -4171632611
  | 9,5 => -532455167
  | 9,6 => -5088109071
  | 9,7 => -13931131511
  | 9,8 => -19611445831
  | 9,9 => 20407468900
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,2,1,5])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R11
