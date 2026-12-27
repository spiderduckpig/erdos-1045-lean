module

public import Diameter.GraphMatrixLower
import Diameter.SmallCert10R12

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R13

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (38565984994340/100000000000000)
  | 2 => Box.exactRat (67184588140245/100000000000000)
  | 3 => Box.exactRat (101544809058581/100000000000000)
  | 4 => Box.exactRat (138923950301760/100000000000000)
  | 5 => Box.exactRat (170657037641119/100000000000000)
  | 6 => Box.exactRat (207466174130218/100000000000000)
  | 7 => Box.exactRat (231252384040916/100000000000000)
  | 8 => Box.exactRat (252157092039409/100000000000000)
  | 9 => Box.exactRat (285353865646793/100000000000000)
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
  | 1 => ⟨[0,2],false,false⟩
  | 2 => ⟨[2],true,false⟩
  | 3 => ⟨[1],true,false⟩
  | 4 => ⟨[2,3],true,false⟩
  | 5 => ⟨[3],true,false⟩
  | 6 => ⟨[3,7],false,false⟩
  | 7 => ⟨[7],true,false⟩
  | 8 => ⟨[4,5,6],true,false⟩
  | 9 => ⟨[3,7,8],false,false⟩
  | 10 => ⟨[7,8],true,false⟩
  | 11 => ⟨[7,8,9],true,false⟩
  | 12 => ⟨[8],true,false⟩
  | 13 => ⟨[8,9],true,false⟩
  | 14 => ⟨[9],true,false⟩
  | 15 => ⟨[1,9],false,false⟩
  | 16 => ⟨[1,4,9],false,false⟩
  | 17 => ⟨[4],true,false⟩
  | 18 => ⟨[1,4],false,false⟩
  | 19 => ⟨[1,4,5],false,false⟩
  | 20 => ⟨[4,5],true,false⟩
  | 21 => ⟨[5],true,false⟩
  | 22 => ⟨[5,6],true,false⟩
  | 23 => ⟨[6],true,false⟩
  | 24 => ⟨[0,6],false,false⟩
  | 25 => ⟨[0,2,6],false,false⟩
  | 26 => ⟨[0,2,3],false,false⟩
  | 27 => ⟨[2,3,7],false,false⟩
  | 28 => ⟨[2,3,7,8],false,false⟩
  | 29 => ⟨[3,7,8,9],false,false⟩
  | 30 => ⟨[1,8,9],false,false⟩
  | 31 => ⟨[1,4,8,9],false,false⟩
  | 32 => ⟨[1,4,5,8,9],false,false⟩
  | 33 => ⟨[1,4,5,9],false,false⟩
  | 34 => ⟨[0,5,6],false,false⟩
  | 35 => ⟨[0,2,5,6],false,false⟩
  | 36 => ⟨[2,3,7,8,9],false,false⟩
  | 37 => ⟨[1,7,8,9],false,false⟩
  | 38 => ⟨[1,4,5,6],false,false⟩
  | 39 => ⟨[0,4,5,6],false,false⟩
  | _ => ⟨[],false,false⟩

def f : Frame 9 40 := ⟨ref,fun i => i.val+1,coord,keys⟩

def rows : List (Row 40) := [
  ⟨2,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨3,0,100000000000000,100,.arc [0,2] [1] 1 [⟨0,2,3,[(0,1),(2,1),(3,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 2 []⟩,
  ⟨7,2,100000000000000,100,.arc [2,3] [] 4 []⟩,
  ⟨7,3,100000000000000,100,.arc [3] [] 5 []⟩,
  ⟨8,3,100000000000000,100,.arc [3,7] [1] 6 [⟨5,7,8,[(5,1),(7,1),(8,1)],3,[]⟩]⟩,
  ⟨9,3,100000000000000,100,.arc [3,7,8] [1] 9 [⟨5,10,8,[(5,1),(10,1),(8,1)],3,[]⟩]⟩,
  ⟨8,7,100000000000000,100,.arc [7] [] 7 []⟩,
  ⟨9,7,100000000000000,100,.arc [7,8] [] 10 []⟩,
  ⟨7,1,100000000000000,100,.arc [7,8,9] [] 11 []⟩,
  ⟨9,8,100000000000000,100,.arc [8] [] 12 []⟩,
  ⟨8,1,100000000000000,100,.arc [8,9] [] 13 []⟩,
  ⟨9,1,100000000000000,100,.arc [9] [] 14 []⟩,
  ⟨9,4,100000000000000,100,.arc [9,11] [1] 15 [⟨14,3,0,[(14,1),(3,1),(0,1)],3,[]⟩]⟩,
  ⟨9,5,46370594886511,100,.arc [9,11,14] [2,1] 16 [⟨15,17,4,[(15,1),(17,1),(4,1)],3,[]⟩,⟨14,3,0,[(14,1),(3,1),(0,1)],3,[]⟩,⟨14,17,0,[(14,1),(17,1),(0,1),(3,2),(4,2)],5,[]⟩]⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 3 []⟩,
  ⟨5,1,73070510409693,100,.arc [1,4] [1] 18 [⟨3,17,4,[(3,1),(17,1),(4,1)],3,[]⟩]⟩,
  ⟨6,1,7692343950,100,.arc [1,4,5] [1] 19 [⟨3,20,4,[(3,1),(20,1),(4,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 17 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 20 []⟩,
  ⟨4,0,100000000000000,100,.arc [4,5,6] [] 8 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 21 []⟩,
  ⟨5,0,100000000000000,100,.arc [5,6] [] 22 []⟩,
  ⟨6,0,100000000000000,100,.arc [6] [] 23 []⟩,
  ⟨6,2,73237883836952,100,.arc [6,10] [1] 24 [⟨23,0,11,[(23,1),(0,1),(11,1)],3,[]⟩]⟩,
  ⟨6,3,100000000000000,100,.arc [6,10,12] [2,1] 25 [⟨24,2,3,[(24,1),(2,1),(3,1)],3,[]⟩,⟨23,0,11,[(23,1),(0,1),(11,1)],3,[]⟩,⟨23,2,11,[(23,1),(2,1),(11,1),(0,2),(3,2)],5,[]⟩]⟩,
  ⟨7,0,60837426508147,100,.arc [0,2,3] [1] 26 [⟨0,4,3,[(0,1),(4,1),(3,1)],3,[]⟩]⟩,
  ⟨8,2,100000000000000,100,.cross 8 10 11 13 0⟩,
  ⟨9,2,100000000000000,100,.cross 9 10 11 14 0⟩,
  ⟨3,1,100000000000000,100,.cross 1 2 3 3 2⟩,
  ⟨8,4,100000000000000,100,.cross 4 7 8 8 7⟩,
  ⟨8,5,100000000000000,100,.cross 5 7 8 22 7⟩,
  ⟨8,6,100000000000000,100,.cross 6 7 8 23 7⟩,
  ⟨9,5,53629405113489,100,.cross 5 7 9 22 10⟩,
  ⟨9,6,100000000000000,100,.cross 6 7 9 23 10⟩,
  ⟨5,1,26929489590307,100,.cross 5 7 10 22 11⟩,
  ⟨6,1,99992307656050,100,.cross 6 7 10 23 11⟩,
  ⟨5,2,100000000000000,100,.cross 2 4 5 4 17⟩,
  ⟨5,3,100000000000000,100,.cross 3 4 5 5 17⟩,
  ⟨6,2,26762116163048,100,.cross 2 4 6 4 20⟩]

def extras : List (Bonus 40) := [
  ⟨1117635344786,.transfer 4 5 2⟩,
  ⟨10000000000,.transfer 27 6 2⟩,
  ⟨10000000000,.transfer 28 9 2⟩,
  ⟨157328333853698,.transfer 29 13 6⟩,
  ⟨205626328085548,.transfer 29 14 9⟩,
  ⟨49372094607884,.transfer 10 12 7⟩,
  ⟨8082645659881,.transfer 11 13 7⟩,
  ⟨21868550139697,.transfer 13 14 12⟩,
  ⟨158278783977824,.transfer 30 15 12⟩,
  ⟨10000000000,.transfer 31 16 12⟩,
  ⟨10000000000,.transfer 32 33 12⟩,
  ⟨30597818749604,.transfer 15 3 14⟩,
  ⟨17914290787,.transfer 33 21 16⟩,
  ⟨17575673001,.transfer 34 24 21⟩,
  ⟨10000000000,.transfer 35 25 21⟩,
  ⟨10000000000,.transfer 36 29 2⟩,
  ⟨10000000000,.transfer 37 15 10⟩,
  ⟨10000000000,.transfer 38 22 18⟩,
  ⟨10000000000,.transfer 39 34 17⟩]

def pivots : List (Pivot) := [
  ⟨87193298269316,0,4⟩,
  ⟨37424383235803,1,7⟩]

def book : Plan 40 := ⟨[1,1,2,3,3],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 7026381978
  | 1,0 => 3581907479
  | 1,1 => 19677774024
  | 2,0 => -1833724034
  | 2,1 => -17692481745
  | 2,2 => 9794582383
  | 3,1 => 5497747682
  | 3,2 => -13318282573
  | 3,3 => 13739236761
  | 4,0 => -2863191425
  | 4,1 => 6535913144
  | 4,2 => 471188309
  | 4,3 => -15316646505
  | 4,4 => 10828185734
  | 5,1 => -4229506889
  | 5,2 => 1719440407
  | 5,3 => 3558054959
  | 5,4 => -5645201950
  | 5,5 => 15472941530
  | 6,1 => -5309168580
  | 6,2 => -2983331750
  | 6,3 => -4584981700
  | 6,4 => -8212031053
  | 6,5 => -14536857437
  | 6,6 => 5526284966
  | 7,0 => 6569222632
  | 7,1 => 3490789975
  | 7,2 => 2025593173
  | 7,3 => 14260721842
  | 7,4 => 7059425392
  | 7,5 => -1160241625
  | 7,6 => -4907156277
  | 7,7 => 9027862299
  | 8,1 => 3086835231
  | 8,2 => 156333024
  | 8,3 => -4118044683
  | 8,4 => -3249403653
  | 8,5 => 781728187
  | 8,6 => -2967903287
  | 8,7 => -3531058652
  | 8,8 => 8369885557
  | 9,1 => 2591303886
  | 9,2 => -327572531
  | 9,3 => -1714575031
  | 9,4 => -675548527
  | 9,5 => -437136585
  | 9,6 => -710395979
  | 9,7 => -6898310252
  | 9,8 => -5676885310
  | 9,9 => 5272637496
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


theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,2,3,3])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_lower book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R13
