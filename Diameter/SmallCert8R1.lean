module

public import Diameter.SmallBound
import Diameter.BuildAfterStationaryGrid

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert8R1

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.pi / Box.exactRat 3
  | 2 => Box.exactRat (181988161045728/100000000000000)
  | 3 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 4 => Box.exactRat (221355909719271/100000000000000)
  | 5 => Box.exactRat (245648975388601/100000000000000)
  | 6 => Box.exactRat (275113969148251/100000000000000)
  | 7 => Box.exactRat (300988307559654/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 5)
  | 2 => some 0
  | 4 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | _ => none

def keys (i : Fin 21) : Key :=
  match i.val with
  | 0 => ⟨[3],true,false⟩
  | 1 => ⟨[3,4],true,false⟩
  | 2 => ⟨[3,4,5],true,false⟩
  | 3 => ⟨[3,4,5,6],true,false⟩
  | 4 => ⟨[4],true,false⟩
  | 5 => ⟨[4,5],true,false⟩
  | 6 => ⟨[4,5,6],true,false⟩
  | 7 => ⟨[4,5,6,7],true,false⟩
  | 8 => ⟨[5],true,false⟩
  | 9 => ⟨[5,6],true,false⟩
  | 10 => ⟨[5,6,7],true,false⟩
  | 11 => ⟨[6],true,false⟩
  | 12 => ⟨[6,7],true,false⟩
  | 13 => ⟨[7],true,false⟩
  | 14 => ⟨[1,7],false,false⟩
  | 15 => ⟨[1],true,false⟩
  | 16 => ⟨[0],true,true⟩
  | 17 => ⟨[2],true,false⟩
  | 18 => ⟨[1,4,5,6,7],false,false⟩
  | 19 => ⟨[1,5,6,7],false,false⟩
  | 20 => ⟨[1,6,7],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | _ => 0

def f : Frame 5 21 := ⟨ref,free,coord,keys⟩

def rows : List (Row 21) := [
  ⟨4,3,100000000000000,100,.arc [3] [] 0 []⟩,
  ⟨5,3,100000000000000,100,.arc [3,4] [] 1 []⟩,
  ⟨6,3,100000000000000,100,.arc [3,4,5] [] 2 []⟩,
  ⟨7,3,100000000000000,100,.arc [3,4,5,6] [] 3 []⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 4 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 5 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 6 []⟩,
  ⟨4,1,100000000000000,100,.arc [4,5,6,7] [] 7 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 8 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 9 []⟩,
  ⟨5,1,100000000000000,100,.arc [5,6,7] [] 10 []⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 11 []⟩,
  ⟨6,1,100000000000000,100,.arc [6,7] [] 12 []⟩,
  ⟨7,1,100000000000000,100,.arc [7] [] 13 []⟩,
  ⟨7,2,1395164821,100,.arc [7,9] [1] 14 [⟨13,15,16,[(13,1),(15,1),(16,1)],3,[]⟩]⟩,
  ⟨2,1,100000000000000,100,.arc [1] [] 15 []⟩,
  ⟨2,0,100000000000000,100,.arc [2] [] 17 []⟩,
  ⟨4,2,100000000000000,100,.cross 2 3 4 17 0⟩,
  ⟨5,2,100000000000000,100,.cross 2 3 5 17 1⟩,
  ⟨6,2,100000000000000,100,.cross 2 3 6 17 2⟩,
  ⟨7,2,99998604835179,100,.cross 2 3 7 17 3⟩]

def extras : List (Bonus 21) := [
  ⟨1000000000,.transfer 18 15 7⟩,
  ⟨1000000000,.transfer 19 15 10⟩,
  ⟨1000000000,.transfer 20 14 11⟩]

def pivots : List (Pivot) := []

def book : Plan 21 := ⟨[1,2,5],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 17596695066
  | 1,1 => 7180747734
  | 2,1 => 82842418
  | 2,2 => 32962383374
  | 3,1 => 302897201
  | 3,2 => -8803812145
  | 3,3 => 26785179647
  | 4,1 => 683810791
  | 4,2 => -3416118928
  | 4,3 => -9766126057
  | 4,4 => 25639519962
  | 5,1 => 1129483661
  | 5,2 => -2118962243
  | 5,3 => -4765844946
  | 5,4 => -12639741686
  | 5,5 => 28284099720
  | _,_ => 0

def Z (i : Option (Fin 5)) (j : Fin 6) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

theorem passed : f.verified book = true := by decide +kernel

theorem negative : (f.budget book).losing (boxLevel 8 (22350/100000)) Z 10000000000 = true := by
  decide +kernel

theorem exclude {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,2,5])
    (hi : Function.Injective z) : F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ) := by
  refine f.exclude book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at ha
  change p.t 3 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert8R1
