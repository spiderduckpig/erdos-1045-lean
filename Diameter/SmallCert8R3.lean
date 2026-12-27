module

public import Diameter.SmallBound
import Diameter.SmallCert8R2

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert8R3

open Sine

def ref : ℕ → Box
  | 0 => 0
  | 1 => Box.exactRat (39556807361975/100000000000000)
  | 2 => Box.pi / Box.exactRat 3
  | 3 => Box.exactRat (169882702877344/100000000000000)
  | 4 => Box.exactRat 2 * Box.pi / Box.exactRat 3
  | 5 => Box.exactRat (227813189182259/100000000000000)
  | 6 => Box.exactRat (261799387799149/100000000000000)
  | 7 => Box.exactRat (295785586416040/100000000000000)
  | _ => Box.pi

def coord : ℕ → Option (Fin 5)
  | 1 => some 0
  | 3 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | _ => none

def keys (i : Fin 23) : Key :=
  match i.val with
  | 0 => ⟨[0],true,false⟩
  | 1 => ⟨[1],true,false⟩
  | 2 => ⟨[1,4],false,false⟩
  | 3 => ⟨[4],true,false⟩
  | 4 => ⟨[2,3],true,true⟩
  | 5 => ⟨[1,4,5],false,false⟩
  | 6 => ⟨[4,5],true,false⟩
  | 7 => ⟨[4,5,6],true,false⟩
  | 8 => ⟨[5],true,false⟩
  | 9 => ⟨[5,6],true,false⟩
  | 10 => ⟨[5,6,7],true,false⟩
  | 11 => ⟨[2,5,6,7],false,false⟩
  | 12 => ⟨[2],true,false⟩
  | 13 => ⟨[0,1],true,true⟩
  | 14 => ⟨[6],true,false⟩
  | 15 => ⟨[6,7],true,false⟩
  | 16 => ⟨[2,6,7],false,false⟩
  | 17 => ⟨[7],true,false⟩
  | 18 => ⟨[2,7],false,false⟩
  | 19 => ⟨[3],true,false⟩
  | 20 => ⟨[0,3],false,false⟩
  | 21 => ⟨[4,5,6,7],true,true⟩
  | 22 => ⟨[1,4,5,6],false,false⟩
  | _ => ⟨[],false,false⟩

def free (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | _ => 0

def f : Frame 5 23 := ⟨ref,free,coord,keys⟩

def rows : List (Row 23) := [
  ⟨1,0,100000000000000,100,.arc [0] [] 0 []⟩,
  ⟨4,1,100000000000000,100,.arc [1] [] 1 []⟩,
  ⟨5,1,87806997263009,100,.arc [1,4] [1] 2 [⟨1,3,4,[(1,1),(3,1),(4,1)],3,[]⟩]⟩,
  ⟨6,1,516831556,100,.arc [1,4,5] [1] 5 [⟨1,6,4,[(1,1),(6,1),(4,1)],3,[]⟩]⟩,
  ⟨5,4,100000000000000,100,.arc [4] [] 3 []⟩,
  ⟨6,4,100000000000000,100,.arc [4,5] [] 6 []⟩,
  ⟨7,4,100000000000000,100,.arc [4,5,6] [] 7 []⟩,
  ⟨6,5,100000000000000,100,.arc [5] [] 8 []⟩,
  ⟨7,5,100000000000000,100,.arc [5,6] [] 9 []⟩,
  ⟨5,2,100000000000000,100,.arc [5,6,7] [] 10 []⟩,
  ⟨5,3,456303492,100,.arc [5,6,7,10] [3] 11 [⟨10,12,13,[(10,1),(12,1),(13,1)],3,[]⟩]⟩,
  ⟨7,6,100000000000000,100,.arc [6] [] 14 []⟩,
  ⟨6,2,100000000000000,100,.arc [6,7] [] 15 []⟩,
  ⟨6,3,516831556,100,.arc [6,7,10] [2] 16 [⟨15,12,13,[(15,1),(12,1),(13,1)],3,[]⟩]⟩,
  ⟨7,2,100000000000000,100,.arc [7] [] 17 []⟩,
  ⟨7,3,63983629659606,100,.arc [7,10] [1] 18 [⟨17,12,13,[(17,1),(12,1),(13,1)],3,[]⟩]⟩,
  ⟨3,2,100000000000000,100,.arc [2] [] 12 []⟩,
  ⟨3,0,100000000000000,100,.arc [3] [] 19 []⟩,
  ⟨3,1,100000000000000,100,.arc [3,8] [1] 20 [⟨19,0,21,[(19,1),(0,1),(21,1)],3,[]⟩]⟩,
  ⟨5,1,12193002736991,100,.cross 5 8 9 10 0⟩,
  ⟨6,1,99999483168444,100,.cross 6 8 9 15 0⟩,
  ⟨7,1,100000000000000,100,.cross 7 8 9 17 0⟩,
  ⟨5,3,99999543696508,100,.cross 3 4 5 19 3⟩,
  ⟨6,3,99999483168444,100,.cross 3 4 6 19 6⟩,
  ⟨7,3,36016370340394,100,.cross 3 4 7 19 7⟩]

def extras : List (Bonus 23) := [
  ⟨1000000000,.transfer 22 7 1⟩]

def pivots : List (Pivot) := []

def book : Plan 23 := ⟨[2,2,4],100000000000000,rows,extras,pivots⟩

def factor : ℕ → ℕ → ℤ
  | 0,0 => 8073616089
  | 1,1 => 11799906508
  | 2,1 => -6219916356
  | 2,2 => 8194748666
  | 3,1 => -4122031470
  | 3,2 => -2947613643
  | 3,3 => 24192835528
  | 4,1 => 515462061
  | 4,2 => 1133474058
  | 4,3 => -7846767675
  | 4,4 => 20382851623
  | 5,1 => 125744720
  | 5,2 => -3755307087
  | 5,3 => -3933303578
  | 5,4 => -10890200800
  | 5,5 => 21410285443
  | _,_ => 0

def Z (i : Option (Fin 5)) (j : Fin 6) : ℤ :=
  factor (i.elim 0 (fun a => a.val+1)) j.val

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

theorem passed : f.verified book = true := by decide +kernel

theorem negative : (f.budget book).losing (boxLevel 8 (22350/100000)) Z 10000000000 = true := by
  decide +kernel

theorem exclude {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [2,2,4])
    (hi : Function.Injective z) : F p.slotsFn < level 8 ((22350/100000:ℚ):ℝ) := by
  refine f.exclude book p hc hi (f.fits_of ?_) rfl rfl passed negative
  obtain ⟨ha,hb⟩ := Frame.triangle p hc rfl
  change p.t 2 = Real.pi/3 at ha
  change p.t 4 = 2*Real.pi/3 at hb
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end,free,ha,hb]

end Erdos1045.Small.Cert8R3
