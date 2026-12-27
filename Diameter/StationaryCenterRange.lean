module

public import Diameter.StationaryCenter
public import Diameter.StationaryCenter48
public import Diameter.StationaryCenter50
public import Diameter.StationaryCenter52
public import Diameter.StationaryCenter54
public import Diameter.StationaryCenter56
public import Diameter.StationaryCenter58
public import Diameter.StationaryCenter60
public import Diameter.StationaryCenter62
public import Diameter.StationaryCenter64
public import Diameter.StationaryCenter66
public import Diameter.StationaryCenter68
public import Diameter.StationaryCenter70
public import Diameter.StationaryCenter72
public import Diameter.StationaryCenter74
public import Diameter.StationaryCenter76
public import Diameter.StationaryCenter78
public import Diameter.StationaryCenter80
public import Diameter.StationaryCenter82
public import Diameter.StationaryCenter84
public import Diameter.StationaryCenter86
public import Diameter.StationaryCenter88
public import Diameter.StationaryCenter90
public import Diameter.StationaryCenter92
public import Diameter.StationaryCenter94
public import Diameter.StationaryCenter96
public import Diameter.StationaryCenter98
public import Diameter.StationaryCenter100
public import Diameter.StationaryCenter102
public import Diameter.StationaryCenter104
public import Diameter.StationaryCenter106
public import Diameter.StationaryCenter108
public import Diameter.StationaryCenter110
public import Diameter.StationaryCenter112
public import Diameter.StationaryCenter114
public import Diameter.StationaryCenter116
public import Diameter.StationaryCenter118
public import Diameter.StationaryCenter120
public import Diameter.StationaryCenter122
public import Diameter.StationaryCenter124
public import Diameter.StationaryCenter126
import Diameter.BuildAfterGraphCanonical

/-! # The grid proposals used by the larger finite orders -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Grid Metric

structure Proposal (m : ℕ) [NeZero m] where
  center : Input (2*m)
  directions : Directions (2*m)
  edges : Edges (2*m)
  edges_eq : edges = Word.endpoints (Word.canonical m)
  weights_checked : checkPositive center = true

namespace Proposal

variable {m : ℕ} [NeZero m] (p : Proposal m)

theorem positive {x : State (2*m)} (hx : x ∈ closedBall (decode p.center) radius)
    (i : Fin (2*m)) : 0 < weights x i :=
  weights_positive hx p.weights_checked i

def Realized : Prop := ∃ r : Selected m, r.center = p.center

theorem unique (r q : Selected m) (hr : r.center = p.center) (hq : q.center = p.center) :
    r.root = q.root := r.root_eq_of_center_eq (hr.trans hq.symm)

theorem unique_value (r q : Selected m) (hr : r.center = p.center) (hq : q.center = p.center) :
    r.value = q.value := r.value_eq_of_center_eq (hr.trans hq.symm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
def choose (m : ℕ) [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 63) : Proposal m :=
  if h : m = 24 then by
    subst m
    exact ⟨Order48.center,Order48.directions,Order48.edges,Order48.edges_eq,Order48.weights_checked⟩
  else
  if h : m = 25 then by
    subst m
    exact ⟨Order50.center,Order50.directions,Order50.edges,Order50.edges_eq,Order50.weights_checked⟩
  else
  if h : m = 26 then by
    subst m
    exact ⟨Order52.center,Order52.directions,Order52.edges,Order52.edges_eq,Order52.weights_checked⟩
  else
  if h : m = 27 then by
    subst m
    exact ⟨Order54.center,Order54.directions,Order54.edges,Order54.edges_eq,Order54.weights_checked⟩
  else
  if h : m = 28 then by
    subst m
    exact ⟨Order56.center,Order56.directions,Order56.edges,Order56.edges_eq,Order56.weights_checked⟩
  else
  if h : m = 29 then by
    subst m
    exact ⟨Order58.center,Order58.directions,Order58.edges,Order58.edges_eq,Order58.weights_checked⟩
  else
  if h : m = 30 then by
    subst m
    exact ⟨Order60.center,Order60.directions,Order60.edges,Order60.edges_eq,Order60.weights_checked⟩
  else
  if h : m = 31 then by
    subst m
    exact ⟨Order62.center,Order62.directions,Order62.edges,Order62.edges_eq,Order62.weights_checked⟩
  else
  if h : m = 32 then by
    subst m
    exact ⟨Order64.center,Order64.directions,Order64.edges,Order64.edges_eq,Order64.weights_checked⟩
  else
  if h : m = 33 then by
    subst m
    exact ⟨Order66.center,Order66.directions,Order66.edges,Order66.edges_eq,Order66.weights_checked⟩
  else
  if h : m = 34 then by
    subst m
    exact ⟨Order68.center,Order68.directions,Order68.edges,Order68.edges_eq,Order68.weights_checked⟩
  else
  if h : m = 35 then by
    subst m
    exact ⟨Order70.center,Order70.directions,Order70.edges,Order70.edges_eq,Order70.weights_checked⟩
  else
  if h : m = 36 then by
    subst m
    exact ⟨Order72.center,Order72.directions,Order72.edges,Order72.edges_eq,Order72.weights_checked⟩
  else
  if h : m = 37 then by
    subst m
    exact ⟨Order74.center,Order74.directions,Order74.edges,Order74.edges_eq,Order74.weights_checked⟩
  else
  if h : m = 38 then by
    subst m
    exact ⟨Order76.center,Order76.directions,Order76.edges,Order76.edges_eq,Order76.weights_checked⟩
  else
  if h : m = 39 then by
    subst m
    exact ⟨Order78.center,Order78.directions,Order78.edges,Order78.edges_eq,Order78.weights_checked⟩
  else
  if h : m = 40 then by
    subst m
    exact ⟨Order80.center,Order80.directions,Order80.edges,Order80.edges_eq,Order80.weights_checked⟩
  else
  if h : m = 41 then by
    subst m
    exact ⟨Order82.center,Order82.directions,Order82.edges,Order82.edges_eq,Order82.weights_checked⟩
  else
  if h : m = 42 then by
    subst m
    exact ⟨Order84.center,Order84.directions,Order84.edges,Order84.edges_eq,Order84.weights_checked⟩
  else
  if h : m = 43 then by
    subst m
    exact ⟨Order86.center,Order86.directions,Order86.edges,Order86.edges_eq,Order86.weights_checked⟩
  else
  if h : m = 44 then by
    subst m
    exact ⟨Order88.center,Order88.directions,Order88.edges,Order88.edges_eq,Order88.weights_checked⟩
  else
  if h : m = 45 then by
    subst m
    exact ⟨Order90.center,Order90.directions,Order90.edges,Order90.edges_eq,Order90.weights_checked⟩
  else
  if h : m = 46 then by
    subst m
    exact ⟨Order92.center,Order92.directions,Order92.edges,Order92.edges_eq,Order92.weights_checked⟩
  else
  if h : m = 47 then by
    subst m
    exact ⟨Order94.center,Order94.directions,Order94.edges,Order94.edges_eq,Order94.weights_checked⟩
  else
  if h : m = 48 then by
    subst m
    exact ⟨Order96.center,Order96.directions,Order96.edges,Order96.edges_eq,Order96.weights_checked⟩
  else
  if h : m = 49 then by
    subst m
    exact ⟨Order98.center,Order98.directions,Order98.edges,Order98.edges_eq,Order98.weights_checked⟩
  else
  if h : m = 50 then by
    subst m
    exact ⟨Order100.center,Order100.directions,Order100.edges,Order100.edges_eq,Order100.weights_checked⟩
  else
  if h : m = 51 then by
    subst m
    exact ⟨Order102.center,Order102.directions,Order102.edges,Order102.edges_eq,Order102.weights_checked⟩
  else
  if h : m = 52 then by
    subst m
    exact ⟨Order104.center,Order104.directions,Order104.edges,Order104.edges_eq,Order104.weights_checked⟩
  else
  if h : m = 53 then by
    subst m
    exact ⟨Order106.center,Order106.directions,Order106.edges,Order106.edges_eq,Order106.weights_checked⟩
  else
  if h : m = 54 then by
    subst m
    exact ⟨Order108.center,Order108.directions,Order108.edges,Order108.edges_eq,Order108.weights_checked⟩
  else
  if h : m = 55 then by
    subst m
    exact ⟨Order110.center,Order110.directions,Order110.edges,Order110.edges_eq,Order110.weights_checked⟩
  else
  if h : m = 56 then by
    subst m
    exact ⟨Order112.center,Order112.directions,Order112.edges,Order112.edges_eq,Order112.weights_checked⟩
  else
  if h : m = 57 then by
    subst m
    exact ⟨Order114.center,Order114.directions,Order114.edges,Order114.edges_eq,Order114.weights_checked⟩
  else
  if h : m = 58 then by
    subst m
    exact ⟨Order116.center,Order116.directions,Order116.edges,Order116.edges_eq,Order116.weights_checked⟩
  else
  if h : m = 59 then by
    subst m
    exact ⟨Order118.center,Order118.directions,Order118.edges,Order118.edges_eq,Order118.weights_checked⟩
  else
  if h : m = 60 then by
    subst m
    exact ⟨Order120.center,Order120.directions,Order120.edges,Order120.edges_eq,Order120.weights_checked⟩
  else
  if h : m = 61 then by
    subst m
    exact ⟨Order122.center,Order122.directions,Order122.edges,Order122.edges_eq,Order122.weights_checked⟩
  else
  if h : m = 62 then by
    subst m
    exact ⟨Order124.center,Order124.directions,Order124.edges,Order124.edges_eq,Order124.weights_checked⟩
  else
  by
    have he : m = 63 := by omega
    subst m
    exact ⟨Order126.center,Order126.directions,Order126.edges,Order126.edges_eq,Order126.weights_checked⟩

theorem center_48 : (choose 24 (by decide) (by decide)).center = Order48.center := rfl

theorem center_50 : (choose 25 (by decide) (by decide)).center = Order50.center := rfl

theorem center_52 : (choose 26 (by decide) (by decide)).center = Order52.center := rfl

theorem center_54 : (choose 27 (by decide) (by decide)).center = Order54.center := rfl

theorem center_56 : (choose 28 (by decide) (by decide)).center = Order56.center := rfl

theorem center_58 : (choose 29 (by decide) (by decide)).center = Order58.center := rfl

theorem center_60 : (choose 30 (by decide) (by decide)).center = Order60.center := rfl

theorem center_62 : (choose 31 (by decide) (by decide)).center = Order62.center := rfl

theorem center_64 : (choose 32 (by decide) (by decide)).center = Order64.center := rfl

theorem center_66 : (choose 33 (by decide) (by decide)).center = Order66.center := rfl

theorem center_68 : (choose 34 (by decide) (by decide)).center = Order68.center := rfl

theorem center_70 : (choose 35 (by decide) (by decide)).center = Order70.center := rfl

theorem center_72 : (choose 36 (by decide) (by decide)).center = Order72.center := rfl

theorem center_74 : (choose 37 (by decide) (by decide)).center = Order74.center := rfl

theorem center_76 : (choose 38 (by decide) (by decide)).center = Order76.center := rfl

theorem center_78 : (choose 39 (by decide) (by decide)).center = Order78.center := rfl

theorem center_80 : (choose 40 (by decide) (by decide)).center = Order80.center := rfl

theorem center_82 : (choose 41 (by decide) (by decide)).center = Order82.center := rfl

theorem center_84 : (choose 42 (by decide) (by decide)).center = Order84.center := rfl

theorem center_86 : (choose 43 (by decide) (by decide)).center = Order86.center := rfl

theorem center_88 : (choose 44 (by decide) (by decide)).center = Order88.center := rfl

theorem center_90 : (choose 45 (by decide) (by decide)).center = Order90.center := rfl

theorem center_92 : (choose 46 (by decide) (by decide)).center = Order92.center := rfl

theorem center_94 : (choose 47 (by decide) (by decide)).center = Order94.center := rfl

theorem center_96 : (choose 48 (by decide) (by decide)).center = Order96.center := rfl

theorem center_98 : (choose 49 (by decide) (by decide)).center = Order98.center := rfl

theorem center_100 : (choose 50 (by decide) (by decide)).center = Order100.center := rfl

theorem center_102 : (choose 51 (by decide) (by decide)).center = Order102.center := rfl

theorem center_104 : (choose 52 (by decide) (by decide)).center = Order104.center := rfl

theorem center_106 : (choose 53 (by decide) (by decide)).center = Order106.center := rfl

theorem center_108 : (choose 54 (by decide) (by decide)).center = Order108.center := rfl

theorem center_110 : (choose 55 (by decide) (by decide)).center = Order110.center := rfl

theorem center_112 : (choose 56 (by decide) (by decide)).center = Order112.center := rfl

theorem center_114 : (choose 57 (by decide) (by decide)).center = Order114.center := rfl

theorem center_116 : (choose 58 (by decide) (by decide)).center = Order116.center := rfl

theorem center_118 : (choose 59 (by decide) (by decide)).center = Order118.center := rfl

theorem center_120 : (choose 60 (by decide) (by decide)).center = Order120.center := rfl

theorem center_122 : (choose 61 (by decide) (by decide)).center = Order122.center := rfl

theorem center_124 : (choose 62 (by decide) (by decide)).center = Order124.center := rfl

theorem center_126 : (choose 63 (by decide) (by decide)).center = Order126.center := rfl

end Proposal
end Erdos1045.Stationary
