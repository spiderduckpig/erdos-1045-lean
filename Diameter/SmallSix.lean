module

public import Diameter.SmallSixBands
public import Diameter.SmallSixFull
import Diameter.BuildAfterConvexLowChain

@[expose] public section

noncomputable section

namespace Erdos1045
namespace Small.Price

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band0 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 0/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 16000/100000) : At m := by
  apply low_band 0 16000 2000100 0 2500 100 []
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band1 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 16000/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 20000/100000) : At m := by
  apply low_band 16000 20000 2039392 2123709 2500 140 [35945]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band2 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 20000/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 25000/100000) : At m := by
  apply low_band 20000 25000 2070707 2291461 2500 180 [-1]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band3 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 25000/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 29000/100000) : At m := by
  apply low_band 25000 29000 2118383 2497127 2500 210 [20096]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band4 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 29000/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 33500/100000) : At m := by
  apply low_band 29000 33500 2189571 2758574 2500 240 [13816]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band5 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 33500/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 35500/100000) : At m := by
  apply low_band 33500 35500 2085587 2483775 2500 280 [10048,63398]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band6 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 35500/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 38000/100000) : At m := by
  apply low_band 35500 38000 1773692 1606892 2500 290 [10048,45096,63398]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band7 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 38000/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 39400/100000) : At m := by
  apply low_band 38000 39400 1741092 1506470 1800 210 [6699,45096]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band8 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 39400/100000 ≤ Real.sqrt m) (hh : Real.sqrt m < 42000/100000) : At m := by
  apply low_band 39400 42000 1679611 1340914 1050 180 [5025,45096]
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem band9 {m : ℝ} (hm : 0 < m) (hm' : m ≤ t)
    (hl : 0/100000 ≤ t - m) (hh : t - m < 9200/100000) : At m := by
  apply high_band 0 9200 [2513,-1,45096,63398]
    (by decide +kernel) (by decide +kernel) hm hm' <;> push_cast <;> assumption

/-- Ten algebraic bands cover the whole range of the middle contact angle. -/
theorem all_costs : HubCosts := by
  intro m hm hm'
  have h0 : 0/100000 ≤ Real.sqrt m := by simp
  rcases lt_or_ge (Real.sqrt m) (16000/100000) with h | h1
  · exact band0 hm hm' h0 h
  rcases lt_or_ge (Real.sqrt m) (20000/100000) with h | h2
  · exact band1 hm hm' h1 h
  rcases lt_or_ge (Real.sqrt m) (25000/100000) with h | h3
  · exact band2 hm hm' h2 h
  rcases lt_or_ge (Real.sqrt m) (29000/100000) with h | h4
  · exact band3 hm hm' h3 h
  rcases lt_or_ge (Real.sqrt m) (33500/100000) with h | h5
  · exact band4 hm hm' h4 h
  rcases lt_or_ge (Real.sqrt m) (35500/100000) with h | h6
  · exact band5 hm hm' h5 h
  rcases lt_or_ge (Real.sqrt m) (38000/100000) with h | h7
  · exact band6 hm hm' h6 h
  rcases lt_or_ge (Real.sqrt m) (39400/100000) with h | h8
  · exact band7 hm hm' h7 h
  rcases lt_or_ge (Real.sqrt m) (42000/100000) with h | h9
  · exact band8 hm hm' h8 h
  apply band9 hm hm'
  · linarith only [hm']
  · have ht := t_range.2
    nlinarith [Real.sq_sqrt hm.le]

end Small.Price

/-- The exact six-point ordered distance maximum. -/
theorem M_six : M 6 = 2^33 * (2 - Real.sqrt 3)^9 :=
  Small.M_six_of_costs Small.Price.all_costs

/-- The vertices and opposite arc midpoints of a Reuleaux triangle attain the maximum. -/
theorem optimal_six : Optimal Small.six :=
  ⟨Small.six_feasible,Small.six_delta.trans M_six.symm⟩

end Erdos1045
