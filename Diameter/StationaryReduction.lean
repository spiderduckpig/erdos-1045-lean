module

public import Diameter.StationaryCenterRange
public import Diameter.StationaryInverse
public import Diameter.StationaryDirections
public import Diameter.StationaryWide
public import Diameter.StationaryValue

/-! # A finite integer test selecting the stationary reference -/

@[expose] public section

namespace Erdos1045.Stationary.Proposal

open Grid Metric

variable {m : ℕ} [NeZero m] (p : Proposal m)

def incidence : Grid.Rows (2*m) := fun i =>
  (List.finRange (2*m)).filter (fun k => decide (i = (p.edges k).1 ∨ i = (p.edges k).2))

def samples : Table := generated p.edges p.incidence p.directions p.center

/-- A check with any pair of proposed integer tables. -/
def Passes (a b : Table) : Prop :=
  2*m ≤ 126 ∧
  checkDirections p.directions 70 = true ∧
  checkWide p.center = true ∧
  checkSeparation p.center = true ∧
  checkSharp (Grid.eval p.edges p.directions) p.center = true ∧
  checkRows p.edges p.incidence = true ∧
  quick p.edges p.incidence p.directions p.center b = true ∧
  checkNorm a (3*(2*m)+3) = true ∧
  checkDefect a b (3*(2*m)+3) = true ∧
  fastSlack p.edges p.center = true ∧
  checkRotation (Word.canonical m) p.center = true ∧
  checkEnergy (m := m) p.center = true ∧
  Value.Passes p.center (GridTrial.target (2*m)) (GridTrial.target (2*m) + 1/10^20) 32

instance (a b : Table) : Decidable (p.Passes a b) := by
  unfold Passes
  infer_instance

def pass (a b : Table) : Bool := decide (p.Passes a b)

def inverseTable : Table := Elimination.preconditioner (3*(2*m)+3) p.samples

def Trial : Prop :=
  2*m ≤ 126 ∧
  checkDirections p.directions 70 = true ∧
  checkWide p.center = true ∧
  checkSeparation p.center = true ∧
  checkSharp (Grid.eval p.edges p.directions) p.center = true ∧
  checkRows p.edges p.incidence = true ∧
  checkNorm p.inverseTable (3*(2*m)+3) = true ∧
  Packed.check (3*(2*m)+3) p.inverseTable p.samples = true ∧
  fastSlack p.edges p.center = true ∧
  checkRotation (Word.canonical m) p.center = true ∧
  checkEnergy (m := m) p.center = true ∧
  Value.Passes p.center (GridTrial.target (2*m)) (GridTrial.target (2*m) + 1/10^20) 32

instance : Decidable p.Trial := by
  unfold Trial
  infer_instance

/-- This form needs only the proposed center, directions and graph. -/
def check : Bool := decide p.Trial

theorem realized_of_pass {a b : Table} (h : p.pass a b = true) :
    ∃ r : Selected m, r.center = p.center := by
  have hv : p.Passes a b := of_decide_eq_true h
  obtain ⟨hn,hw,hy,hs,h₀,hr,hj,ha,hd,hf,hrot,hen,hl⟩ := hv
  have near := nearby_of_check hw
  have cert : WideCertificate p.edges p.center p.directions a b :=
    ⟨hn,hy,hs,h₀,checkSamples_of_quick hr hj,ha,hd⟩
  have test := cert.rootTest near
  obtain ⟨x,hx,huniq⟩ := test.existsUnique
  obtain ⟨hm,hk⟩ := hx
  have ht := cert.tight near hm hk
  obtain ⟨hf',hi,hc⟩ := cert.geometry near (fastSlack_sound hf) hm hk
  have canon : Word.Canonical (m := m) (points x) := by
    refine ⟨hf',hi,fun i j => ?_⟩
    rw [hc i j,p.edges_eq]
    exact (Word.adj_iff_edgeAt (Word.anti_canonical m) i j).symm
  refine ⟨{
    center := p.center
    root := x
    tight := ht
    stationary := by rw [← p.edges_eq]; exact hk
    unique := ?_
    nonsingular := by rw [← p.edges_eq]; exact test.jac_bijective hm
    unique_multipliers := ?_
    canonical := canon
    positive := p.positive hm
    rotations := Grid.rotations hm hrot
    energy_le := Grid.reference_energy (m := m) hm hen
    log_bounds := ?_ },rfl⟩
  · intro y hy hky
    rw [← p.edges_eq] at hky
    exact huniq y ⟨hy,hky⟩
  · intro y hky hpy
    rw [← p.edges_eq] at hky
    exact (test.unique_multipliers hm hk hky hpy.symm).symm
  · simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      using hl.log_bounds ht hf'

theorem realized_of_check (h : p.check = true) :
    ∃ r : Selected m, r.center = p.center := by
  have ht : p.Trial := of_decide_eq_true h
  obtain ⟨hn,hw,hy,hs,h₀,hr,ha,hd,hf,hrot,hen,hl⟩ := ht
  have hj : quick p.edges p.incidence p.directions p.center p.samples = true := by
    simp only [quick,evalChange_eq hr]
    exact generated_samples p.directions p.center hr
  have hb : ∀ i j, |p.samples i j| ≤ 2^90 :=
    generated_wide hn hy hs (nearby_of_check hw) hr
  have hd' : checkDefect p.inverseTable p.samples (3*(2*m)+3) = true :=
    Packed.defect (by omega) (Elimination.bounded _ _) hb hd
  apply p.realized_of_pass (a := p.inverseTable) (b := p.samples)
  change decide (p.Passes p.inverseTable p.samples) = true
  apply decide_eq_true
  exact ⟨hn,hw,hy,hs,h₀,hr,hj,ha,hd',hf,hrot,hen,hl⟩

end Erdos1045.Stationary.Proposal
