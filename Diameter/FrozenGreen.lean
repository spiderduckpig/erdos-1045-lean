module

public import Diameter.Defs
public import Diameter.FrozenArcs
public import Diameter.BoxLocate
public import Diameter.BoxTrial

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Box Word

/-- The localization test is only required for words on which no flip gains
more than the given threshold. -/
def LocateTest (m : ℕ) [NeZero m] (L : ℝ) : Prop :=
  ∀ s : Fin (2 * m) → Bool, Anti s → loss s ≤ L →
    (∀ i, ((2 * m : ℕ) : ℝ) ^ 2 * (score (switch s i) - score s) ≤ L) → Located s

variable {m : ℕ} [NeZero m] {L : ℝ}

/-- Prove optimality before using the loss as an upper bound on a flip. -/
theorem LocateTest.nonneg (h : LocateTest m L) (hL : 0 ≤ L)
    (hm : 15 ≤ m) (hk : KernelTest m) {s : Fin (2 * m) → Bool} (hs : Anti s) :
    0 ≤ loss s := by
  refine nonneg_of_improve (P := Anti) ?_ hs
  intro x hx hl
  by_cases hf : ∀ i, scaledGain x (switch x i) ≤ L
  · have ha := (h x hx (hl.le.trans hL) hf).conclusion hx hm hk
    have hn : ¬ Balanced x := fun hb => hl.ne (loss_balanced hb)
    obtain ⟨y, hy, hg⟩ := ha.improve hk.far hn
    exact ⟨y, hy.anti hx, by linarith only [hg]⟩
  · push Not at hf
    obtain ⟨i, hi⟩ := hf
    exact ⟨switch x i, anti_switch hx i, hL.trans_lt hi⟩

theorem LocateTest.arcs (h : LocateTest m L) (hL : 0 ≤ L)
    (hm : 15 ≤ m) (hk : KernelTest m) : ArcTest m L := by
  apply arcTest_of_located hm hk
  intro s hs hl
  apply h s hs hl
  intro i
  change scaledGain s (switch s i) ≤ L
  linarith only [h.nonneg hL hm hk (anti_switch hs i), loss_trans s (switch s i), hl]

theorem sign_test (hm : 64 ≤ m) (hk : KernelTest m) (hp : 12 < price m (width m))
    (h : LocateTest m 27) : SignTest m :=
  ⟨h.arcs (by norm_num) (by omega) hk, hk.far, hp, (trial_lower hm).le⟩

end Erdos1045.Frozen
