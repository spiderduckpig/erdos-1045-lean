module

public import Diameter.MatrixCheck
import Diameter.BuildAfterSecantFamilyReference

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

/-- One rational multiplier per contact, in the order of the word endpoints. -/
def multipliers : ℕ → ℕ
  | 0 => 0x801e7ddb244a19d4800aa8927167b56e7ff5b0604d4c637c7ff5b0604d4c637c800aa8927167b56e801e7ddb244a19d48172fc5e08c443a3818b6f1b83eda0c78196ae322a08da8b818b6f1b83eda0c78172fc5e08c443a3815797bfc658f71f
  | 2 => 0x800892c2b6b67699800698be77281b65800698be77281b65800892c2b6b67699802dd9ff6737ebd4802dd9ff6737ebd48180b9150b31ef9481831f8a5af67e308180b9150b31ef948163b5b9961ce0968162c2580800e5d18163b5b9961ce096
  | 4 => 0x801a88813205e03080199b8b25f4b8f88007fd2b1be73605803ddcadad26a485801b3828065b8902802d94254b385a5e816ceeb98f3119ae8177db474986562a81635a82b18c7cb581605e41772c3ee281638b8cd0ad70318159f1fc8b080d48
  | 10 => 0x8019c18140e2c5de8019c18140e2c5de802c894f3c2a7735801a88a4522a126b801a88a4522a126b802c894f3c2a7735816dbea4eba3da698161ca211c4c895581663d05741651e7816956a524e9d01c81663d05741651e78161ca211c4c8955
  | _ => 0

def lamQ (code : ℕ) (i : Fin 12) : ℚ :=
  (signedDigit 64 (multipliers code) i.val : ℚ) / 10^16

noncomputable def lam (code : ℕ) (i : Fin 12) : ℝ := lamQ code i

/-- Upper bounds required for the logarithmic differences at the references. -/
def gap : ℕ → ℚ
  | 0 => -2051300789038905 / 10^16
  | 2 => -1389790899155647 / 10^16
  | 4 => -683470732236365 / 10^16
  | 10 => -675119908067333 / 10^16
  | _ => 0

end Erdos1045.SecantMatrix.Loser12
