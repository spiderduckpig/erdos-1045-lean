module

public import Diameter.Defs
public import Diameter.SecantReductionCore
public import Diameter.SecantTicks48
public import Diameter.MatrixFrame48
public import Diameter.MatrixRoot48Gram
public import Diameter.SecantTicks50
public import Diameter.MatrixFrame50
public import Diameter.MatrixRoot50Gram
public import Diameter.SecantTicks52
public import Diameter.MatrixFrame52
public import Diameter.MatrixRoot52Gram
public import Diameter.SecantTicks54
public import Diameter.MatrixFrame54
public import Diameter.MatrixRoot54Gram
public import Diameter.SecantTicks56
public import Diameter.MatrixFrame56
public import Diameter.MatrixRoot56Gram
public import Diameter.SecantTicks58
public import Diameter.MatrixFrame58
public import Diameter.MatrixRoot58Gram
public import Diameter.SecantTicks60
public import Diameter.MatrixFrame60
public import Diameter.MatrixRoot60Gram
public import Diameter.SecantTicks62
public import Diameter.MatrixFrame62
public import Diameter.MatrixRoot62Gram

/-!
# Inputs for the even orders 48 through 62
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

def data48 : Data 24 where
  frame := SecantMatrix.Frame48.values
  family := {
    W := Order48.W
    Z := Order48.Z
    cosDigit := Order48.cDigit
    sinDigit := Order48.sDigit
    lowDigit code i j := Order48.digit (Order48.Ldigits code) (Order48.pair i j)
    highDigit code i j := Order48.digit (Order48.Kdigits code) (Order48.pair i j) }
  code := 65280
  factor := SecantMatrix.Root48.centers

def data50 : Data 25 where
  frame := SecantMatrix.Frame50.values
  family := {
    W := Order50.W
    Z := Order50.Z
    cosDigit := Order50.cDigit
    sinDigit := Order50.sDigit
    lowDigit code i j := Order50.digit (Order50.Ldigits code) (Order50.pair i j)
    highDigit code i j := Order50.digit (Order50.Kdigits code) (Order50.pair i j) }
  code := 65280
  factor := SecantMatrix.Root50.centers

def data52 : Data 26 where
  frame := SecantMatrix.Frame52.values
  family := {
    W := Order52.W
    Z := Order52.Z
    cosDigit := Order52.cDigit
    sinDigit := Order52.sDigit
    lowDigit code i j := Order52.digit (Order52.Ldigits code) (Order52.pair i j)
    highDigit code i j := Order52.digit (Order52.Kdigits code) (Order52.pair i j) }
  code := 130560
  factor := SecantMatrix.Root52.centers

def data54 : Data 27 where
  frame := SecantMatrix.Frame54.values
  family := {
    W := Order54.W
    Z := Order54.Z
    cosDigit := Order54.cDigit
    sinDigit := Order54.sDigit
    lowDigit code i j := Order54.digit (Order54.Ldigits code) (Order54.pair i j)
    highDigit code i j := Order54.digit (Order54.Kdigits code) (Order54.pair i j) }
  code := 261632
  factor := SecantMatrix.Root54.centers

def data56 : Data 28 where
  frame := SecantMatrix.Frame56.values
  family := {
    W := Order56.W
    Z := Order56.Z
    cosDigit := Order56.cDigit
    sinDigit := Order56.sDigit
    lowDigit code i j := Order56.digit (Order56.Ldigits code) (Order56.pair i j)
    highDigit code i j := Order56.digit (Order56.Kdigits code) (Order56.pair i j) }
  code := 261632
  factor := SecantMatrix.Root56.centers

def data58 : Data 29 where
  frame := SecantMatrix.Frame58.values
  family := {
    W := Order58.W
    Z := Order58.Z
    cosDigit := Order58.cDigit
    sinDigit := Order58.sDigit
    lowDigit code i j := Order58.digit (Order58.Ldigits code) (Order58.pair i j)
    highDigit code i j := Order58.digit (Order58.Kdigits code) (Order58.pair i j) }
  code := 523264
  factor := SecantMatrix.Root58.centers

def data60 : Data 30 where
  frame := SecantMatrix.Frame60.values
  family := {
    W := Order60.W
    Z := Order60.Z
    cosDigit := Order60.cDigit
    sinDigit := Order60.sDigit
    lowDigit code i j := Order60.digit (Order60.Ldigits code) (Order60.pair i j)
    highDigit code i j := Order60.digit (Order60.Kdigits code) (Order60.pair i j) }
  code := 1047552
  factor := SecantMatrix.Root60.centers

def data62 : Data 31 where
  frame := SecantMatrix.Frame62.values
  family := {
    W := Order62.W
    Z := Order62.Z
    cosDigit := Order62.cDigit
    sinDigit := Order62.sDigit
    lowDigit code i j := Order62.digit (Order62.Ldigits code) (Order62.pair i j)
    highDigit code i j := Order62.digit (Order62.Kdigits code) (Order62.pair i j) }
  code := 1047552
  factor := SecantMatrix.Root62.centers

end Erdos1045.Secant.Replay
