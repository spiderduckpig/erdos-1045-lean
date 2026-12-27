module

public import Diameter.FourierGrid

@[expose] public section

namespace Erdos1045.Spectral.Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem checked_13 : block 13 2 58 = true := by decide +kernel
theorem checked_128 : block 128 1 16 = true := by decide +kernel
theorem checked_144 : block 144 1 16 = true := by decide +kernel
theorem checked_160 : block 160 1 16 = true := by decide +kernel
theorem checked_176 : block 176 1 16 = true := by decide +kernel
theorem checked_192 : block 192 1 16 = true := by decide +kernel
theorem checked_208 : block 208 1 16 = true := by decide +kernel
theorem checked_224 : block 224 1 16 = true := by decide +kernel
theorem checked_240 : block 240 1 16 = true := by decide +kernel

theorem checked_256 : test 256 = true := by decide +kernel

end Erdos1045.Spectral.Grid
