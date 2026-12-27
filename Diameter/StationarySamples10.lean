module

public import Diameter.StationarySparse
public import Diameter.StationaryGrid10

@[expose] public section

namespace Erdos1045.Stationary.Order10

open Grid

def center : Input 10 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000802912db44d36a7ca7ce90e8f0985e3112ad97ca8e6006dd9357c4f5b817c611b17021083d32308d1703a803eea00e7980be082154716178163121e032ce174e006dd9357c4f5b817c611b17021083d32308d1703a802912db44d36a7ca7ce90e8f0985e3112ad97ca8e605a4cda48525629971fa8817896bf46e1b9c2b98ab815ff9e2a9a1cf82e580abc60ab2ab13bd522f924de057fe78aa6873e0b9602af182acaac4ef548be493781693369214958a65c7ea205e25afd1b86e70ae62ae0560f222ce8e65a268eb86f75607a60e8aab1781867fe6ad37f9cf6352d2fe0b94e63bec1b80c12485e0e008bfae4b3a6029974d4c6476a0e165a649b3e5dd77fd4359cbebc6f1a8a5a63d3b5202fc0000000000020043620f77dfd4d08c29b33ca157cc863cf820fb357fd8badccbbda7cef9abcf00513c91db1e4eea58f89ffd4499eba5064442679920e5d707c8fe87f0108867fe5d79d0af13d7a9e591e214b2fda4633a9f06dbe9ff709163196cb47fe1d24a609b41a9c902ed76e0d88000000000000000000000000000000000000000001ff3c9e7cfbaecc3c201f395bd068b5c6730028bd96801a2862f50ec28561a6e1deb4d025b9cc560f92419ff709163196cb47fe1d24a609b41a9c902ed76e0d88027452334425831065430ffaec36e24e1b115a7079ffd4499eba5064442679920e5d707c8fe87f010886802bca63414390e575a59c2c4adfd040000000000020043620f77dfd4d08c29b33ca157cc863cf820fb35801952c806309cad2d01f46b19c413e47f3edb7a1f6008bfae4b3a6029974d4c6476a0e165a649b3e5dd78000000000000000000000000000000000000000002009af19705cb5367cd4c1abe276737c6730028bd96 (number i)

def directions : Directions 10 := fun i b =>
  SecantMatrix.signedDigit 170 0x7fe642b30dc55dfeeb5437ffcded1d2a194f90e15d6008db593a284771e8d71ff51747253694ff25e92cf7fd65a49a79d2bea5115c5b235fac359d510f9cb9ca003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf7fd65a49a79d2bea5115c5b235fac359d510f9cb9c9ffc9df32e002aaac5dd93907214d4d16b00da16d317fe642b30dc55dfeeb5437ffcded1d2a194f90e15d5ff724a6c5d7b88e1728e00ae8b8dac96b00da16d318000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008019bd4cf23aa20114abc8003212e2d5e6b06f1ea2dff724a6c5d7b88e1728e00ae8b8dac96b00da16d318029a5b65862d415aeea3a4dca053ca62aef0634639ffc9df32e002aaac5dd93907214d4d16b00da16d318029a5b65862d415aeea3a4dca053ca62aef063463a003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf8019bd4cf23aa20114abc8003212e2d5e6b06f1ea2e008db593a284771e8d71ff51747253694ff25e92cf800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 10 := fun i =>
  if i.val < 5 then
    if i.val < 2 then
      if i.val < 1 then
        (0,5)
      else
        (1,6)
    else
      if i.val < 3 then
        (2,7)
      else
        if i.val < 4 then
          (3,8)
        else
          (4,9)
  else
    if i.val < 8 then
      if i.val < 6 then
        (1,5)
      else
        if i.val < 7 then
          (2,6)
        else
          (2,8)
    else
      if i.val < 9 then
        (4,8)
      else
        if i.val < 10 then
          (5,9)
        else
          (0,0)

def localRows : Rows 10 := fun i =>
  if i.val < 5 then
    if i.val < 2 then
      if i.val < 1 then
        [0]
      else
        [1, 5]
    else
      if i.val < 3 then
        [2, 6, 7]
      else
        if i.val < 4 then
          [3]
        else
          [4, 8]
  else
    if i.val < 8 then
      if i.val < 6 then
        [0, 5, 9]
      else
        if i.val < 7 then
          [1, 6]
        else
          [2]
    else
      if i.val < 9 then
        [3, 7, 8]
      else
        if i.val < 10 then
          [4, 9]
        else
          []

set_option maxHeartbeats 3000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem center_checked : checkCenter (Grid.eval edges directions) center = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true := by
  exact checkSamples_of_quick rows_checked (by decide +kernel)

end Erdos1045.Stationary.Order10
