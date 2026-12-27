module

public import Diameter.StationarySparse
public import Diameter.StationaryGrid8

@[expose] public section

namespace Erdos1045.Stationary.Order8

open Grid

def center : Input 8 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000802b056041d18b293623357c7d5e5ef31e7fd7b265a0051e61ef0e09a7178ed5ea17a2f4670e48b2b6f3d80147987bc38269c5e3b57a85e8bd19c3922cadbcf600ac158107462ca4d88cd5f1f5797bcc79ff5ec996810d5bdba92b2eb490a469c8b7063415c65372152820480572c9f66b1c676b44bad6cee93e3820a35584c810d5bdba92b2eb490a469c8b7063415c653721528204415e22b481aecbd9a85046bd7962f38e45258ccd7fdb15c9c07c27334ad1daddbe9ece0065ff9b2f4960082a39c48757c1cd49b98cc92f29a1ca4d5fd731f7fd4359cbebc6f1a8a5a63d3b5202fc000000000001fffa9342511ad462520269622a976907b6b8c5e4327fe610119a84ef0f6891480f9bd1d2b6c6cadf48b39ff8eab6c21296ee92997544dc0badc5e07262312f68000000000000000000000000000000000000000001ff44f4284037fd01d93438d2563bdf7d9d4b1995b88019efee657b10f0976eb7f0642e2d49393520b74c9ff8eab6c21296ee92997544dc0badc5e07262312f6802bca63414390e575a59c2c4adfd04000000000001fffa9342511ad462520269622a976907b6b8c5e4328024ea363f83d8ccb52e2522416131ff9a0064d0b6e0082a39c48757c1cd49b98cc92f29a1ca4d5fd731f800000000000000000000000000000000000000000200a347424a54842d86611a34ad3a617d9d4b1995b8 (number i)

def directions : Directions 8 := fun i b =>
  SecantMatrix.signedDigit 170 0x7fe1090f0f4deee11efca592d71eee9a7a6e08249a2007bdbc3c2c8447b840d69b4a38445961647df6d987fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fe1090f0f4deee11efca592d71eee9a7a6e08249a1ff84243c3d37bb847bf2964b5c7bba69e9b82092688000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000801ef6f0f0b2111ee1035a6d28e111658591f7db661ff84243c3d37bb847bf2964b5c7bba69e9b8209268802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000801ef6f0f0b2111ee1035a6d28e111658591f7db662007bdbc3c2c8447b840d69b4a38445961647df6d98800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 8 := fun i =>
  if i.val < 4 then
    if i.val < 2 then
      if i.val < 1 then
        (0,4)
      else
        (1,5)
    else
      if i.val < 3 then
        (2,6)
      else
        (3,7)
  else
    if i.val < 6 then
      if i.val < 5 then
        (1,4)
      else
        (1,6)
    else
      if i.val < 7 then
        (2,7)
      else
        if i.val < 8 then
          (4,7)
        else
          (0,0)

def localRows : Rows 8 := fun i =>
  if i.val < 4 then
    if i.val < 2 then
      if i.val < 1 then
        [0]
      else
        [1, 4, 5]
    else
      if i.val < 3 then
        [2, 6]
      else
        [3]
  else
    if i.val < 6 then
      if i.val < 5 then
        [0, 4, 7]
      else
        [1]
    else
      if i.val < 7 then
        [2, 5]
      else
        if i.val < 8 then
          [3, 6, 7]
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

end Erdos1045.Stationary.Order8
