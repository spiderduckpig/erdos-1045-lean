module

public import Diameter.StationarySparse
public import Diameter.StationaryGrid14

@[expose] public section

namespace Erdos1045.Stationary.Order14

open Grid

def center : Input 14 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000803fcb46bfdd38d04bf67fe08190390e690eee7c5c2012b294b71362c80999bf0f6770d8b3251b8a6666d8025fc421f15ca38a0e49225c30e4494f9bfa128e9200e22f98956e2fe13d5cb8d3046b5ac536b6aacaf18025fc421f15ca38a0e49225c30e4494f9bfa128e92012b294b71362c80999bf0f6770d8b3251b8a6666d803fcb46bfdd38d04bf67fe08190390e690eee7c5c207d4b333284e5066930e701d8e89244d406c357e2e81fd5780a16702670a84e1126eb2ebe0f1f20aa452a0829cb8aea7f5708b105f3ba9345274b8196a2d78d820a72e2ba9fd5c22c417ceea4d149d2e065a8b5e3607f55e02859c099c2a138449bacbaf83c7c82a914a81f52cccca139419a4c39c0763a24913501b0d5f8ba07f54d292bcc030293bd13c4a58dc681fbcd8570027febdb795d27038b0b772bbb254bf4bcc1fffbd5b42009d0c7788bf75d54e69f5a930cb3af751d5a98e3e7fdabbffa73a5fdf3de8b83b81252099ef9a24911260071971417a652d3c35107bfca82c256d73252f3837fd4359cbebc6f1a8a5a63d3b5202fc00000000000200271fce5adbb2e0cd47fd56af61ec20313720dbb77fd6670611651e9fbdc98e448eb9543701f2cca53b5ffd9382293197ba14bac0314f28b4536e99cb15caa7fe0946116b279ce7f6d5164438a80b2c630e914ad9ff983c4d8b6a973f967b015cdf213d90ff3dbe45e07fee18e53bacaa9949dbd16a420d9d7fa6b052b274dff61812f7f0beb43bcdfc59edf8cd3bb8d36f010228000000000000000000000000000000000000000001ff481d79622042bbab5fca7e78977f0e2faf82efdc8011e71ac4535566b6242e95bdf26280594fad4d8b5ff61812f7f0beb43bcdfc59edf8cd3bb8d36f01022801f6b9ee94d86318092ae9bbc757f4d39cf16eb529ff983c4d8b6a973f967b015cdf213d90ff3dbe45e0802998f9ee9ae160423671bb7146abc8fe0d335ac4dffd9382293197ba14bac0314f28b4536e99cb15caa802bca63414390e575a59c2c4adfd0400000000000200271fce5adbb2e0cd47fd56af61ec20313720dbb78025440058c5a020c21747c47edadf661065db6eede0071971417a652d3c35107bfca82c256d73252f38380142486a2d8fc74f488d444dab40b433e00042a4c2009d0c7788bf75d54e69f5a930cb3af751d5a98e3e800000000000000000000000000000000000000000200a670936c3cc9e7588cabe0cf96010e2faf82efdc (number i)

def directions : Directions 14 := fun i b =>
  SecantMatrix.signedDigit 170 0x7fecfffebc5895e22cae4f0b5fcfd6f063a4ce01e56009dd0d7603711b0fba0f49593096e8267dde82f147fddc35daf2a35ee0044e837dc6bbc64264f7e4d92e006d363fe9b35befdcef34ef5b00c9f5ec0828df907fd54eae1bbb68699b32e9e084626557c5debc209520026fa2f0c036c09cc9978b25db6fbf3842a40b07d7fd54eae1bbb68699b32e9e084626557c5debc20951ffd905d0f3fc93f63366874da249040c7bd5bf4f837fddc35daf2a35ee0044e837dc6bbc64264f7e4d92dff92c9c0164ca4102310cb10a4ff360a13f7d720707fecfffebc5895e22cae4f0b5fcfd6f063a4ce01e55ff622f289fc8ee4f045f0b6a6cf6917d982217d0ec8000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008013000143a76a1dd351b0f4a030290f9c5b31fe1adff622f289fc8ee4f045f0b6a6cf6917d982217d0ec80223ca250d5ca11ffbb17c82394439bd9b081b26d5ff92c9c0164ca4102310cb10a4ff360a13f7d72070802ab151e444979664cd161f7b9d9aa83a2143df6b1ffd905d0f3fc93f63366874da249040c7bd5bf4f83802ab151e444979664cd161f7b9d9aa83a2143df6b20026fa2f0c036c09cc9978b25db6fbf3842a40b07d80223ca250d5ca11ffbb17c82394439bd9b081b26d6006d363fe9b35befdcef34ef5b00c9f5ec0828df908013000143a76a1dd351b0f4a030290f9c5b31fe1ae009dd0d7603711b0fba0f49593096e8267dde82f14800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 14 := fun i =>
  if i.val < 7 then
    if i.val < 3 then
      if i.val < 1 then
        (0,7)
      else
        if i.val < 2 then
          (1,8)
        else
          (2,9)
    else
      if i.val < 5 then
        if i.val < 4 then
          (3,10)
        else
          (4,11)
      else
        if i.val < 6 then
          (5,12)
        else
          (6,13)
  else
    if i.val < 11 then
      if i.val < 9 then
        if i.val < 8 then
          (1,7)
        else
          (2,8)
      else
        if i.val < 10 then
          (2,10)
        else
          (3,11)
    else
      if i.val < 13 then
        if i.val < 12 then
          (4,12)
        else
          (6,12)
      else
        if i.val < 14 then
          (7,13)
        else
          (0,0)

def localRows : Rows 14 := fun i =>
  if i.val < 7 then
    if i.val < 3 then
      if i.val < 1 then
        [0]
      else
        if i.val < 2 then
          [1, 7]
        else
          [2, 8, 9]
    else
      if i.val < 5 then
        if i.val < 4 then
          [3, 10]
        else
          [4, 11]
      else
        if i.val < 6 then
          [5]
        else
          [6, 12]
  else
    if i.val < 11 then
      if i.val < 9 then
        if i.val < 8 then
          [0, 7, 13]
        else
          [1, 8]
      else
        if i.val < 10 then
          [2]
        else
          [3, 9]
    else
      if i.val < 13 then
        if i.val < 12 then
          [4, 10]
        else
          [5, 11, 12]
      else
        if i.val < 14 then
          [6, 13]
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

end Erdos1045.Stationary.Order14
