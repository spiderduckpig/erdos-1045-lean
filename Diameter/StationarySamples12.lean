module

public import Diameter.StationarySparse
public import Diameter.StationaryGrid12

@[expose] public section

namespace Erdos1045.Stationary.Order12

open Grid

def center : Input 12 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000803600a8f878234f2877a0f7a6b7cb6d78d70c8da4a00d802a3e1e08d3ca1de83de9adf2db5e35c323692803600a8f878234f2877a0f7a6b7cb6d78d70c8da4a00d802a3e1e08d3ca1de83de9adf2db5e35c323692803600a8f878234f2877a0f7a6b7cb6d78d70c8da4a00d802a3e1e08d3ca1de83de9adf2db5e35c32369281aca40811ff1833c5e3b32052eaeeb4e387fa7d65a06aafcb6637c539815a1dafb3b857fc0ab27b19d4681aca40811ff1833c5e3b32052eaeeb4e387fa7d65a06aafcb6637c539815a1dafb3b857fc0ab27b19d4681aca40811ff1833c5e3b32052eaeeb4e387fa7d65a06aafcb6637c539815a1dafb3b857fc0ab27b19d467fe955f79b6186842a12823353aab9cc3b2a3a874520095eb57978b51da8a2c399e1fb7422d176da87ff77fd731d206c04b885e2c322028471d695527abb498a005e3c6b1afabd1ca0de449a28ceba4a00fed8ba127fd4359cbebc6f1a8a5a63d3b5202fc00000000000200038d28f9ff5fc5a614b766c7054b9ea205c65ec57fdcf537eefa3398f3388337161bee9876a00e73bb1ffaf12de15ec7986ca47d3e8fd4f794a00fed8ba127feadfa5235ae8966047e1a0617575f3c4d5c578bb1ff66877f6e754e5fcfbf0efb19437234468c9121448000000000000000000000000000000000000000001ff438729ca0a85c6be4376cbae628b6bfe024e8bdb8015205adca517699fb81e5f9e8a8a0c3b2a3a87451ff66877f6e754e5fcfbf0efb19437234468c91214480230ac81105cc670cc77cc8e9e41167895ff18c451ffaf12de15ec7986ca47d3e8fd4f794a00fed8ba12802bca63414390e575a59c2c4adfd0400000000000200038d28f9ff5fc5a614b766c7054b9ea205c65ec58028ce2df93fb477a1d3cddfd7b8e296aad8544b67a005e3c6b1afabd1ca0de449a28ceba4a00fed8ba128016aa08649e797bd5ed7dccac554633c4d5c578bb20095eb57978b51da8a2c399e1fb7422d176da87ff7800000000000000000000000000000000000000000200a1da43d4270cf26b70582e05610d6bfe024e8bdb (number i)

def directions : Directions 12 := fun i b =>
  SecantMatrix.signedDigit 170 0x7fea1ace5f5e378d452d31e9da9017e0000000000020097b1ec148b01bd5d3695518339e7fc68708baf597fda1384fadd3f90a8b25aab9f318600e5e3dd1429e005794c6828721caeb4b385895bfa08000000000007fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fda1384fadd3f90a8b25aab9f318600e5e3dd1429dffa86b397d78de3514b4c7a76a405f8000000000007fea1ace5f5e378d452d31e9da9017e000000000001ff684e13eb74fe42a2c96aae7cc61803978f7450a78000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008015e531a0a1c872bad2ce16256fe82000000000001ff684e13eb74fe42a2c96aae7cc61803978f7450a78025ec7b0522c06f574da55460ce79ff1a1c22ebd65ffa86b397d78de3514b4c7a76a405f800000000000802bca63414390e575a59c2c4adfd040000000000020000000000000000000000000000000000000000008025ec7b0522c06f574da55460ce79ff1a1c22ebd66005794c6828721caeb4b385895bfa08000000000008015e531a0a1c872bad2ce16256fe820000000000020097b1ec148b01bd5d3695518339e7fc68708baf59800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 12 := fun i =>
  if i.val < 6 then
    if i.val < 3 then
      if i.val < 1 then
        (0,6)
      else
        if i.val < 2 then
          (1,7)
        else
          (2,8)
    else
      if i.val < 4 then
        (3,9)
      else
        if i.val < 5 then
          (4,10)
        else
          (5,11)
  else
    if i.val < 9 then
      if i.val < 7 then
        (1,6)
      else
        if i.val < 8 then
          (2,7)
        else
          (2,9)
    else
      if i.val < 11 then
        if i.val < 10 then
          (3,10)
        else
          (5,10)
      else
        if i.val < 12 then
          (6,11)
        else
          (0,0)

def localRows : Rows 12 := fun i =>
  if i.val < 6 then
    if i.val < 3 then
      if i.val < 1 then
        [0]
      else
        if i.val < 2 then
          [1, 6]
        else
          [2, 7, 8]
    else
      if i.val < 4 then
        [3, 9]
      else
        if i.val < 5 then
          [4]
        else
          [5, 10]
  else
    if i.val < 9 then
      if i.val < 7 then
        [0, 6, 11]
      else
        if i.val < 8 then
          [1, 7]
        else
          [2]
    else
      if i.val < 11 then
        if i.val < 10 then
          [3, 8]
        else
          [4, 9, 10]
      else
        if i.val < 12 then
          [5, 11]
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

end Erdos1045.Stationary.Order12
