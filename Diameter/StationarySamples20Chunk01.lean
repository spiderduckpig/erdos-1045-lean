module

public import Diameter.StationaryChunks
public import Diameter.StationaryEvaluator
public import Diameter.StationaryGrid20

@[expose] public section

namespace Erdos1045.Stationary.Order20

open Grid

def center : Input 20 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000804dd5d9bb1f44ff34651fa8abdadbb11f27460a6ea01ce30fa58be4953a17e051ca1a4ef26fa366c4c29805dbd874fd0bf8b8c94a249658117a85cfe587231a00cbc002e88e9714c535573f0bb804d20bf8b283768057e4fd8669898554df2425bb458a3e972c8c6b6aa015f93f619a62615537c9096ed1628fa5cb231adaa8032f000ba23a5c5314d55cfc2ee013482fe2ca0dda0176f61d3f42fe2e3252892596045ea173f961c8c680738c3e962f9254e85f814728693bc9be8d9b130a601375766ec7d13fcd1947ea2af6b6ec47c9d1829ba82e0718b1c431c7c5c7fbc37e4c6d631fc99787bdae0b5e331b05d936f4a4704974676591ba43e68aacb882f52b352ec4eb1709f682dbdf6112e61400278476e0bea588fbd6135ebac225601b53335b7a249d01df682e8a1ef32829550ee0e18c739d912c23667f31d8ba0bea588fbd6135ebac225601b53335b7a249d01df682f52b352ec4eb1709f682dbdf6112e61400278476e0b5e331b05d936f4a4704974676591ba43e68aacb882e0718b1c431c7c5c7fbc37e4c6d631fc99787bdae0bd0aca60a708c443a6a1f6146d746a02e42e912577ff2162e8f74265e3546fbf0563777eb41f98965cea00a40f4581420f1d3f90a89885993e35e01ef5054f7fe526c895d609744fc8ca16c4e448e55b33052e9fe008e8f22bb06e7cb4c226c7653bafac99602eed1307fda91b3f35d26b0e6cebadbfa002a39fdd90313ed6006a42be3e2a5b098974fbfb027508b8cb5d729f287fd54b5446764e293353fe97d71d333fa098a96f4ee00375d2835b135eb2fe218c719af6e32e73008f8547fd4359cbebc6f1a8a5a63d3b5202fc00000000000e00006544600fad1d7e946e5598467ea4a38f4a8e2c7fd76a0903dd0c59b7c2809b312e101163263b71f91ffcb11d7e8a97554b3a611a06d510526b0481bc5fd7fde7ef429a5435ebd75f31350698163800ed516b81ff9cc9b0c135f6f7e39f21bc61cb233907c3cd084d7fe74f13e2840e67e029aa522fa6ef7c0049ff50ab9ff73512d91f1074de7bcf0d0b57f0dd5dfdbb8ee617ff2e17e655f52379783fd6f8c1cbacd9c4f63a5b9dff56d7155d1f833678f244c1f734425da7aeab48f77ffffffffffffffffffffffffffffffffffffffebe5ff4a2f1451cd909e6dd68e38caf217dcf42b091ccf800d1e819aa0adc8687c029073e3453263b09c57ef9ff56d7155d1f833678f244c1f734425da7aeab46108018b0ec1d7bf1981fd655add0591083ffb600ad629ff73512d91f1074de7bcf0d0b57f0dd5dfdbb8e8ea8021810bd65abca1428a0cecaf967e9c7ff12ae7e8dff9cc9b0c135f6f7e39f21bc61cb233907c3cd00e3802895f6fc22f3a6483d7f64ced1efee9cd9c48d4b9ffcb11d7e8a97554b3a611a06d510526b0481bbd02802bca63414390e575a59c2c4adfd0400000000000e00006544600fad1d7e946e5598467ea4a38f4a847c802ab4abb989b1d6ccac016828e2ccc05f67569175600375d2835b135eb2fe218c719af6e32e73008eee180256e4c0ca2d94f1931452405ffd5c60226fced8b2006a42be3e2a5b098974fbfb027508b8cb5d7296e0801ad9376a29f68bb03735e93b1bb71aa4ccfad358e008e8f22bb06e7cb4c226c7653bafac99602eecb3f800de9d1708bd9a1cab9040fa9c88814be06769c76600a40f4581420f1d3f90a89885993e35e01ef5023b80000000000000000000000000000000000000012a600a8822e5bea17ca1b036f9b21f099dcf42b091ccf (number i)

def directions : Directions 20 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff277ccb800aaab17764e41c8535345ac03685b4c600a696d9618b5056bba8e9372814f298abbc18d18e7fe642b30dc55dfeeb5437ffcded1d2a194f90e15d6008db593a284771e8d71ff51747253694ff25e92cf7fdc929b175ee2385ca3802ba2e36b25ac03685b4c60066f533c8ea880452af2000c84b8b579ac1bc7a8b7fd65a49a79d2bea5115c5b235fac359d510f9cb9ca003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf7fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd65a49a79d2bea5115c5b235fac359d510f9cb9c9ffc9df32e002aaac5dd93907214d4d16b00da16d317fdc929b175ee2385ca3802ba2e36b25ac03685b4c5ff990acc371577fbad50dfff37b474a8653e4385757fe642b30dc55dfeeb5437ffcded1d2a194f90e15d5ff724a6c5d7b88e1728e00ae8b8dac96b00da16d317ff277ccb800aaab17764e41c8535345ac03685b4c5ff5969269e74afa9445716c8d7eb0d675443e72e728000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000800d883347ff5554e889b1be37acacba53fc97a4b3dff5969269e74afa9445716c8d7eb0d675443e72e728019bd4cf23aa20114abc8003212e2d5e6b06f1ea2dff724a6c5d7b88e1728e00ae8b8dac96b00da16d3180236d64e8a11dc7a35c7fd45d1c94da53fc97a4b3dff990acc371577fbad50dfff37b474a8653e4385758029a5b65862d415aeea3a4dca053ca62aef0634639ffc9df32e002aaac5dd93907214d4d16b00da16d31802bca63414390e575a59c2c4adfd040000000000020000000000000000000000000000000000000000008029a5b65862d415aeea3a4dca053ca62aef063463a003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf80236d64e8a11dc7a35c7fd45d1c94da53fc97a4b3e0066f533c8ea880452af2000c84b8b579ac1bc7a8b8019bd4cf23aa20114abc8003212e2d5e6b06f1ea2e008db593a284771e8d71ff51747253694ff25e92cf800d883347ff5554e889b1be37acacba53fc97a4b3e00a696d9618b5056bba8e9372814f298abbc18d18e800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 20 := fun i =>
  if i.val < 10 then
    if i.val < 5 then
      if i.val < 2 then
        if i.val < 1 then
          (0,10)
        else
          (1,11)
      else
        if i.val < 3 then
          (2,12)
        else
          if i.val < 4 then
            (3,13)
          else
            (4,14)
    else
      if i.val < 7 then
        if i.val < 6 then
          (5,15)
        else
          (6,16)
      else
        if i.val < 8 then
          (7,17)
        else
          if i.val < 9 then
            (8,18)
          else
            (9,19)
  else
    if i.val < 15 then
      if i.val < 12 then
        if i.val < 11 then
          (1,10)
        else
          (2,11)
      else
        if i.val < 13 then
          (3,12)
        else
          if i.val < 14 then
            (3,14)
          else
            (4,15)
    else
      if i.val < 18 then
        if i.val < 16 then
          (5,16)
        else
          if i.val < 17 then
            (6,17)
          else
            (8,17)
      else
        if i.val < 19 then
          (9,18)
        else
          if i.val < 20 then
            (10,19)
          else
            (0,0)

def localRows : Rows 20 := fun i =>
  if i.val < 10 then
    if i.val < 5 then
      if i.val < 2 then
        if i.val < 1 then
          [0]
        else
          [1, 10]
      else
        if i.val < 3 then
          [2, 11]
        else
          if i.val < 4 then
            [3, 12, 13]
          else
            [4, 14]
    else
      if i.val < 7 then
        if i.val < 6 then
          [5, 15]
        else
          [6, 16]
      else
        if i.val < 8 then
          [7]
        else
          if i.val < 9 then
            [8, 17]
          else
            [9, 18]
  else
    if i.val < 15 then
      if i.val < 12 then
        if i.val < 11 then
          [0, 10, 19]
        else
          [1, 11]
      else
        if i.val < 13 then
          [2, 12]
        else
          if i.val < 14 then
            [3]
          else
            [4, 13]
    else
      if i.val < 18 then
        if i.val < 16 then
          [5, 14]
        else
          if i.val < 17 then
            [6, 15]
          else
            [7, 16, 17]
      else
        if i.val < 19 then
          [8, 18]
        else
          if i.val < 20 then
            [9, 19]
          else
            []

set_option maxHeartbeats 3000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem center_checked : checkCenter (Grid.eval edges directions) center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  sampleColumn edges localRows directions center jgrid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 10 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom10 : Segment sampleCheck 10 20 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom20 : Segment sampleCheck 20 30 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order20
