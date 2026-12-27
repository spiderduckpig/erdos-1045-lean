module

public import Diameter.StationaryChunks
public import Diameter.StationaryGrid34
import Diameter.BuildGroup0149

@[expose] public section

namespace Erdos1045.Stationary.Order34

open Grid

def center : Input 34 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000805f3372250c98fd7a4b7405a57787313e48c90520e0285b11b0a62e6c41c744a9514df8177f1de09d3fa80b83d5bee2eb9654818034ff0380c36a774266ab3202cc6d4a5ad75d43c45013184311b4b5938bad63a4809277d91b6518d79f98bffa859adf2308b94bbbf46011f2686649f23f44ecdbb63dbedae399d518f2b1f807c77d19d36f826c94d4ec1e6568ee1c5c12aa280a0302c180a92834610b19c3123e2f0538738fcba45080d3ac4818f9096b00243874a3307d0765dfbd383b20302c180a92834610b19c3123e2f0538738fcba450807c77d19d36f826c94d4ec1e6568ee1c5c12aa280a011f2686649f23f44ecdbb63dbedae399d518f2b1f809277d91b6518d79f98bffa859adf2308b94bbbf4602cc6d4a5ad75d43c45013184311b4b5938bad63a480b83d5bee2eb9654818034ff0380c36a774266ab320285b11b0a62e6c41c744a9514df8177f1de09d3fa805f3372250c98fd7a4b7405a57787313e48c90520e1490fcf93f05863a90dae721fd8f402b2fc0bd047384f85069fd29c936b3534630b46cf3fa0f93433247613bee8f95515d5d22b06828731bd45f3042779bece8502b110fb042a68e4d48a3e2e33159cc092221b9be14e0dcb2b2c567689149173b65293da60e4df0c72c8542d765fa6717a21f502673843b36e2c919dbe9b66141b25f4a87a8f179132baab47d57e180c1e701dd184db52e77d104fb6afbc8e468f67d20e99a10a56a2e136d4b9df4413edabef2391a3d9f483a6684295a8b8506c97d2a1ea3c5e44caeaad1f55f8603079c07746150b5d97e99c5e887d4099ce10ecdb8b24676fa6d98538372cacb159da245245ced94a4f6983937c31cb2140ac443ec10a9a3935228f8b8cc56730248886e6f84efba3e554575748ac1a0a1cc6f517cc109de6fb3a13e141a7f4a724dacd4d18c2d1b3cfe83e4d0cc91d85243f3e4fc1618ea436b9c87f63d00acbf02f411ce150f1cd10fbe250e7919892f6948864366842cdc597ff7fb6110577b9b158a701bca81793c6ef87402f6e00a897ce8c53118d04369172916f4ab5224a8e40d77ff0260f23d4b62c6eeb65d60aadaf55933f763069200a13dc5d37adb1bb9b560098e38529e635b0364557fe8c894bcf035a53bf2c48744304ad102d588673c200943f36e021d536e6b477b0d6a630e11cdbadd3987fe2234faa8fb508f7b97c14affef066bb4376d9dda00820bf147969acb78b79907dbfa930c85f963dfd67fdc708675a3d1c63b2fb021cc51dbf9296b0b6210e006b41dc7f7e83bf2b1f8e38e6006df748c4e7b5cb7fd7e5481a0492b23dc008a0520be7b61639a47a0fa0050bb59ac69284314ca1aec59f1b2a825c91ead647fd55423bdd2bf8fb49943a4d637c31d60335d5b17e003220afe6d3d2df2ef69da1f082281a940891209c7fd4359cbebc6f1a8a5a63d3b5202fc00000000021a001211ea865ac495dec91fc0be50b924cd5fc145eb7fd4958cb68254c4e10d8bc135d77c63fea64295501fff1b24f2db68e7d76887f1e56289aefe67ff06c117fd67188f45ca8cd9ac053d85c044e2a4bf4c5272a5ffd21de6c80da79a7f7b1210d49608a52ccae2e4f67fd9b862069e89d8bf8aed6ea74c60faa6fd33e52f5ffb474ae2609ecf20dff74bb12798061af0ecd778c7fdda93c74196659a8c09e53fb6745b4ff115fd5e8dff982eb4007f46b6bae3d88dc2f958ca66a51507457fe2da6d1dd23a8e504be6b2acff78bd26fb92a9a59ff7f2cbdead86e4e043da1293a6d88779d66f114597fe91cf07a5e6d0e1db360bc2cef31ef27e03ed51cdff6a63c5dad898ed199d70041d7ec94b03023b74b77ff03a08d35cdf7209f6e774bdf83cfd4736871c865ff5a8d7c32c8e9e7d924eaf9a4800a8de145a888307ff7f32e6f76596602ea8ad27436b1f6dfa6f248b9dff5036f9234d93806c16299bace6ef0b0a4c8427a67ffffffffffffffffffffffffffffffffffffffeb25ff4bbd54a2402de39c6b225769ee93c35294f50b9c80080cd19089a699fd15752d8bc94e0920590db4bb9ff5036f9234d93806c16299bace6ef0b0a4c8425c9800fc5f72ca3208df609188b4207c302b8c978e1155ff5a8d7c32c8e9e7d924eaf9a4800a8de145a8848a8016e30f85a192f1e24c9f43d310ce10d81fc128b99ff6a63c5dad898ed199d70041d7ec94b03023b6f6c801d2592e22dc571afb4194d53008742d9046d547d9ff7f2cbdead86e4e043da1293a6d88779d66f10d9a802256c38be699a6573f61ac0498ba4b00eea028971ff982eb4007f46b6bae3d88dc2f958ca66a514ff538026479df96176274075129158b39f055902cc19b95ffb474ae2609ecf20dff74bb12798061af0ecd6eb180298e770ba35732653fac27a3fbb1d5b40b3ad82bdffd21de6c80da79a7f7b1210d49608a52ccae2db59802b6a73497dab3b1ef2743eca28839c0159bd6a7b1fff1b24f2db68e7d76887f1e56289aefe67ff06205802bca63414390e575a59c2c4adfd0400000000021a001211ea865ac495dec91fc0be50b924cd5fc13bc9802aabdc422d40704b66bc5b29c83ce29fcca2a5a22003220afe6d3d2df2ef69da1f082281a94089116bd80281ab7e5fb6d4dc23ff75fadf41849e9c65b871b60050bb59ac69284314ca1aec59f1b2a825c91ea41c80238f798a5c2e39c4d04fde33ae2406d694f49f7ca006b41dc7f7e83bf2b1f8e38e6006df748c4e7ad91801ddcb055704af7084683eb50010f9944bc892803e00820bf147969acb78b79907dbfa930c85f963d8ee8017376b430fca5ac40d3b78bbcfb52efd2a779ae8e00943f36e021d536e6b477b0d6a630e11cdbadce38800fd9f0dc2b49d391149a29f55250aa6cc089d1ec200a13dc5d37adb1bb9b560098e38529e635b0360aa8008049eefa88464ea758fe4357e86c391078bff79a00a897ce8c53118d04369172916f4ab5224a8e3efc80000000000000000000000000000000000000013ae00aa106eac5cb50f499803b9c0ed15c35294f50b9c (number i)

def directions : Directions 34 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff7f418bee672c84e3f5f4c919bfda0044c62a44f200ac2e09ca38c49462dcd06492afa453b68e0346ba7ff02e5742d2759a42955ce4ea05afa1b7075fc11fa00a355803ae8a147ddac101aa1da251a096a7523997fe8f27dc907710be2abbd321cd8941690391de77ce0094ed0e100e6112f834ffaf9c118b31b004d44d367fe27f9c52732e933d55b7521ec32ea6f805da0daa20081724e52801d8a1e520daf94dfccb545168639fc7fdd0deadfebb6cdf28876b854791fa4fce6391db0600698f125aaf2455f625fbbafa133f6bad9c4dcd747fd8ccdf57f7c83ed47d0e2c2442311056ef2752812004e139961e67ca12230dd1a0b0505fa7ddee05f157fd5e18fc6bbe4e15b4efcdd4c9fd2b1c6d82ea5346002fef790f25ad1f67a0485bf1997308819e1983f37fd4656f0f071eda003ab31997750eb398e435429c200102974d24599deaf5de0ee42ef49afc96d6328ac7fd4656f0f071eda003ab31997750eb398e435429c1ffefd68b2dba662150a21f11bd10b65036929cd7547fd5e18fc6bbe4e15b4efcdd4c9fd2b1c6d82ea5345ffd01086f0da52e0985fb7a40e668cf77e61e67c0d7fd8ccdf57f7c83ed47d0e2c2442311056ef2752811ffb1ec669e19835eddcf22e5f4fafa0582211fa0eb7fdd0deadfebb6cdf28876b854791fa4fce6391db05ff9670eda550dbaa09da044505ecc0945263b2328c7fe27f9c52732e933d55b7521ec32ea6f805da0daa1ff7e8db1ad7fe275e1adf2506b20334abae979c6047fe8f27dc907710be2abbd321cd8941690391de77cdff6b12f1eff19eed07cb005063ee74ce4ffb2bb2ca7ff02e5742d2759a42955ce4ea05afa1b7075fc11f9ff5caa7fc5175eb82253efe55e25dae5f6958adc677ff7f418bee672c84e3f5f4c919bfda0044c62a44f1ff53d1f635c73b6b9d232f9b6d505bac4971fcb9468000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf00000000000080080be741198d37b1c0a0b36e64025ffbb39d5bb11ff53d1f635c73b6b9d232f9b6d505bac4971fcb946800fd1a8bd2d8a65bd6aa31b15fa505e48f8a03ee09ff5caa7fc5175eb82253efe55e25dae5f6958adc6780170d8236f88ef41d5442cde3276be96fc6e218835ff6b12f1eff19eed07cb005063ee74ce4ffb2bb2ca801d8063ad8cd16cc2aa48ade13cd15907fa25f2561ff7e8db1ad7fe275e1adf2506b20334abae979c6048022f215201449320d778947ab86e05b0319c6e24fdff9670eda550dbaa09da044505ecc0945263b2328c80273320a80837c12b82f1d3dbbdceefa910d8ad7f1ffb1ec669e19835eddcf22e5f4fafa0582211fa0eb802a1e7039441b1ea4b10322b3602d4e3927d15acbdffd01086f0da52e0985fb7a40e668cf77e61e67c0d802b9a90f0f8e125ffc54ce6688af14c671bcabd641ffefd68b2dba662150a21f11bd10b65036929cd754802b9a90f0f8e125ffc54ce6688af14c671bcabd64200102974d24599deaf5de0ee42ef49afc96d6328ac802a1e7039441b1ea4b10322b3602d4e3927d15acbe002fef790f25ad1f67a0485bf1997308819e1983f380273320a80837c12b82f1d3dbbdceefa910d8ad7f2004e139961e67ca12230dd1a0b0505fa7ddee05f158022f215201449320d778947ab86e05b0319c6e24fe00698f125aaf2455f625fbbafa133f6bad9c4dcd74801d8063ad8cd16cc2aa48ade13cd15907fa25f25620081724e52801d8a1e520daf94dfccb545168639fc80170d8236f88ef41d5442cde3276be96fc6e2188360094ed0e100e6112f834ffaf9c118b31b004d44d36800fd1a8bd2d8a65bd6aa31b15fa505e48f8a03ee0a00a355803ae8a147ddac101aa1da251a096a75239980080be741198d37b1c0a0b36e64025ffbb39d5bb1200ac2e09ca38c49462dcd06492afa453b68e0346ba800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 34 := fun i =>
  if i.val < 17 then
    if i.val < 8 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            (0,17)
          else
            (1,18)
        else
          if i.val < 3 then
            (2,19)
          else
            (3,20)
      else
        if i.val < 6 then
          if i.val < 5 then
            (4,21)
          else
            (5,22)
        else
          if i.val < 7 then
            (6,23)
          else
            (7,24)
    else
      if i.val < 12 then
        if i.val < 10 then
          if i.val < 9 then
            (8,25)
          else
            (9,26)
        else
          if i.val < 11 then
            (10,27)
          else
            (11,28)
      else
        if i.val < 14 then
          if i.val < 13 then
            (12,29)
          else
            (13,30)
        else
          if i.val < 15 then
            (14,31)
          else
            if i.val < 16 then
              (15,32)
            else
              (16,33)
  else
    if i.val < 26 then
      if i.val < 21 then
        if i.val < 19 then
          if i.val < 18 then
            (1,17)
          else
            (2,18)
        else
          if i.val < 20 then
            (3,19)
          else
            (4,20)
      else
        if i.val < 23 then
          if i.val < 22 then
            (5,21)
          else
            (6,22)
        else
          if i.val < 24 then
            (6,24)
          else
            if i.val < 25 then
              (7,25)
            else
              (8,26)
    else
      if i.val < 30 then
        if i.val < 28 then
          if i.val < 27 then
            (9,27)
          else
            (10,28)
        else
          if i.val < 29 then
            (12,28)
          else
            (13,29)
      else
        if i.val < 32 then
          if i.val < 31 then
            (14,30)
          else
            (15,31)
        else
          if i.val < 33 then
            (16,32)
          else
            if i.val < 34 then
              (17,33)
            else
              (0,0)

def localRows : Rows 34 := fun i =>
  if i.val < 17 then
    if i.val < 8 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 17]
        else
          if i.val < 3 then
            [2, 18]
          else
            [3, 19]
      else
        if i.val < 6 then
          if i.val < 5 then
            [4, 20]
          else
            [5, 21]
        else
          if i.val < 7 then
            [6, 22, 23]
          else
            [7, 24]
    else
      if i.val < 12 then
        if i.val < 10 then
          if i.val < 9 then
            [8, 25]
          else
            [9, 26]
        else
          if i.val < 11 then
            [10, 27]
          else
            [11]
      else
        if i.val < 14 then
          if i.val < 13 then
            [12, 28]
          else
            [13, 29]
        else
          if i.val < 15 then
            [14, 30]
          else
            if i.val < 16 then
              [15, 31]
            else
              [16, 32]
  else
    if i.val < 26 then
      if i.val < 21 then
        if i.val < 19 then
          if i.val < 18 then
            [0, 17, 33]
          else
            [1, 18]
        else
          if i.val < 20 then
            [2, 19]
          else
            [3, 20]
      else
        if i.val < 23 then
          if i.val < 22 then
            [4, 21]
          else
            [5, 22]
        else
          if i.val < 24 then
            [6]
          else
            if i.val < 25 then
              [7, 23]
            else
              [8, 24]
    else
      if i.val < 30 then
        if i.val < 28 then
          if i.val < 27 then
            [9, 25]
          else
            [10, 26]
        else
          if i.val < 29 then
            [11, 27, 28]
          else
            [12, 29]
      else
        if i.val < 32 then
          if i.val < 31 then
            [13, 30]
          else
            [14, 31]
        else
          if i.val < 33 then
            [15, 32]
          else
            if i.val < 34 then
              [16, 33]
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
theorem checkedFrom0 : Segment sampleCheck 0 12 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom12 : Segment sampleCheck 12 24 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom24 : Segment sampleCheck 24 36 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom36 : Segment sampleCheck 36 48 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order34
