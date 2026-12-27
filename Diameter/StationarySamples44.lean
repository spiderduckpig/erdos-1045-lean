module

public import Diameter.StationaryFast
public import Diameter.StationaryChunks
public import Diameter.StationaryGrid44

@[expose] public section

namespace Erdos1045.Stationary.Order44

open Grid

def center : Input 44 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000806e32ec89281f7de28e30ac3f87e7be1ebcb12f9520329033c4013e25e085a829e59cc65b417bf556be380f82e1c05f0d1d0cd532d1a90d5ae147a07988bc9e0423cbd360e773739d27bcff3759271b072d34a60d81003c74f3c5c982bfb94248ae13945946049389ac20367ccd3d76d139675371d928afdc0ec51d17eadc28084b0c474a12ae485ce6ce25a83b5698222bf1770a014965299bfa81cd2e5ff2fde62688698cbcbfbc0e80ab03139f95fac4126876430df57e0a6d2840ccae20360c028335100bc8a4980f356947986bc21e1833580ebf88ec713921b4c499db4f73368288414d6f4eee03afe23b1c4e486d312676d3dccda0a210535bd3bb80d8300a0cd4402f2292603cd5a51e61af087860cd602ac0c4e7e57eb1049a1d90c37d5f829b4a10332b88052594a66fea0734b97fcbf7989a21a632f2fef03a0212c311d284ab921739b3896a0ed5a6088afc5dc280d9f334f5db44e59d4dc764a2bf703b14745fab70a0400f1d3cf17260afee50922b84e516518124e26b08108f2f4d839dcdce749ef3fcdd649c6c1cb4d2983603e0b87017c34743354cb46a4356b851e81e622f2780ca40cf1004f8978216a0a79673196d05efd55af8e01b8cbb224a07df78a38c2b0fe1f9ef87af2c4be5486bf0d76dbd589e713076d40a5b7dc06c5d43970ef619e87b7238ab6d567e92990b7f5671a48290924829865abede569cf48140e458ab4ebb84e60e531bcfa1a195a84e490d9a700697377561ef19bb842e3d989a5866df63bb18fc0309eb47e260d3c062716fdb97c5461aad96da830b0ae3fbeee5e037f8ab17dc4e68c18186ee5ef4d9cac92fd2372a66820fe7c0c22a833de7a1b700c51295b7a0043d5d924922da0032b26695675869970666e07926a91042a95b08839273cad284e97619e4688c7294692c180289d468ce3ab032ad0c7e68866f403223af1068d8bdb60949e12baf02d012cf4b219e4688c7294692c180289d468ce3ab032ad0c7e68869970666e07926a91042a95b08839273cad284e9761b700c51295b7a0043d5d924922da0032b2669567586ee5ef4d9cac92fd2372a66820fe7c0c22a833de7a1aad96da830b0ae3fbeee5e037f8ab17dc4e68c181866df63bb18fc0309eb47e260d3c062716fdb97c546195a84e490d9a700697377561ef19bb842e3d989a5865abede569cf48140e458ab4ebb84e60e531bcfa1a19e87b7238ab6d567e92990b7f5671a4829092482986bf0d76dbd589e713076d40a5b7dc06c5d43970ef61bb411476fa13b181edf7214ad594f7aa12e58b8b77ff9bcce82aaa375a66c0d034df1a6779a9eac139ea00aaebce502b7281ee712c7913cb4d8f0a4fbc5fdb7ff38f53e76afc46e5ec0edd6e8e6d04a14343ff64600a676c7db3e9d475c5f27e5ccead316f61e29f0547fed9a8aab42992b7c04a884b0cd6dd91706fcbdb5a009e88a1a138b03a5a94484ddea91e93bd65c2e6247fe7fdcc85a231e7b3f953ea96918efaa6885e53a8e00934b1caaa8ca44d1661a3b71e31537d82ddd9f4a7fe2d67bd9ad7fe96c0263f7270219a6f2b6b31a58e0084f9792909e434db181e305195d7b47323f35aa67fde3f949437b3c83f5eb55f705eef27536a447dfaa0073df6f43c3a28789fe76455c3838bc76b511339f7fda52126ea0a01fbda22dfded640cceb0b13b48e3600605d0bf9bf95fd9ed49ba71d06091c8bb92646757fd785c6f64724ee431637f1ad1df11c30cfe4e770e004a027ed8217621681f78db623da98cae71a655137fd58b6c9a006b216ca46f143b38480a430e7ac244a00323ff661770e897c53c63f9cfee8f37ac9ba65377fd46ece7435322ef2d543a3140bad0fbf6584f77aa00199cfa1f6f68a197080bd8a307767eb2441334857fd4359cbebc6f1a8a5a63d3b5202fc00000000001600009b38cb2834a2e2b5a218ad74ac14f78c0e21667fd4e0c88aa19a2928dcbeb6aa0136ca4d46c9e1aedffe7bd746d993f557af2dcc690aed8b3705a8943f57fd66c931d7c0faa0c3b13536f1ac54713f6e81f269ffcf8579d62a5ce2c60e5dfa03e77b94d05ca3b8657fd8d09011ad837b0339b98eec5e950fa794b05e339ffb87213efc4efa931104426251306e789802270827fdbfe0d07c17c95eee65c92479a4c237fc14418f91ffa30525d9940713e44fa6052bcae6210a13e6079c7fdf8bfb2c57b2d37e6baf941f64ce2f9b81ac570c1ff8e87b7cecaa4c8c8fa8e9d13ad9be50e85ed57707fe3cc1875329a02054896853dc6a9400ba4b7f3565ff7c41aec1633413f931012a64a9c02fe6de2ab1547fe8a74b28af531473a791ca32ba426a9b49706faa5ff6c984842ad86331013ad08faaab4fc4d98a03dd87fee0424f94d1c1e0997ce8407e3fe39dfafce078f5ff5fdce4a7990855810c2faa917db90a224633d5337ff3c6a47ed5ed3c2b54e7a4d9598258fceeb7d5d79ff565162214206ffae46aa12eb480f0b40f9c2843e7ff9d09b7a91ea645768e3504d45f403a65f7257af5ff50271f2c1067538d69f4a8ca959b8eb4d88a4e697ffffffffffffffffffffffffffffffffffffffeb11ff4d7e4524058aca6b258b1ae8dfe5e6f2005e2a5e80062f64856e159ba8971cafb2ba0bfc59a08da5bc9ff50271f2c1067538d69f4a8ca959b8eb4d88a4cf5800c395b812a12c3d4ab185b26a67da703114827ab9ff565162214206ffae46aa12eb480f0b40f9c2815f8011fbdb06b2e3e1f668317bf81c01c6205031f6179ff5fdce4a7990855810c2faa917db90a224633d0fb801758b4d750aceb8c586e35cd45bd9564b68f8e2c9ff6c984842ad86331013ad08faaab4fc4d98a0385d801c33e78acd65fdfab7697ac23956bff45b480abb5ff7c41aec1633413f931012a64a9c02fe6de2aaab580207404d3a84d2c8194506be09b31d0647e53a74a1ff8e87b7cecaa4c8c8fa8e9d13ad9be50e85ed4fd2802401f2f83e836a1119a36db865b3dc803ebbe5a9dffa30525d9940713e44fa6052bcae6210a13e5ff2980272f6fee527c84fcc6467113a16af0586b4fa0bfdffb87213efc4efa931104426251306e789802267518029936ce283f055f3c4ecac90e53ab8ec0917e0239ffcf8579d62a5ce2c60e5dfa03e77b94d05ca3aea3802b1f37755e65d6d723414955fec935b2b9361df61ffe7bd746d993f557af2dcc690aed8b3705a8939d6802bca63414390e575a59c2c4adfd0400000000001600009b38cb2834a2e2b5a218ad74ac14f78c0e1720802b91318bcacdd10d2abc5cebf452f0409a7b08e5e00199cfa1f6f68a197080bd8a307767eb244132a4c802a749365ff94de935b90ebc4c7b7f5bcf1853e78600323ff661770e897c53c63f9cfee8f37ac9ba5b4180287a3909b8db11bce9c80e52e20ee3cf301b19a52004a027ed8217621681f78db623da98cae71a64b938025aded915f5fe0425dd202129bf3314f4ec4b886a00605d0bf9bf95fd9ed49ba71d06091c8bb9263d9d8021c06b6bc84c37c0a14aa08fa110d8ac95bb83b8a0073df6f43c3a28789fe76455c3838bc76b5112bb4801d29842652801693fd9c08d8fde6590d494ce79aa0084f9792909e434db181e305195d7b47323f353ce801802337a5dce184c06ac15696e71055977a1ae80600934b1caaa8ca44d1661a3b71e31537d82ddd99a88012657554bd66d483fb577b4f329226e8f903449de009e88a1a138b03a5a94484ddea91e93bd65c2e1d3800c70ac189503b91a13f122917192fb5ebcbc030ce00a676c7db3e9d475c5f27e5ccead316f61e29ed69800643317d555c8a5993f2fcb20e5988656153eee3600aaebce502b7281ee712c7913cb4d8f0a4fbc5e63800000000000000000000000000000000000000142a00abd15f2e2211f618526c7d3fde67e6f2005e2a5e (number i)

def directions : Directions 44 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff9c49871bb73564dc56d8bc8d3d1436e4bad7926a00ad6120e7226fd696963572add8306a0db6b8dcad7ff3a9ab36de6dc9d88e095e96fb80420de8895988e00a811272958034067cca4a4cc9e9785829c418ba67fedcf09615b1f59b6863954c7286a3ea445d59a9fe009f554f33aa85cb7dd52f5cba0ff3fa8ec1303e3b7fe85334f2491ec7cbaba5a6b36f50ed1bc1c55bb9a00935b1cf2a1803e72ff2f19b4b7452d4c0d7945f57fe352c1dcab84512b215b159ede8571439dda32e5e008460fba4397561e357b4e5ddf84ee6d2fd18d6317fdee7c116f1a2a7872a12c68881ec464b40b9ca73e0072b4f88d51eebb537a93a98485ea3af1889734697fdb2938c3579ff06340343992d22eb4acfca1ae82e005eb32c36db84e0d15169653242bc4b90f8ea911a7fd82aac33155e8d208ab428d17c03015c4fb3f07160048c3da7a93829925e71aace35e57056ee8a995817fd5fbb635a9ff2fe60cd6d6ccd85a1e9f58ef9d16a00315953248648d89dc7da85a411fef7c85dda99dd7fd4a7b7c637640a5a5a72a35489f3e57c9251c8d4e0018ed9e391232a6c8ea49d0dcb0baf246d14a1b667fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd4a7b7c637640a5a5a72a35489f3e57c9251c8d4dffe71261c6edcd593715b62f234f450db92eb5e49a7fd5fbb635a9ff2fe60cd6d6ccd85a1e9f58ef9d169ffcea6acdb79b7276238257a5bee010837a22566237fd82aac33155e8d208ab428d17c03015c4fb3f0715ffb73c25856c7d66da18e5531ca1a8fa9117566a7f7fdb2938c3579ff06340343992d22eb4acfca1ae82dffa14cd3c9247b1f2eae969acdbd43b46f07156ee67fdee7c116f1a2a7872a12c68881ec464b40b9ca73dff8d4b0772ae1144ac856c567b7a15c50e7768cb977fe352c1dcab84512b215b159ede8571439dda32e5dff7b9f045bc68a9e1ca84b1a2207b1192d02e729cf7fe85334f2491ec7cbaba5a6b36f50ed1bc1c55bb99ff6ca4e30d5e7fc18d00d0e64b48bad2b3f286ba0b7fedcf09615b1f59b6863954c7286a3ea445d59a9fdff60aab0cc557a34822ad0a345f00c05713ecfc1c57ff3a9ab36de6dc9d88e095e96fb80420de8895988dff57eed8d6a7fcbf98335b5b3361687a7d63be745a7ff9c49871bb73564dc56d8bc8d3d1436e4bad79269ff529edf18dd90296969ca8d5227cf95f2494723538000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf00000000000080063b678e448ca9b23a9274372c2ebc91b45286d99ff529edf18dd90296969ca8d5227cf95f249472353800c5654c92192362771f6a169047fbdf21776a6775ff57eed8d6a7fcbf98335b5b3361687a7d63be745a801230f69ea4e0a64979c6ab38d795c15bba2a65605ff60aab0cc557a34822ad0a345f00c05713ecfc1c58017accb0db6e13834545a594c90af12e43e3aa4469ff6ca4e30d5e7fc18d00d0e64b48bad2b3f286ba0b801cad3e23547baed4dea4ea61217a8ebc6225cd1a5ff7b9f045bc68a9e1ca84b1a2207b1192d02e729cf8021183ee90e5d5878d5ed39777e13b9b4bf46358c5ff8d4b0772ae1144ac856c567b7a15c50e7768cb978024d6c73ca8600f9cbfcbc66d2dd14b53035e517d5ffa14cd3c9247b1f2eae969acdbd43b46f07156ee68027d553cceaa172df754bd72e83fcfea3b04c0f8edffb73c25856c7d66da18e5531ca1a8fa9117566a7f802a0449ca5600d019f329293327a5e160a71062e99ffcea6acdb79b7276238257a5bee010837a2256623802b584839c89bf5a5a58d5cab760c1a836dae372b5ffe71261c6edcd593715b62f234f450db92eb5e49a802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000802b584839c89bf5a5a58d5cab760c1a836dae372b60018ed9e391232a6c8ea49d0dcb0baf246d14a1b66802a0449ca5600d019f329293327a5e160a71062e9a00315953248648d89dc7da85a411fef7c85dda99dd8027d553cceaa172df754bd72e83fcfea3b04c0f8ee0048c3da7a93829925e71aace35e57056ee8a995818024d6c73ca8600f9cbfcbc66d2dd14b53035e517d6005eb32c36db84e0d15169653242bc4b90f8ea911a8021183ee90e5d5878d5ed39777e13b9b4bf46358c60072b4f88d51eebb537a93a98485ea3af188973469801cad3e23547baed4dea4ea61217a8ebc6225cd1a6008460fba4397561e357b4e5ddf84ee6d2fd18d6318017accb0db6e13834545a594c90af12e43e3aa446a00935b1cf2a1803e72ff2f19b4b7452d4c0d7945f5801230f69ea4e0a64979c6ab38d795c15bba2a65606009f554f33aa85cb7dd52f5cba0ff3fa8ec1303e3b800c5654c92192362771f6a169047fbdf21776a677600a811272958034067cca4a4cc9e9785829c418ba680063b678e448ca9b23a9274372c2ebc91b45286d9a00ad6120e7226fd696963572add8306a0db6b8dcad800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 44 := fun i =>
  if i.val < 22 then
    if i.val < 11 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            (0,22)
          else
            (1,23)
        else
          if i.val < 3 then
            (2,24)
          else
            if i.val < 4 then
              (3,25)
            else
              (4,26)
      else
        if i.val < 8 then
          if i.val < 6 then
            (5,27)
          else
            if i.val < 7 then
              (6,28)
            else
              (7,29)
        else
          if i.val < 9 then
            (8,30)
          else
            if i.val < 10 then
              (9,31)
            else
              (10,32)
    else
      if i.val < 16 then
        if i.val < 13 then
          if i.val < 12 then
            (11,33)
          else
            (12,34)
        else
          if i.val < 14 then
            (13,35)
          else
            if i.val < 15 then
              (14,36)
            else
              (15,37)
      else
        if i.val < 19 then
          if i.val < 17 then
            (16,38)
          else
            if i.val < 18 then
              (17,39)
            else
              (18,40)
        else
          if i.val < 20 then
            (19,41)
          else
            if i.val < 21 then
              (20,42)
            else
              (21,43)
  else
    if i.val < 33 then
      if i.val < 27 then
        if i.val < 24 then
          if i.val < 23 then
            (1,22)
          else
            (2,23)
        else
          if i.val < 25 then
            (3,24)
          else
            if i.val < 26 then
              (4,25)
            else
              (5,26)
      else
        if i.val < 30 then
          if i.val < 28 then
            (6,27)
          else
            if i.val < 29 then
              (7,28)
            else
              (7,30)
        else
          if i.val < 31 then
            (8,31)
          else
            if i.val < 32 then
              (9,32)
            else
              (10,33)
    else
      if i.val < 38 then
        if i.val < 35 then
          if i.val < 34 then
            (11,34)
          else
            (12,35)
        else
          if i.val < 36 then
            (13,36)
          else
            if i.val < 37 then
              (14,37)
            else
              (16,37)
      else
        if i.val < 41 then
          if i.val < 39 then
            (17,38)
          else
            if i.val < 40 then
              (18,39)
            else
              (19,40)
        else
          if i.val < 42 then
            (20,41)
          else
            if i.val < 43 then
              (21,42)
            else
              (22,43)

def localRows : Rows 44 := fun i =>
  if i.val < 22 then
    if i.val < 11 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 22]
        else
          if i.val < 3 then
            [2, 23]
          else
            if i.val < 4 then
              [3, 24]
            else
              [4, 25]
      else
        if i.val < 8 then
          if i.val < 6 then
            [5, 26]
          else
            if i.val < 7 then
              [6, 27]
            else
              [7, 28, 29]
        else
          if i.val < 9 then
            [8, 30]
          else
            if i.val < 10 then
              [9, 31]
            else
              [10, 32]
    else
      if i.val < 16 then
        if i.val < 13 then
          if i.val < 12 then
            [11, 33]
          else
            [12, 34]
        else
          if i.val < 14 then
            [13, 35]
          else
            if i.val < 15 then
              [14, 36]
            else
              [15]
      else
        if i.val < 19 then
          if i.val < 17 then
            [16, 37]
          else
            if i.val < 18 then
              [17, 38]
            else
              [18, 39]
        else
          if i.val < 20 then
            [19, 40]
          else
            if i.val < 21 then
              [20, 41]
            else
              [21, 42]
  else
    if i.val < 33 then
      if i.val < 27 then
        if i.val < 24 then
          if i.val < 23 then
            [0, 22, 43]
          else
            [1, 23]
        else
          if i.val < 25 then
            [2, 24]
          else
            if i.val < 26 then
              [3, 25]
            else
              [4, 26]
      else
        if i.val < 30 then
          if i.val < 28 then
            [5, 27]
          else
            if i.val < 29 then
              [6, 28]
            else
              [7]
        else
          if i.val < 31 then
            [8, 29]
          else
            if i.val < 32 then
              [9, 30]
            else
              [10, 31]
    else
      if i.val < 38 then
        if i.val < 35 then
          if i.val < 34 then
            [11, 32]
          else
            [12, 33]
        else
          if i.val < 36 then
            [13, 34]
          else
            if i.val < 37 then
              [14, 35]
            else
              [15, 36, 37]
      else
        if i.val < 41 then
          if i.val < 39 then
            [16, 38]
          else
            if i.val < 40 then
              [17, 39]
            else
              [18, 40]
        else
          if i.val < 42 then
            [19, 41]
          else
            if i.val < 43 then
              [20, 42]
            else
              [21, 43]

set_option maxHeartbeats 3000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

def sampleCheck : ℕ → Bool :=
  sampleColumn edges localRows directions center jgrid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom0 : Segment sampleCheck 0 9 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom9 : Segment sampleCheck 9 18 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom18 : Segment sampleCheck 18 27 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom27 : Segment sampleCheck 27 36 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom36 : Segment sampleCheck 36 45 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom45 : Segment sampleCheck 45 54 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom54 : Segment sampleCheck 54 63 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom63 : Segment sampleCheck 63 72 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom72 : Segment sampleCheck 72 81 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom81 : Segment sampleCheck 81 90 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom90 : Segment sampleCheck 90 99 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom99 : Segment sampleCheck 99 108 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom108 : Segment sampleCheck 108 117 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom117 : Segment sampleCheck 117 126 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom126 : Segment sampleCheck 126 135 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom9 checkedFrom18)) (Grid.Segment.join (Grid.Segment.join checkedFrom27 checkedFrom36) (Grid.Segment.join checkedFrom45 checkedFrom54))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom63 checkedFrom72) (Grid.Segment.join checkedFrom81 checkedFrom90)) (Grid.Segment.join (Grid.Segment.join checkedFrom99 checkedFrom108) (Grid.Segment.join checkedFrom117 checkedFrom126))))

end Erdos1045.Stationary.Order44
