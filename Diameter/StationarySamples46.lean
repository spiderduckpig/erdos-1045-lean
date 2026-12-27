module

public import Diameter.StationaryFast
public import Diameter.StationaryHalf
public import Diameter.StationaryDirections
public import Diameter.StationaryGrid46

@[expose] public section

namespace Erdos1045.Stationary.Order46

open Grid

def center : Input 46 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000806ccd8ab30b47a3edc72c8f11347a634e92551ee4203175d23f1c726003f8dd1730ddaed29325fcf680480f1b6a05f0258a9762ab2f6aa5c8681f8e3bfdc4ea040b2b450fd3bb93fd38c4fbdf1a60f25b579b53fe80fee81124643325665381511dc0ebb245746fa95760398f385385502ffb4bc03885ce29b5c91d6c49ac180b353a1b6c24f8444013552dd9c71ea69e019241f60150c3b93b38189b4204708a2a404ecc22cd679a30808a05738979d8443faa403cd800e73c02a9649fde60396b189e79c52c2fefb012de496ce2c2fddd7a979811185bc193c5b951f86a262288c0be852fdd21c892047b57e22b3e4c23438fb8c1f3925100a47142e251811185bc193c5b951f86a262288c0be852fdd21c8920396b189e79c52c2fefb012de496ce2c2fddd7a979808a05738979d8443faa403cd800e73c02a9649fde60150c3b93b38189b4204708a2a404ecc22cd679a3080b353a1b6c24f8444013552dd9c71ea69e019241f60398f385385502ffb4bc03885ce29b5c91d6c49ac180fee81124643325665381511dc0ebb245746fa9576040b2b450fd3bb93fd38c4fbdf1a60f25b579b53fe80f1b6a05f0258a9762ab2f6aa5c8681f8e3bfdc4ea03175d23f1c726003f8dd1730ddaed29325fcf6804806ccd8ab30b47a3edc72c8f11347a634e92551ee421c631a51f7a9107074c40f837911108956cc5fddef86d6ba1d0415a1777c277bc6528ec70f721482a9b0a1ae1cd8e74bcd690eaffa8b5333eb43fe1f27050af86b1f4e0b4719fe8fc27a19b47c746d0a25a7776b261b01139e420277c5381d293614e02ea1afc6a1248686e605a5ce2bd1b8547189b2d6e713f0c53a1684e8e1cbb8604d1ae4a9f2e811e60ac9463b87cdfd675c687433c119d275e52a7cf4ba3bbda6da66f1b9747f121beb3f543da04672722fdc37cbe03b2b69d1d7d36286b735baed4a071b8610a540399eebe6599c870f7ee1a6ab9cb95e4f202cb89debde7b391b27a7b6719a0869aae72e5793c80b2e277af79ece46c9e9ed9c66821adcd6ebb5281c6e18429500e67baf9966721c3dfb86facfd50f68119c9c8bf70df2f80ecada7475f4d8a1d0cf046749d794a9f3d2e8eef69b699bc6e5d1fc4872ee181346b92a7cba047982b2518ee1f37f59d71a1b98169738af46e151c626cb5b9c4fc314e85a13a386c044e790809df14e074a4d85380ba86bf1a84921a1ac7d382d1c67fa3f09e866d1f1d1b428969dddac986b873639d2f35a43abfea2d4ccfad0ff87c9c142be1b5ae874105685ddf09def194a3b1c3dc8520aa6c28718c6947dea441c1d3103e0de44442255b317f77be1d1141aadc361451a0add097024cbcfc6d1eb66ea17ffa0d1f426a583aeb2fd1cbed668e929ced6f28fb600aaaa2732499a92e26cb353e1c2d13f83a52002977ff42cfad30ae58ac768eb22a439eb95929d56ee1d600a69e8378968579f34579511e3f8d730577235a5e7fee7dc9607bbdfe2378dc80cc2cfa692e760825d12009f6888ba1aa8745977f36adee4667243c0aa27df7fe91ac4d06621f3066bdc9472ed1527b237285a9ce00952a4c3e6082096c9bd834135f20f27b4c2c00677fe41da31fde010f40e3092b31b7ba1c2568723dce60088144fa3ba5ef2092866be797e15b321f5370ca97fdf9e3c1bf5eeae499b117bdbbd31e79aa0a9739b6007864b0b52432bd6f44f51c227bf7404ba3b0f2517fdbb22fa7820ebcf91f981543b3701f5d60b946eca0066668ea26c571a86e07a3bb46088f6e0185f31e57fd86db8c5e05e926e2fd612cb952b6c587ae45c636005279adca420e191fda471d51afd7aad6045e500d7fd63ce6978b4f91f2fb78a4367d6364dce70626ffa003c44189c010bd04785195509dddebfee9dac5e6a7fd4d24f535689c861ebb57bc71a0918b6ab0fb509a0025083fea6b21c7f2e4a41fac3ed4c1a958cf83d77fd4359cbebc6f1a8a5a63d3b5202fc000000000192000d3aee456019c192d645a11a76dbefd04b5e4aaf7fd469f5ad8bfff1c510b2d7955be9833c935e060b9fff54e193b74ad636f1faa4430b5af6bf7c800e8e67fd56e91890bdc9f25de6d513f8475f7e569e71e2f5ffddb428f49217b9279745635264b170c84060fa277fd73eb757355da34153e32cf2177f3b0827bab4d59ffc6de61a44d55c1a2288d3ef7f7c16f5c81ef63527fd9d0fd2921d5eb7f255232f5ac034f4fdd1937cf9ffb13fd63320088911fa46b3ca87ed3bddfe3a41897fdcbf5cdcda38999dccd5731a87d601c8677dadff5ff9c67be2a2e20e6556db91e2851932f88319a33fb7fe05e81a86ad935f1191d932953c478c4126478c21ff894cfd0c8006c958a7d25ef5b36f4532640f924d7fe49c25c19b36a7d11c841e3e2fd126f04de663785ff7856818805978467b09f6824636344ac1319f7e37fe963ffde5a64de8308f1e2a4a89ea09fe161ea841ff69d6b93905a6cc65b487548446a10b371f1dbe7c7fee9f38b446ce3b3661fba72c5b3cedd385eebcd7dff5e13a070e8674e41d0bfdd4a606b387bdd54294e7ff434c6334ade11c2669927c152706368a63206e95ff5545f5a738e24f09e5079e532fd2003b290494cf7ffa09c56576ce9034d5ce6ca8a5b11a885aa6b448dff4f983f1df1a477dcbac27294506883039a928ece7ffffffffffffffffffffffffffffffffffffffeaf9ff4d262a90fcbc25b27676ff31731fd9d8ee0ec6b38005f63a9a89316fcb2a3193575a4ee577a559491fdff4f983f1df1a477dcbac27294506883039a928d67800bcb39ccb521ee3d9966d83ead8f9c9759cdf6949ff5545f5a738e24f09e5079e532fd2003b29049209801160c74bb931c4c99e0458d3a4c3122c7a1140c75ff5e13a070e8674e41d0bfdd4a606b387bdd54253880169c0021a59b217cf70e1d5b57615f601e9e13475ff69d6b93905a6cc65b487548446a10b371f1db92b801b63da3e64c9582ee37be1c1d02ed90fb2199a895ff7856818805978467b09f6824636344ac1319f172801fa17e579526ca0ee6e26cd6ac3b873bed9b857f5ff894cfd0c8006c958a7d25ef5b36f4532640f8add802340a32325c76662332a8ce57829fe379882508a1ff9c67be2a2e20e6556db91e2851932f88319a2bb180262f02d6de2a1480daadcd0a53fcb0b022e6c7085ffb13fd63320088911fa46b3ca87ed3bddfe3a388f8028c148a8caa25cbeac1cd30de880c4f7d8454a539ffc6de61a44d55c1a2288d3ef7f7c16f5c81ef59bc802a916e76f42360da2192aec07b8a081a9618e14f9ffddb428f49217b9279745635264b170c84060f025802b960a5274000e3aef4d286aa4167cc36ca1f9cc5fff54e193b74ad636f1faa4430b5af6bf7c800dea6802bca63414390e575a59c2c4adfd04000000000192000d3aee456019c192d645a11a76dbefd04b5e4062802b2db0aca976379e144a8438e5f6e74954f04b81e0025083fea6b21c7f2e4a41fac3ed4c1a958cf79b08029c3196874b06e0d04875bc9829c9b2318f9d9e36003c44189c010bd04785195509dddebfee9dac5498802792473a1fa16d91d029ed346ad493a7851ba4d32005279adca420e191fda471d51afd7aad6045e46bf80244dd0587df14306e067eabc4c8fe0a29f46ba94e0066668ea26c571a86e07a3bb46088f6e0185f295b802061c3e40a1151b664ee842442ce18655f568e29e007864b0b52432bd6f44f51c227bf7404ba3b0eab4801be25ce021fef0bf1cf6d4ce4845e3da978dc431e0088144fa3ba5ef2092866be797e15b321f537061a8016e53b2f99de0cf994236b8d12ead84dc8d7a794a00952a4c3e6082096c9bd834135f20f27b4c2bfb05801182369f844201dc87237f33d30596d189f7dc86e009f6888ba1aa8745977f36adee4667243c0aa23c1800bd3052cf51a75389714dd5bc6146a6d62a91455a00a69e8378968579f34579511e3f8d7305772357978005f2e0bd95a7c514d02e341299716d631290d987200aaaa2732499a92e26cb353e1c2d13f83a5200131800000000000000000000000000000000000000142a00ab79449b1943515fa358618871a1d9d8ee0ec6b3 (number i)

def directions : Directions 46 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ffa0984e1c2b6bd156c3d403da5c30e2c833ba0c6600ad87e4ec8308a99b39ccffe4bfd93079670e525f7ff42f793d4592694329c11e906f22914be614765ba00a8aab45af755829c3522c58c5359b0d92f4bb3d97fee8dc4f1f3e359d1cd29b91af02f61fa39856057a00a0a92d5e9336227c7f013135de7de81145ce7a337fe93f433138dded4a815b18bb6bb936855db5f47920095a97dbe317f631501e13d95baf990f856ce09cf7fe45d426c1ba0c0fe360c380a9d2c08e5fd43ffc120087e018e83af36b151b80831721b12ebffc741b547fdfff0ba4e22103962d8cb1eadb55e7555bc32e5ca00778ebdd1f94b8c72ba9a9193ca5df454278646ab7fdc3973643be4d5a413852dddac55cd18ae51807be0065033d7030e5eee2359c8a064a3d2066e8a4457e7fd91e76637e4d9e1b73f177034cf0961b0bb713b7a00509607a028d6f0170071beae3c86d10456c875dd7fd6bce3c5a7cbdc9ae98ef588183d398c105e0a42e003aa8856ac808a5a41f46307d9ea06d065e95ac2f7fd520167837e8e8a7d482b5d6dd8c9603f1195d1c20023a3487cf5e2c5ce22643f0ca1a4ea464b6d794a7fd44fbf0ca3f391ea5a5aeaf4892842684daccd096000bf4187c7ddb2741367b7c50cd979cb85f4b19e77fd44fbf0ca3f391ea5a5aeaf4892842684daccd095fff40be7838224d8bec98483af32686347a0b4e6197fd520167837e8e8a7d482b5d6dd8c9603f1195d1c1ffdc5cb7830a1d3a31dd9bc0f35e5b15b9b49286b67fd6bce3c5a7cbdc9ae98ef588183d398c105e0a42dffc5577a9537f75a5be0b9cf82615f92f9a16a53d17fd91e76637e4d9e1b73f177034cf0961b0bb713b79ffaf69f85fd7290fe8ff8e4151c3792efba9378a237fdc3973643be4d5a413852dddac55cd18ae51807bdff9afcc28fcf1a111dca6375f9b5c2df99175bba827fdfff0ba4e22103962d8cb1eadb55e7555bc32e5c9ff8871422e06b4738d45656e6c35a20babd879b9557fe45d426c1ba0c0fe360c380a9d2c08e5fd43ffc11ff781fe717c50c94eae47f7ce8de4ed140038be4ac7fe93f433138dded4a815b18bb6bb936855db5f4791ff6a568241ce809ceafe1ec26a45066f07a931f6317fee8dc4f1f3e359d1cd29b91af02f61fa398560579ff5f56d2a16cc9dd8380fececa218217eeba3185cd7ff42f793d4592694329c11e906f22914be614765b9ff57554ba508aa7d63cadd3a73aca64f26d0b44c277ffa0984e1c2b6bd156c3d403da5c30e2c833ba0c65ff52781b137cf75664c633001b4026cf8698f1ada18000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008005f67b1e3d4942ea93c2bfc25a3cf1d37cc45f39dff52781b137cf75664c633001b4026cf8698f1ada1800bd086c2ba6d96bcd63ee16f90dd6eb419eb89a49ff57554ba508aa7d63cadd3a73aca64f26d0b44c278011723b0e0c1ca62e32d646e50fd09e05c67a9fa89ff5f56d2a16cc9dd8380fececa218217eeba3185cd8016c0bccec72212b57ea4e7449446c97aa24a0b871ff6a568241ce809ceafe1ec26a45066f07a931f631801ba2bd93e45f3f01c9f3c7f562d3f71a02bc003f1ff781fe717c50c94eae47f7ce8de4ed140038be4ac802000f45b1ddefc69d2734e1524aa18aaa43cd1a39ff8871422e06b4738d45656e6c35a20babd879b9558023c68c9bc41b2a5bec7ad22253aa32e751ae7f845ff9afcc28fcf1a111dca6375f9b5c2df99175bba828026e1899c81b261e48c0e88fcb30f69e4f448ec489ffaf69f85fd7290fe8ff8e4151c3792efba9378a238029431c3a5834236516710a77e7c2c673efa1f5bd5ffc5577a9537f75a5be0b9cf82615f92f9a16a53d1802adfe987c81717582b7d4a29227369fc0ee6a2e41ffdc5cb7830a1d3a31dd9bc0f35e5b15b9b49286b6802bb040f35c0c6e15a5a5150b76d7bd97b25332f6dfff40be7838224d8bec98483af32686347a0b4e619802bb040f35c0c6e15a5a5150b76d7bd97b25332f6e000bf4187c7ddb2741367b7c50cd979cb85f4b19e7802adfe987c81717582b7d4a29227369fc0ee6a2e420023a3487cf5e2c5ce22643f0ca1a4ea464b6d794a8029431c3a5834236516710a77e7c2c673efa1f5bd6003aa8856ac808a5a41f46307d9ea06d065e95ac2f8026e1899c81b261e48c0e88fcb30f69e4f448ec48a00509607a028d6f0170071beae3c86d10456c875dd8023c68c9bc41b2a5bec7ad22253aa32e751ae7f8460065033d7030e5eee2359c8a064a3d2066e8a4457e802000f45b1ddefc69d2734e1524aa18aaa43cd1a3a00778ebdd1f94b8c72ba9a9193ca5df454278646ab801ba2bd93e45f3f01c9f3c7f562d3f71a02bc003f20087e018e83af36b151b80831721b12ebffc741b548016c0bccec72212b57ea4e7449446c97aa24a0b8720095a97dbe317f631501e13d95baf990f856ce09cf8011723b0e0c1ca62e32d646e50fd09e05c67a9fa8a00a0a92d5e9336227c7f013135de7de81145ce7a33800bd086c2ba6d96bcd63ee16f90dd6eb419eb89a4a00a8aab45af755829c3522c58c5359b0d92f4bb3d98005f67b1e3d4942ea93c2bfc25a3cf1d37cc45f39e00ad87e4ec8308a99b39ccffe4bfd93079670e525f800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 46 := fun i =>
  if i.val < 23 then
    if i.val < 11 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            (0,23)
          else
            (1,24)
        else
          if i.val < 3 then
            (2,25)
          else
            if i.val < 4 then
              (3,26)
            else
              (4,27)
      else
        if i.val < 8 then
          if i.val < 6 then
            (5,28)
          else
            if i.val < 7 then
              (6,29)
            else
              (7,30)
        else
          if i.val < 9 then
            (8,31)
          else
            if i.val < 10 then
              (9,32)
            else
              (10,33)
    else
      if i.val < 17 then
        if i.val < 14 then
          if i.val < 12 then
            (11,34)
          else
            if i.val < 13 then
              (12,35)
            else
              (13,36)
        else
          if i.val < 15 then
            (14,37)
          else
            if i.val < 16 then
              (15,38)
            else
              (16,39)
      else
        if i.val < 20 then
          if i.val < 18 then
            (17,40)
          else
            if i.val < 19 then
              (18,41)
            else
              (19,42)
        else
          if i.val < 21 then
            (20,43)
          else
            if i.val < 22 then
              (21,44)
            else
              (22,45)
  else
    if i.val < 34 then
      if i.val < 28 then
        if i.val < 25 then
          if i.val < 24 then
            (1,23)
          else
            (2,24)
        else
          if i.val < 26 then
            (3,25)
          else
            if i.val < 27 then
              (4,26)
            else
              (5,27)
      else
        if i.val < 31 then
          if i.val < 29 then
            (6,28)
          else
            if i.val < 30 then
              (7,29)
            else
              (8,30)
        else
          if i.val < 32 then
            (8,32)
          else
            if i.val < 33 then
              (9,33)
            else
              (10,34)
    else
      if i.val < 40 then
        if i.val < 37 then
          if i.val < 35 then
            (11,35)
          else
            if i.val < 36 then
              (12,36)
            else
              (13,37)
        else
          if i.val < 38 then
            (14,38)
          else
            if i.val < 39 then
              (16,38)
            else
              (17,39)
      else
        if i.val < 43 then
          if i.val < 41 then
            (18,40)
          else
            if i.val < 42 then
              (19,41)
            else
              (20,42)
        else
          if i.val < 44 then
            (21,43)
          else
            if i.val < 45 then
              (22,44)
            else
              (23,45)

def localRows : Rows 46 := fun i =>
  if i.val < 23 then
    if i.val < 11 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 23]
        else
          if i.val < 3 then
            [2, 24]
          else
            if i.val < 4 then
              [3, 25]
            else
              [4, 26]
      else
        if i.val < 8 then
          if i.val < 6 then
            [5, 27]
          else
            if i.val < 7 then
              [6, 28]
            else
              [7, 29]
        else
          if i.val < 9 then
            [8, 30, 31]
          else
            if i.val < 10 then
              [9, 32]
            else
              [10, 33]
    else
      if i.val < 17 then
        if i.val < 14 then
          if i.val < 12 then
            [11, 34]
          else
            if i.val < 13 then
              [12, 35]
            else
              [13, 36]
        else
          if i.val < 15 then
            [14, 37]
          else
            if i.val < 16 then
              [15]
            else
              [16, 38]
      else
        if i.val < 20 then
          if i.val < 18 then
            [17, 39]
          else
            if i.val < 19 then
              [18, 40]
            else
              [19, 41]
        else
          if i.val < 21 then
            [20, 42]
          else
            if i.val < 22 then
              [21, 43]
            else
              [22, 44]
  else
    if i.val < 34 then
      if i.val < 28 then
        if i.val < 25 then
          if i.val < 24 then
            [0, 23, 45]
          else
            [1, 24]
        else
          if i.val < 26 then
            [2, 25]
          else
            if i.val < 27 then
              [3, 26]
            else
              [4, 27]
      else
        if i.val < 31 then
          if i.val < 29 then
            [5, 28]
          else
            if i.val < 30 then
              [6, 29]
            else
              [7, 30]
        else
          if i.val < 32 then
            [8]
          else
            if i.val < 33 then
              [9, 31]
            else
              [10, 32]
    else
      if i.val < 40 then
        if i.val < 37 then
          if i.val < 35 then
            [11, 33]
          else
            if i.val < 36 then
              [12, 34]
            else
              [13, 35]
        else
          if i.val < 38 then
            [14, 36]
          else
            if i.val < 39 then
              [15, 37, 38]
            else
              [16, 39]
      else
        if i.val < 43 then
          if i.val < 41 then
            [17, 40]
          else
            if i.val < 42 then
              [18, 41]
            else
              [19, 42]
        else
          if i.val < 44 then
            [20, 43]
          else
            if i.val < 45 then
              [21, 44]
            else
              [22, 45]

set_option maxHeartbeats 12000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem nearby : Nearby directions (regular 46) :=
  nearby_of_check (terms := 70) (by decide +kernel)

set_option maxHeartbeats 9000000 in
theorem size_checked : checkWide center = true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

def sampleCheck : ℕ → Bool :=
  upperColumn edges localRows directions center jgrid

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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom135 : Segment sampleCheck 135 141 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  check_upper (by decide : 46 ≤ 126) separation_checked size_checked nearby rows_checked
    (Packed.triangle_symm _ jgridRows)
    (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom0 checkedFrom9) (Grid.Segment.join checkedFrom18 checkedFrom27)) (Grid.Segment.join (Grid.Segment.join checkedFrom36 checkedFrom45) (Grid.Segment.join checkedFrom54 checkedFrom63))) (Grid.Segment.join (Grid.Segment.join (Grid.Segment.join checkedFrom72 checkedFrom81) (Grid.Segment.join checkedFrom90 checkedFrom99)) (Grid.Segment.join (Grid.Segment.join checkedFrom108 checkedFrom117) (Grid.Segment.join checkedFrom126 checkedFrom135))))

end Erdos1045.Stationary.Order46
