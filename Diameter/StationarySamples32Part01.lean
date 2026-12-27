module

public import Diameter.StationaryChunks
public import Diameter.StationaryGrid32
import Diameter.BuildGroup0105

@[expose] public section

namespace Erdos1045.Stationary.Order32

open Grid

def center : Input 32 := fun i =>
  SecantMatrix.signedDigit 170 0x200000000000000000000000000000000000000000080000000000000000000000000000000000000000020000000000000000000000000000000000000000008060f365b5083070847724be477715bdfa5c04b9476029ae44eb0e3977aae90d0f68fa2bbc9c05b0fc8ab80be02d44d00196f3cb06eb294cdc6a47af59040e6202c5d5a0b4519760af487cfdc55706d57a371628ab80755a5d85a9fdfccd5e393fe47a716756452952ca201155489d17339212ef156e0b2513b1802936952ce8087b0574557558ec5527a0d54989a4e65b6a79849a0285b41a5c89c510db76bdd4a22f2ed66cc4f1f54580a16d069722714436ddaf75288bcbb59b313c7d516021ec15d155d563b1549e8355262693996da9e612680455522745cce484bbc55b82c944ec600a4da54b3a01d5697616a7f7f33578e4ff91e9c59d5914a54b2880b175682d1465d82bd21f3f7155c1b55e8dc58a2ae02f80b51340065bcf2c1baca53371a91ebd641039880a6b913ac38e5deaba4343da3e8aef27016c3f22ae0183cd96d420c1c211dc92f91ddc56f7e97012e51d84ca3e4f8cc16de1d85cc6cc2695da67628c4c6ac0e126e90d31834a590409d51e50d876998df91ddc1e084960b3cd4f13f4f1201d81820543720303d5a7070612e789297fad702098028df2603ac3e3dfc736088184ee9e98632d078f56efa1f936d4729bea02780b216139af1bac51b74066889c71597acc29ea164069f6884b925ccb36f4e38929723c0410b1e2c00e4874fd0212b19049aa709eca4bf635e3f29c5cd6173db56dde84b925ccb36f4e38929723c0410b1e2c00e4874fd02139af1bac51b74066889c71597acc29ea164069f6884ee9e98632d078f56efa1f936d4729bea02780b21612e789297fad702098028df2603ac3e3dfc736088184960b3cd4f13f4f1201d81820543720303d5a70706126e90d31834a590409d51e50d876998df91ddc1e084ca3e4f8cc16de1d85cc6cc2695da67628c4c6ac0e13b4dd58160de2dae6c0b3545513069a5b82b270a97ff75eeac8f1f8bbd00a4d2bdedb11e85c05c61e4a200a8ff3158b2590bbf2c2259d40dee1b25629691bc7feef81e390df2b287306d4edef8c0e6a7ebe66a64600a0939504af61c235f1819f357ea1a838c496024b7fe72486384d269ab388d18db322dad234d2a1c04760091c24a933a9dd2ca805a51cc007eb5f99574727b7fe031f939e090ccecb3c7bcb471deb00c393d82d66007d2042c2b5a1f823ee4c234f25a8640c6557b1a37fda674435675b77958d520f97ef308561d590ef172006387990c7b73c38dccc525d2141387ad7d40116e7fd6ba18dd2d9b4f0032679fe17c4dc3b6b178dca7a0044730ca5837b090f9c9f17730805530b25d147347fd4a1d2d392ae2607aea43f86cdf0c54a90b64d51e002306cf248d65c21d09476f19a0d2245897ecc9847fd4359cbebc6f1a8a5a63d3b5202fc0000000000160000a637ae1172d6ad287eee79bc6cc55accc29f4d7fd5789f0a31929de28a4ec07d8f94871da9368d239ffdea63c21530c175a213c0d99cbaba40496d6940e7fd85d152d9d9244e314b7d046321cb0dc579bf6b11ffbe567faa7b8a2ec7524c7a371e5f999fc5a72fcb7fdcc0eb7f38d3cf57b8efbbc82e5edf00b38dffd45ffa107ff587c56e8a5edcfb6e0e2951c018339bba97fe1d893ee78489a3a0c8f1f6de6fad7f8e3c6a5199ff858702c93e865212500c459db8165f33b62786607fe82f993d3e479003b0340de2b417c66f051350e75ff6e8309f0737c48597e1ce5de98add0234f6cb93c7fef858ed20e16b32a2e1d1a95f5e6d2e068ca9d2f1ff5ce85346f65731fc379597e11210f3c0a46693557ff791dd4168963863f9f2601750ae528accba73f11ff5161dff3986d796516f4c4b2461fe003813f48fc7ffffffffffffffffffffffffffffffffffffffeb4dff4c6077aa7645f749c40e7f15df1b016ecb551e3480086e22be9769c79c060d9fe8af51ad753345898b5ff5161dff3986d796516f4c4b2461fe003813f470a80107a712df1e94cd5d1e2e56a0a192d1f973560779ff5ce85346f65731fc379597e11210f3c0a4668f898017d066c2c1b86ffc4fcbf21d4be83990faecad005ff6e8309f0737c48597e1ce5de98add0234f6cb3bf801e276c1187b765c5f370e092190528071c3959231ff858702c93e865212500c459db8165f33b6277f6d80233f1480c72c30a847104437d1a120ff4c71fecd9ffa107ff587c56e8a5edcfb6e0e2951c018339b38a8027a2ead2626dbb1ceb482fb9cde34f23a864085d1ffbe567faa7b8a2ec7524c7a371e5f999fc5a726a8802a8760f5ce6d621d75b13f82706b78e256c972619ffdea63c21530c175a213c0d99cbaba40496d68a40802bca63414390e575a59c2c4adfd040000000000160000a637ae1172d6ad287eee79bc6cc55accc29536802b5e2d2c6d51d9f8515bc079320f3ab56f49b32f6002306cf248d65c21d09476f19a0d2245897ecbf86802945e722d264b0ffcd98601e83b23c494e87245520044730ca5837b090f9c9f17730805530b25d13db1802598bbca98a4886a72adf06810cf7a9e2a6f12582006387990c7b73c38dccc525d2141387ad7d4008c4801fce06c61f6f33134c38434b8e214ff3c6c27ef76007d2042c2b5a1f823ee4c234f25a8640c6557aa4f8018db79c7b2d9654c772e724cdd252dcb2d5e41d260091c24a933a9dd2ca805a51cc007eb5f995746cc0801107e1c6f20d4d78cf92b121073f1958141997ebe00a0939504af61c235f1819f357ea1a838c495fe5f8008a115370e07442ff5b2d42124ee17a3fa39e425600a8ff3158b2590bbf2c2259d40dee1b2562968fbf80000000000000000000000000000000000000013ae00aab391b492cd22f6f0efe16cdd9d016ecb551e34 (number i)

def directions : Directions 32 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff774f63bdb30c0f6f7c97f6518d2b32a3968d28a200abcbeedb3589506907cb6c4e81e197403f591c4d7fef3df868f03fa72feb6525a2bdc11fc86e6832b2a00a1d430e844b4cbc9df7645045c5e5fdfa113b0c87fe7abd7a00011d878111494784b867f30ff6177a760091a4630c5ae7c01af7597c8bf23097613c7963d37fe1090f0f4deee11efca592d71eee9a7a6e08249a2007bdbc3c2c8447b840d69b4a38445961647df6d987fdb96e73ce9460ff94229a0dd0373da27b0e1a70b6006150a17fffb89e1fbbadae1ed1e6033c027a21637fd78af3c5eed2cd0d88226ebee8e8680817bb13ce20043081e5c3f016340526b697508fb80de465f35367fd50d0449329dabe5be0d24ec5f879a2ff029b8ece00222c2710933cfc2420da026b9cb533571a5cb5d87fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd50d0449329dabe5be0d24ec5f879a2ff029b8ecdffddd3d8ef6cc303dbdf25fd94634acca8e5a34a287fd78af3c5eed2cd0d88226ebee8e8680817bb13ce1ffbcf7e1a3c0fe9cbfad94968af7047f21b9a0caca7fdb96e73ce9460ff94229a0dd0373da27b0e1a70b5ff9eaf5e80004761e0445251e12e19fcc3fd85de9d7fe1090f0f4deee11efca592d71eee9a7a6e08249a1ff84243c3d37bb847bf2964b5c7bba69e9b82092687fe7abd7a00011d878111494784b867f30ff6177a75ff6e5b9cf3a5183fe508a683740dcf689ec3869c2d7fef3df868f03fa72feb6525a2bdc11fc86e6832b29ff5e2bcf17bb4b34362089bafba3a1a0205eec4f387ff774f63bdb30c0f6f7c97f6518d2b32a3968d28a1ff54341124ca76af96f83493b17e1e68bfc0a6e3b38000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf00000000000080088b09c424cf3f090836809ae72d4cd5c6972d761ff54341124ca76af96f83493b17e1e68bfc0a6e3b38010c207970fc058d0149ada5d423ee0379197cd4d9ff5e2bcf17bb4b34362089bafba3a1a0205eec4f38801854285fffee2787eeeb6b87b47980cf009e8858dff6e5b9cf3a5183fe508a683740dcf689ec3869c2d801ef6f0f0b2111ee1035a6d28e111658591f7db661ff84243c3d37bb847bf2964b5c7bba69e9b820926880246918c316b9f006bdd65f22fc8c25d84f1e58f4dff9eaf5e80004761e0445251e12e19fcc3fd85de9d8028750c3a112d32f277dd9141171797f7e844ec321ffbcf7e1a3c0fe9cbfad94968af7047f21b9a0caca802af2fbb6cd62541a41f2db13a07865d00fd647135ffddd3d8ef6cc303dbdf25fd94634acca8e5a34a28802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000802af2fbb6cd62541a41f2db13a07865d00fd64713600222c2710933cfc2420da026b9cb533571a5cb5d88028750c3a112d32f277dd9141171797f7e844ec3220043081e5c3f016340526b697508fb80de465f353680246918c316b9f006bdd65f22fc8c25d84f1e58f4e006150a17fffb89e1fbbadae1ed1e6033c027a2163801ef6f0f0b2111ee1035a6d28e111658591f7db662007bdbc3c2c8447b840d69b4a38445961647df6d98801854285fffee2787eeeb6b87b47980cf009e8858e0091a4630c5ae7c01af7597c8bf23097613c7963d38010c207970fc058d0149ada5d423ee0379197cd4da00a1d430e844b4cbc9df7645045c5e5fdfa113b0c880088b09c424cf3f090836809ae72d4cd5c6972d76200abcbeedb3589506907cb6c4e81e197403f591c4d800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 32 := fun i =>
  if i.val < 16 then
    if i.val < 8 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            (0,16)
          else
            (1,17)
        else
          if i.val < 3 then
            (2,18)
          else
            (3,19)
      else
        if i.val < 6 then
          if i.val < 5 then
            (4,20)
          else
            (5,21)
        else
          if i.val < 7 then
            (6,22)
          else
            (7,23)
    else
      if i.val < 12 then
        if i.val < 10 then
          if i.val < 9 then
            (8,24)
          else
            (9,25)
        else
          if i.val < 11 then
            (10,26)
          else
            (11,27)
      else
        if i.val < 14 then
          if i.val < 13 then
            (12,28)
          else
            (13,29)
        else
          if i.val < 15 then
            (14,30)
          else
            (15,31)
  else
    if i.val < 24 then
      if i.val < 20 then
        if i.val < 18 then
          if i.val < 17 then
            (1,16)
          else
            (2,17)
        else
          if i.val < 19 then
            (3,18)
          else
            (4,19)
      else
        if i.val < 22 then
          if i.val < 21 then
            (5,20)
          else
            (5,22)
        else
          if i.val < 23 then
            (6,23)
          else
            (7,24)
    else
      if i.val < 28 then
        if i.val < 26 then
          if i.val < 25 then
            (8,25)
          else
            (9,26)
        else
          if i.val < 27 then
            (10,27)
          else
            (12,27)
      else
        if i.val < 30 then
          if i.val < 29 then
            (13,28)
          else
            (14,29)
        else
          if i.val < 31 then
            (15,30)
          else
            if i.val < 32 then
              (16,31)
            else
              (0,0)

def localRows : Rows 32 := fun i =>
  if i.val < 16 then
    if i.val < 8 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 16]
        else
          if i.val < 3 then
            [2, 17]
          else
            [3, 18]
      else
        if i.val < 6 then
          if i.val < 5 then
            [4, 19]
          else
            [5, 20, 21]
        else
          if i.val < 7 then
            [6, 22]
          else
            [7, 23]
    else
      if i.val < 12 then
        if i.val < 10 then
          if i.val < 9 then
            [8, 24]
          else
            [9, 25]
        else
          if i.val < 11 then
            [10, 26]
          else
            [11]
      else
        if i.val < 14 then
          if i.val < 13 then
            [12, 27]
          else
            [13, 28]
        else
          if i.val < 15 then
            [14, 29]
          else
            [15, 30]
  else
    if i.val < 24 then
      if i.val < 20 then
        if i.val < 18 then
          if i.val < 17 then
            [0, 16, 31]
          else
            [1, 17]
        else
          if i.val < 19 then
            [2, 18]
          else
            [3, 19]
      else
        if i.val < 22 then
          if i.val < 21 then
            [4, 20]
          else
            [5]
        else
          if i.val < 23 then
            [6, 21]
          else
            [7, 22]
    else
      if i.val < 28 then
        if i.val < 26 then
          if i.val < 25 then
            [8, 23]
          else
            [9, 24]
        else
          if i.val < 27 then
            [10, 25]
          else
            [11, 26, 27]
      else
        if i.val < 30 then
          if i.val < 29 then
            [12, 28]
          else
            [13, 29]
        else
          if i.val < 31 then
            [14, 30]
          else
            if i.val < 32 then
              [15, 31]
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
theorem checkedFrom0 : Segment sampleCheck 0 13 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom13 : Segment sampleCheck 13 26 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom26 : Segment sampleCheck 26 39 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom39 : Segment sampleCheck 39 52 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order32
