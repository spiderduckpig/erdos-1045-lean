module

public import Diameter.StationaryChunks
public import Diameter.StationarySparse
public import Diameter.StationaryGrid30

@[expose] public section

namespace Erdos1045.Stationary.Order30

open Grid

def center : Input 30 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000805c1b5cbd6d58a4196d527740f340bf7d572a0de0a0266d6ee7ca0cd2e0af118b4eb6d2e1096aa91e80e80aa8c820309e98cbf8f513a49468ace61e1a28749e0266d6ee7ca0cd2e0af118b4eb6d2e1096aa91e80e805c1b5cbd6d58a4196d527740f340bf7d572a0de0a01706d72f5b5629065b549dd03cd02fdf55ca837828099b5bb9f28334b82bc462d3adb4b8425aaa47a03a02aa32080c27a632fe3d44e9251a2b3987868a1d278099b5bb9f28334b82bc462d3adb4b8425aaa47a03a01706d72f5b5629065b549dd03cd02fdf55ca83782805c1b5cbd6d58a4196d527740f340bf7d572a0de0a0266d6ee7ca0cd2e0af118b4eb6d2e1096aa91e80e80aa8c820309e98cbf8f513a49468ace61e1a28749e0266d6ee7ca0cd2e0af118b4eb6d2e1096aa91e80e805c1b5cbd6d58a4196d527740f340bf7d572a0de0a11ec51c8081126573400fc60303b5257774741745a8454248753699964196ad090abfa61a203ac1f4f9ea1150921d4da6659065ab4242afe986880eb07d3e7a847b147202044995cd003f180c0ed495ddd1d05d16a1264064a40d12a5f78534d06df3b91ea547b843e11847b147202044995cd003f180c0ed495ddd1d05d16a1150921d4da6659065ab4242afe986880eb07d3e7a8454248753699964196ad090abfa61a203ac1f4f9ea11ec51c8081126573400fc60303b5257774741745a8499019290344a97de14d341b7cee47a951ee10f84611ec51c8081126573400fc60303b5257774741745a8454248753699964196ad090abfa61a203ac1f4f9ea1150921d4da6659065ab4242afe986880eb07d3e7a847b147202044995cd003f180c0ed495ddd1d05d16a1264064a40d12a5f78534d06df3b91ea547b843e117ff6dc4da60fcda48eea9c4945df81b87c61744ca0600a7f2f84ff34c2af2567e7da9b6f6d3b28dd4653a7fedfece9950a8d29720c2acc761a7d3012398e4926009e756c27701e7d3a785a64d12fc6bf1a0aeeb8267fe5d12eadefd1c2f51bed7b5652d3bad1e8b25fa5e008dcb118fc91518b133ab25b2b7254873bc19a0ca7fdeafa49f5323f854ab49f5253ad512a28e6d801820076afae543dede68f860821d9fe8d9330aa92f85b7fd8edbc3b446c910f66dbbef49ff0b338a304f40fe005a3b3dacaa167e80aa87d5f8c61fe3708d97fa2b7fd5a58fc722459d573505f2790a1683f86079c910e00380f412bfb5ba25239ea6c9a2fa9136c64df72657fd4359cbebc6f1a8a5a63d3b5202fc0000000002460013cdb50983d9495805d457a1058567e968e428267fd4b0bb5f01614e1862d20a690b266f22b966fcd75ffef240067d27c3818b04877a6b6d2696eedde84a47fd71177b4a7fce97cccad2ebbe5426b0aa608666b5ffcbaf764adf0c57b0d3dcf625ad4776a5dc3547cf7fdb394dba76129041fdd99849c31b4e9324b5344d5ffab11b0a79bd2e8aa141724cd46dee3708d97f9e87fe0352a0e982f44ede210e57605c0b28e44941a8b5ff8c5d91652da77d5cd5a48c309bc1b5a795f65c5b7fe6b1ecc5b0b87b81420f5da1a97e9c2195ce18831ff72669370bd654aacd75d23881966d7770732cd267fee646e10cc9d57953e76585ecd5c052e174da0361ff5e673966b3119df6c68082ac43554fa2db02411c7ff6f5eb27cf21a50289bbfd53cf417155d20c482b1ff5141107fc6b6771e400d718bd1c95962f08d9ef87ffffffffffffffffffffffffffffffffffffffeb4dff4b8984a6abd302feaaf0540e73c0391ee4d014a180090a14d830de5afd764402ac30be8eaa2df3b5539ff5141107fc6b6771e400d718bd1c95962f08d9ce580119b91ef3362a86ac189a7a132a3fad1e8b25d791ff5e673966b3119df6c68082ac43554fa2db023d1280194e133a4f47847ebdf0a25e568163de6a31e5755ff72669370bd654aacd75d23881966d7770732c758801fcad5f167d0bb121def1a89fa3f4d71bb6be3cc5ff8c5d91652da77d5cd5a48c309bc1b5a795f655108024c6b24589ed6fbe022667b63ce4b16cdb4aca7adffab11b0a79bd2e8aa141724cd46dee3708d97f1788028ee884b580316833352d1441abd94f559f798d4dffcbaf764adf0c57b0d3dcf625ad4776a5dc353e6b802b4f44a0fe9eb1e79d2df596f4d990dd469902eadffef240067d27c3818b04877a6b6d2696eedde7ab4802bca63414390e575a59c2c4adfd040000000002460013cdb50983d9495805d457a1058567e968e41e1a802a5a7038ddba62a8cafa0d86f5e97c079f8637bd200380f412bfb5ba25239ea6c9a2fa9136c64df68ad80271243c4bb936ef09924410b600f4cc75cfb0d3ba005a3b3dacaa167e80aa87d5f8c61fe3708d97f1348021505b60acdc07ab54b60adac52aed5d7192819be0076afae543dede68f860821d9fe8d9330aa92f0b6801a2ed152102e3d0ae41284a9ad2c452e174da262e008dcb118fc91518b133ab25b2b7254873bc199ac88012013166af572d68df3d53389e582cfedc671db36009e756c27701e7d3a785a64d12fc6bf1a0aeeb404800923b259f0325b711563b6ba207e47839e8bb5c8600a7f2f84ff34c2af2567e7da9b6f6d3b28dd46321800000000000000000000000000000000000000137e00a9dc9eb0c85a2eabd7d1b6657242391ee4d014a1 (number i)

def directions : Directions 30 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff6e53ab5bbcf6a246e78768b9253d41980787cb3200ab55a7c75518a5ad3e81cd22450bc91e8750ffdf7fee3053149eb753e2cb7bb8780d424437522a8281a00a004cb8bb212a07e61de7b32623004964a3ce8f17fe642b30dc55dfeeb5437ffcded1d2a194f90e15d6008db593a284771e8d71ff51747253694ff25e92cf7fdf750ef1e15c802ca74d3baa686f85bb90814ee9a007534daa757c3520b17bad4439258dfce94f26d107fda1384fadd3f90a8b25aab9f318600e5e3dd1429e005794c6828721caeb4b385895bfa08000000000007fd65a49a79d2bea5115c5b235fac359d510f9cb9ca003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf7fd4730622641552ce1fb3b845fa5f6e50a1bb63dee00124f37e92d9b81f0efdf29bdefdc9b4657de56237fd4730622641552ce1fb3b845fa5f6e50a1bb63dedffedb0c816d2647e0f1020d642102364b9a821a9dd7fd65a49a79d2bea5115c5b235fac359d510f9cb9c9ffc9df32e002aaac5dd93907214d4d16b00da16d317fda1384fadd3f90a8b25aab9f318600e5e3dd1429dffa86b397d78de3514b4c7a76a405f8000000000007fdf750ef1e15c802ca74d3baa686f85bb90814ee99ff8acb2558a83cadf4e8452bbc6da720316b0d92f07fe642b30dc55dfeeb5437ffcded1d2a194f90e15d5ff724a6c5d7b88e1728e00ae8b8dac96b00da16d317fee3053149eb753e2cb7bb8780d424437522a82819ff5ffb34744ded5f819e2184cd9dcffb69b5c3170f7ff6e53ab5bbcf6a246e78768b9253d41980787cb31ff54aa5838aae75a52c17e32ddbaf436e178af00218000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf00000000000080091ac54a443095db918789746dac2be67f87834d1ff54aa5838aae75a52c17e32ddbaf436e178af00218011cfaceb6148ac1d34844787f2bdbbc8add57d7e9ff5ffb34744ded5f819e2184cd9dcffb69b5c3170f8019bd4cf23aa20114abc8003212e2d5e6b06f1ea2dff724a6c5d7b88e1728e00ae8b8dac96b00da16d3180208af10e1ea37fd358b2c45597907a446f7eb1169ff8acb2558a83cadf4e8452bbc6da720316b0d92f08025ec7b0522c06f574da55460ce79ff1a1c22ebd65ffa86b397d78de3514b4c7a76a405f8000000000008029a5b65862d415aeea3a4dca053ca62aef0634639ffc9df32e002aaac5dd93907214d4d16b00da16d31802b8cf9dd9beaad31e04c47ba05a091af5e449c215ffedb0c816d2647e0f1020d642102364b9a821a9dd802b8cf9dd9beaad31e04c47ba05a091af5e449c21600124f37e92d9b81f0efdf29bdefdc9b4657de56238029a5b65862d415aeea3a4dca053ca62aef063463a003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf8025ec7b0522c06f574da55460ce79ff1a1c22ebd66005794c6828721caeb4b385895bfa080000000000080208af10e1ea37fd358b2c45597907a446f7eb116a007534daa757c3520b17bad4439258dfce94f26d108019bd4cf23aa20114abc8003212e2d5e6b06f1ea2e008db593a284771e8d71ff51747253694ff25e92cf8011cfaceb6148ac1d34844787f2bdbbc8add57d7ea00a004cb8bb212a07e61de7b32623004964a3ce8f180091ac54a443095db918789746dac2be67f87834d200ab55a7c75518a5ad3e81cd22450bc91e8750ffdf800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 30 := fun i =>
  if i.val < 15 then
    if i.val < 7 then
      if i.val < 3 then
        if i.val < 1 then
          (0,15)
        else
          if i.val < 2 then
            (1,16)
          else
            (2,17)
      else
        if i.val < 5 then
          if i.val < 4 then
            (3,18)
          else
            (4,19)
        else
          if i.val < 6 then
            (5,20)
          else
            (6,21)
    else
      if i.val < 11 then
        if i.val < 9 then
          if i.val < 8 then
            (7,22)
          else
            (8,23)
        else
          if i.val < 10 then
            (9,24)
          else
            (10,25)
      else
        if i.val < 13 then
          if i.val < 12 then
            (11,26)
          else
            (12,27)
        else
          if i.val < 14 then
            (13,28)
          else
            (14,29)
  else
    if i.val < 23 then
      if i.val < 19 then
        if i.val < 17 then
          if i.val < 16 then
            (1,15)
          else
            (2,16)
        else
          if i.val < 18 then
            (3,17)
          else
            (4,18)
      else
        if i.val < 21 then
          if i.val < 20 then
            (5,19)
          else
            (5,21)
        else
          if i.val < 22 then
            (6,22)
          else
            (7,23)
    else
      if i.val < 27 then
        if i.val < 25 then
          if i.val < 24 then
            (8,24)
          else
            (9,25)
        else
          if i.val < 26 then
            (11,25)
          else
            (12,26)
      else
        if i.val < 29 then
          if i.val < 28 then
            (13,27)
          else
            (14,28)
        else
          if i.val < 30 then
            (15,29)
          else
            (0,0)

def localRows : Rows 30 := fun i =>
  if i.val < 15 then
    if i.val < 7 then
      if i.val < 3 then
        if i.val < 1 then
          [0]
        else
          if i.val < 2 then
            [1, 15]
          else
            [2, 16]
      else
        if i.val < 5 then
          if i.val < 4 then
            [3, 17]
          else
            [4, 18]
        else
          if i.val < 6 then
            [5, 19, 20]
          else
            [6, 21]
    else
      if i.val < 11 then
        if i.val < 9 then
          if i.val < 8 then
            [7, 22]
          else
            [8, 23]
        else
          if i.val < 10 then
            [9, 24]
          else
            [10]
      else
        if i.val < 13 then
          if i.val < 12 then
            [11, 25]
          else
            [12, 26]
        else
          if i.val < 14 then
            [13, 27]
          else
            [14, 28]
  else
    if i.val < 23 then
      if i.val < 19 then
        if i.val < 17 then
          if i.val < 16 then
            [0, 15, 29]
          else
            [1, 16]
        else
          if i.val < 18 then
            [2, 17]
          else
            [3, 18]
      else
        if i.val < 21 then
          if i.val < 20 then
            [4, 19]
          else
            [5]
        else
          if i.val < 22 then
            [6, 20]
          else
            [7, 21]
    else
      if i.val < 27 then
        if i.val < 25 then
          if i.val < 24 then
            [8, 22]
          else
            [9, 23]
        else
          if i.val < 26 then
            [10, 24, 25]
          else
            [11, 26]
      else
        if i.val < 29 then
          if i.val < 28 then
            [12, 27]
          else
            [13, 28]
        else
          if i.val < 30 then
            [14, 29]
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom30 : Segment sampleCheck 30 40 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order30
