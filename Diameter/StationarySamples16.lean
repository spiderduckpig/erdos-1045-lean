module

public import Diameter.StationaryChunks
public import Diameter.StationaryEvaluator
public import Diameter.StationaryGrid16

@[expose] public section

namespace Erdos1045.Stationary.Order16

open Grid

def center : Input 16 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000803d54e06e8c91e443c1f9065a6ea3585879b44190a012bea18c5749b43335e941ca450bdad97e4dd30ac802acf8f9df1a568bf6685f9f163140ef4dcecc963a016332af9d574ca8c3e31db1f3e19cac868d3df67b8058ccabe755d32a30f8c76c7cf8672b21a34f7d9ee00ab3e3e77c695a2fd9a17e7c58c503bd373b3258e804afa86315d26d0ccd7a50729142f6b65f9374c2b200f55381ba3247910f07e41969ba8d6161e6d10642824c875be3f751280f906efe133d7565582a3ed218e095c595591c46cabf0442d1cc59cd03e991f19a7ad82500d4dbce7009b5f57e2f4bebcdde9d3fd367660608e59039401b110e3fd525d931684504f42171ee6782500d4dbce7009b5f57e2f4bebcdde9d3fd3676606095c595591c46cabf0442d1cc59cd03e991f19a7ad824c875be3f751280f906efe133d7565582a3ed218e093934d7ca8fab7af71d67c3883f8815d0cb71d8887fef66abe87b85a30354b224582ada312ab8a17bd7a009d10f46097734c6f4caf5ce4935c8b595dfe75037fe090fd0817c29c95c0fd4d27102a88c71228e4ee6007d8e28fe5944207b4553b06f40ee7bfd927a6e2a7fd5e5f246dc38df237a8a1a145516e3124b6c549b60049c9275f384cb3bf0dbd66087f9f86de4893a3037fd4359cbebc6f1a8a5a63d3b5202fc00000000009600055234af6f407faf51a1b79980ab6e0499a1fea27fd9480fd31444dea89adde910675a54bde2c04a245ffc2d111a5e82f6796b9f8547dee6fd7365554bf507fe17f1db9f27288ffd6c6c5e98f81aa6643906a7f1ff85deaf2e147438c4bf8252de32cf57fe010984737fef21240e29485667e44b7b29d8e4764ca88a67e9dff5954eb39997ba56090980c99ba41e8e8a8ad24e47ffffffffffffffffffffffffffffffffffffffebe5ff45174d7fc35884146e1a6fe8d0a7eba92e462a318010dedbf1d6b7a9981bb484d6271b89b3577595d89ff5954eb39997ba56090980c99ba41e8e8a8ad2143801e80e2460d8d770029393a16707e5599bc6f93dcdff85deaf2e147438c4bf8252de32cf57fe01097de38026b7f02cebbb2157652216ef98a5ab421d3fb5091ffc2d111a5e82f6796b9f8547dee6fd7365554b6fc802bca63414390e575a59c2c4adfd0400000000009600055234af6f407faf51a1b79980ab6e0499a1f537802a1a0db923c720dc8575e5ebaae91cedb493ac62e0049c9275f384cb3bf0dbd66087f9f86de489399f5801f6f02f7e83d636a3f02b2d8efd57738edd71cc22007d8e28fe5944207b4553b06f40ee7bfd927a67678010995417847a5cfcab4ddba7d525ced5475e86452009d10f46097734c6f4caf5ce4935c8b595dfe7171800000000000000000000000000000000000000119600a36a6789dfdfafc19afbd23fcf29eba92e462a31 (number i)

def directions : Directions 16 := fun i b =>
  SecantMatrix.signedDigit 170 0x7fef3df868f03fa72feb6525a2bdc11fc86e6832b2a00a1d430e844b4cbc9df7645045c5e5fdfa113b0c87fe1090f0f4deee11efca592d71eee9a7a6e08249a2007bdbc3c2c8447b840d69b4a38445961647df6d987fd78af3c5eed2cd0d88226ebee8e8680817bb13ce20043081e5c3f016340526b697508fb80de465f35367fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd78af3c5eed2cd0d88226ebee8e8680817bb13ce1ffbcf7e1a3c0fe9cbfad94968af7047f21b9a0caca7fe1090f0f4deee11efca592d71eee9a7a6e08249a1ff84243c3d37bb847bf2964b5c7bba69e9b82092687fef3df868f03fa72feb6525a2bdc11fc86e6832b29ff5e2bcf17bb4b34362089bafba3a1a0205eec4f388000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008010c207970fc058d0149ada5d423ee0379197cd4d9ff5e2bcf17bb4b34362089bafba3a1a0205eec4f38801ef6f0f0b2111ee1035a6d28e111658591f7db661ff84243c3d37bb847bf2964b5c7bba69e9b82092688028750c3a112d32f277dd9141171797f7e844ec321ffbcf7e1a3c0fe9cbfad94968af7047f21b9a0caca802bca63414390e575a59c2c4adfd040000000000020000000000000000000000000000000000000000008028750c3a112d32f277dd9141171797f7e844ec3220043081e5c3f016340526b697508fb80de465f3536801ef6f0f0b2111ee1035a6d28e111658591f7db662007bdbc3c2c8447b840d69b4a38445961647df6d988010c207970fc058d0149ada5d423ee0379197cd4da00a1d430e844b4cbc9df7645045c5e5fdfa113b0c8800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 16 := fun i =>
  if i.val < 8 then
    if i.val < 4 then
      if i.val < 2 then
        if i.val < 1 then
          (0,8)
        else
          (1,9)
      else
        if i.val < 3 then
          (2,10)
        else
          (3,11)
    else
      if i.val < 6 then
        if i.val < 5 then
          (4,12)
        else
          (5,13)
      else
        if i.val < 7 then
          (6,14)
        else
          (7,15)
  else
    if i.val < 12 then
      if i.val < 10 then
        if i.val < 9 then
          (1,8)
        else
          (2,9)
      else
        if i.val < 11 then
          (3,10)
        else
          (3,12)
    else
      if i.val < 14 then
        if i.val < 13 then
          (4,13)
        else
          (6,13)
      else
        if i.val < 15 then
          (7,14)
        else
          if i.val < 16 then
            (8,15)
          else
            (0,0)

def localRows : Rows 16 := fun i =>
  if i.val < 8 then
    if i.val < 4 then
      if i.val < 2 then
        if i.val < 1 then
          [0]
        else
          [1, 8]
      else
        if i.val < 3 then
          [2, 9]
        else
          [3, 10, 11]
    else
      if i.val < 6 then
        if i.val < 5 then
          [4, 12]
        else
          [5]
      else
        if i.val < 7 then
          [6, 13]
        else
          [7, 14]
  else
    if i.val < 12 then
      if i.val < 10 then
        if i.val < 9 then
          [0, 8, 15]
        else
          [1, 9]
      else
        if i.val < 11 then
          [2, 10]
        else
          [3]
    else
      if i.val < 14 then
        if i.val < 13 then
          [4, 11]
        else
          [5, 12, 13]
      else
        if i.val < 15 then
          [6, 14]
        else
          if i.val < 16 then
            [7, 15]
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom40 : Segment sampleCheck 40 50 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom50 : Segment sampleCheck 50 51 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom10 checkedFrom20)) (Grid.Segment.join checkedFrom30 (Grid.Segment.join checkedFrom40 checkedFrom50)))

end Erdos1045.Stationary.Order16
