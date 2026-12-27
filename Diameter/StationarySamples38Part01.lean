module

public import Diameter.StationaryFast
public import Diameter.StationaryChunks
public import Diameter.StationaryGrid38
import Diameter.BuildGroup0178

@[expose] public section

namespace Erdos1045.Stationary.Order38

open Grid

def center : Input 38 := fun i =>
  SecantMatrix.signedDigit 170 0x200000000000000000000000000000000000000000080000000000000000000000000000000000000000020000000000000000000000000000000000000000008068132a4c6f02230c19228762e4c2c7ae8a8a5daa602e70baa53515862778e956c8406514a36372c448f80dd7c12e1927d3f293a922954df116c60addeb40a603888399b7609ec1e0bff86171e66aedc381628ba580c75fcf4ef8f5038baa1fde968f9c1810ab1c7eee601f6bc8a1a1927804429840f89d73fc32463833f87804c5073af0e0bbf443bc01f6746c0b778381acbaa6026a0b2a7d65fb1a0ddce79648fe46998092c0be1c80be873532bd7b2f9b20045337595de8c216cd640060325119e28473b9d7c18fd5a1e95f0144760dbe6fd80be873532bd7b2f9b20045337595de8c216cd64006026a0b2a7d65fb1a0ddce79648fe46998092c0be1c804c5073af0e0bbf443bc01f6746c0b778381acbaa601f6bc8a1a1927804429840f89d73fc32463833f8780c75fcf4ef8f5038baa1fde968f9c1810ab1c7eee603888399b7609ec1e0bff86171e66aedc381628ba580dd7c12e1927d3f293a922954df116c60addeb40a602e70baa53515862778e956c8406514a36372c448f8068132a4c6f02230c19228762e4c2c7ae8a8a5daa6170ef2f02a7c6058cbe3011c24ca7b24feafc8c99885890cb01abf95e5ed7e3092a8920a6d6c955573c7615d31a52d65f49f82fb26402ac8f256482f465dc0f857fa3717add777d5ac584fa9956151698c34c13ee216c5d8a952fc26fb2596fbd19d23a0ac34f79375a785edf675fe4ad7af417a2d5618b970b05c259183a761782306e6df1c0c00d9145a9117f3bb72532c4cada85a7d69578f99191ee7e8a7cf568c458280952dbfe6164265c2a9b1b55992915fa5cf387f50b9f358c0f385909970aa6c6d5664a457e973ce1fd42e7cd6303ce169f5a55e3e64647b9fa29f3d5a31160a0254b6ff985e08c1b9b7c70300364516a445fceedc94cb132b6a17b7d9d7f92b5ebd05e8b55862e5c2c17096460e9d85b1762a54bf09bec965bef46748e82b0d3de4dd69e15fe8dc5eb75ddf56b1613ea6558545a630d304fb88574c694b597d27e0bec9900ab23c95920bd197703e162432c06afe5797b5f8c24aa24829b5b25555cf1d85c3bcbc0a9f181632f8c04709329ec93fabf23266217b2436341500ac92f0e46b43bfff58031ee21f1e07ff8be35e37216519b95efd754e5b241f5ee475971200aa22494444035d469fee42071e62216c966487f17ff19ea29cbc5d683bd3579eb91647deac22bb3a45a00a428f4cbf5cc4c05cdc1ee088e4afca3382990d07fead70e08f418a6dc0a148da41377a6832b14e8eb60099933e5eb50c9abf9f55cdb40bd7486165cdba487fe4974850dc3f0d0bf5ed7e960cf92709171a29e46008aac201f159190fa213819b73cac66f199005e5e7fdf0b3863759528adc635790015f40c6a826f965660077dd76c3cb6e9a1a9a5f4732d7a7785c5437a6c57fda5b258fcdfd96c0fdf08af62e7ef20ab17cde5660061b478f5ba216afad8bdaabf30ff21f42e6f46ed7fd72d3d0bc83e08915231b9d97e6b199ab0aa0acc60047b2fc4fdf1aad0df7033fcb7096206597a452b87fd51b3ffc316e7f36b9083d0689e85289e768046c2002be69e7c6d9cd4c6288a1de6f7b93c4005fc4eb27fd4359cbebc6f1a8a5a63d3b5202fc0000000001c6000f2290968663a6bc48016b23ca092043e63b02ab7fd48240e9e2e6f01c34606e68de3481aa6105b7085fff2318dceace6309dba44d0152020d0cce77dea077fd5fe9451d06a838629f5840694a254ecb55bad58dffd5de45438c5d2b9223394b66000a50d9734140f27fd89f8fad5c12738a6674284e588701f0c9564cb2dffbaef3a9855dc4ab114e4dfcd18d7e3bd06e13cca7fdc4f71685f94391b9937a42ddb3b2b80c11ff0bedffa22dd4c0a4fa8d548252c540de37fcba8c3129d37fe07fe7cc644dd907dead67673607eb2cf1b678ce1ff8ab01c13d23e83dc18ed45745ec9eb7339e8d2967fe59a2aa59ed9524c93b7a06616cd8b39338511871ff764239608f0650aef9f18c976d8e60e1496655517feb793ddf27238026f119fb8ad45c58087d00f5ff1ff657a9868a4b889c8ac1fc96163b7616aab3be5397ff1f3f2bffbd5e746d1fdfbeac1cde59d8b30eb251ff58cd90ffaf475ef96ba787a14dae10a2a0e732517ff8dcd2374cbae029451a5ff719fd3f450b990d079ff5092c36ddf6402158aa8c31688b111d5097fd9e07ffffffffffffffffffffffffffffffffffffffeb29ff4d03969acbe073e536a0d5e332e5490e655dcf778007232dc8b3451fd6bae5a008e602c0baf466f06b1ff5092c36ddf6402158aa8c31688b111d5097fd836800e0c0d40042a18b92e0204153e321a6274cf126c1ff58cd90ffaf475ef96ba787a14dae10a2a0e72f0c801486c220d8dc7fd90ee604752ba3a7f782ff07c15ff657a9868a4b889c8ac1fc96163b7616aab3be071801a65d55a6126adb36c485f99e93274c6cc7aec77dff764239608f0650aef9f18c976d8e60e149664f2b801f8018339bb226f821529898c9f814d30e49857d1ff8ab01c13d23e83dc18ed45745ec9eb7339e8cb408023b08e97a06bc6e466c85bd224c4d47f3ee00de3dffa22dd4c0a4fa8d548252c540de37fcba8c3121848027607052a3ed8c75998bd7b1a778fe0f36a9b24c1ffbaef3a9855dc4ab114e4dfcd18d7e3bd06e1339e802a016bae2f957c79d60a7bf96b5dab134aa4520a5ffd5de45438c5d2b9223394b66000a50d973413729802b7dbf161d190fe3cb9f919721cb7e559efa48c45fff2318dceace6309dba44d0152020d0cce77ddfe6802bca63414390e575a59c2c4adfd040000000001c6000f2290968663a6bc48016b23ca092043e63af878802ae4c003ce9180c946f7c2f97617ad761897fc37a002be69e7c6d9cd4c6288a1de6f7b93c4005fc44b48028d2c2f437c1f76eadce46268194e6654f55f63ee0047b2fc4fdf1aad0df7033fcb7096206597a449378025a4da703202693f020f7509d1810df54e83231620061b478f5ba216afad8bdaabf30ff21f42e6f3e298020f4c79c8a6ad75239ca86ffea0bf3957d906b68a0077dd76c3cb6e9a1a9a5f4732d7a7785c54379f18801b68b7af23c0f2f40a128169f306d8f6e8e5d820a008aac201f159190fa213819b73cac66f1990057fb801528f1f70be75923f5eb725bec88597cd4eb195120099933e5eb50c9abf9f55cdb40bd7486165cdb55a800e615d6343a297c42ca86146e9b82153dd44c81e600a428f4cbf5cc4c05cdc1ee088e4afca338298d77800741ca1c8de9ae646a1028ab1a4dbe0a11b8a908e00aa22494444035d469fee42071e62216c9664864180000000000000000000000000000000000000013f600ab56b0a4e8679f926382383a3167490e655dcf77 (number i)

def directions : Directions 38 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff8cad4b117daa85292240fa979fe7f56e8337b38200acc5f8760c8ca838e9fbda756528f66342edf7e37ff1c7fe3925957927eb77c1cd88be0d8be7ec46eca00a5abe97552d337424c55cfdd14e34ede0aa445397feb2871f81f697a0249edc1b6f90fda63d99b89ec6009a0cf789996ab844bdef57ec83e714a3ef22c8a47fe51a6ff644cf5ea35f579be3a1526866d67717d7a008a3a48c7004f2131f0ee24fd86aa111cbf4f0e8f7fdfc83fed063765f60e63a791791bfacf4821b1e6a0076a25b2567be520731bad6e2100af14535d588987fdb570a08d0bcc1986587a84a8598d46a6f2fdb0e6005fce00ef29f6aad131f88da2ef297012c0d5b6a67fd7e5d3716d51c803629c80fcc956f82842c37f68e00465ca55413aa0e438e73ece0b78371f835c521157fd58ca5acd06e57d5abb0a3d2c5888ce009dc1688e002afff3305b6f47dc1e72fe3066a155c92793e16a7fd45be6c4f8921144c321028672ee07238aa8fcf76000e76fc653e4a554470cde31f005a379214b181a47fd45be6c4f8921144c321028672ee07238aa8fcf75fff189039ac1b5aabb8f321ce0ffa5c86deb4e7e5c7fd58ca5acd06e57d5abb0a3d2c5888ce009dc1688dffd5000ccfa490b823e18d01cf995eaa36d86c1e967fd7e5d3716d51c803629c80fcc956f82842c37f68dffb9a35aabec55f1bc718c131f487c8e07ca3adeeb7fdb570a08d0bcc1986587a84a8598d46a6f2fdb0e5ffa031ff10d609552ece07725d10d68fed3f2a495a7fdfc83fed063765f60e63a791791bfacf4821b1e69ff895da4da9841adf8ce45291deff50ebaca2a77687fe51a6ff644cf5ea35f579be3a1526866d67717d79ff75c5b738ffb0dece0f11db027955eee340b0f1717feb2871f81f697a0249edc1b6f90fda63d99b89ec5ff65f30876669547bb4210a8137c18eb5c10dd375c7ff1c7fe3925957927eb77c1cd88be0d8be7ec46ec9ff5a54168aad2cc8bdb3aa3022eb1cb121f55bbac77ff8cad4b117daa85292240fa979fe7f56e8337b381ff533a0789f37357c71604258a9ad7099cbd12081d8000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008007352b4ee82557ad6ddbf056860180a917cc84c81ff533a0789f37357c71604258a9ad7099cbd12081d800e3801c6da6a86d814883e327741f2741813b9139ff5a54168aad2cc8bdb3aa3022eb1cb121f55bbac78014d78e07e09685fdb6123e4906f0259c26647613dff65f30876669547bb4210a8137c18eb5c10dd375c801ae59009bb30a15ca0a8641c5ead97992988e8289ff75c5b738ffb0dece0f11db027955eee340b0f171802037c012f9c89a09f19c586e86e40530b7de4e199ff895da4da9841adf8ce45291deff50ebaca2a77688024a8f5f72f433e679a7857b57a672b9590d024f1dffa031ff10d609552ece07725d10d68fed3f2a495a80281a2c8e92ae37fc9d637f0336a907d7bd3c80975ffb9a35aabec55f1bc718c131f487c8e07ca3adeeb802a735a532f91a82a544f5c2d3a77731ff623e9775ffd5000ccfa490b823e18d01cf995eaa36d86c1e96802ba4193b076deebb3cdefd798d11f8dc75570308dfff189039ac1b5aabb8f321ce0ffa5c86deb4e7e5c802ba4193b076deebb3cdefd798d11f8dc75570308e000e76fc653e4a554470cde31f005a379214b181a4802a735a532f91a82a544f5c2d3a77731ff623e9776002afff3305b6f47dc1e72fe3066a155c92793e16a80281a2c8e92ae37fc9d637f0336a907d7bd3c8097600465ca55413aa0e438e73ece0b78371f835c521158024a8f5f72f433e679a7857b57a672b9590d024f1e005fce00ef29f6aad131f88da2ef297012c0d5b6a6802037c012f9c89a09f19c586e86e40530b7de4e19a0076a25b2567be520731bad6e2100af14535d58898801ae59009bb30a15ca0a8641c5ead97992988e828a008a3a48c7004f2131f0ee24fd86aa111cbf4f0e8f8014d78e07e09685fdb6123e4906f0259c26647613e009a0cf789996ab844bdef57ec83e714a3ef22c8a4800e3801c6da6a86d814883e327741f2741813b913a00a5abe97552d337424c55cfdd14e34ede0aa445398007352b4ee82557ad6ddbf056860180a917cc84c8200acc5f8760c8ca838e9fbda756528f66342edf7e3800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 38 := fun i =>
  if i.val < 19 then
    if i.val < 9 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            (0,19)
          else
            (1,20)
        else
          if i.val < 3 then
            (2,21)
          else
            (3,22)
      else
        if i.val < 6 then
          if i.val < 5 then
            (4,23)
          else
            (5,24)
        else
          if i.val < 7 then
            (6,25)
          else
            if i.val < 8 then
              (7,26)
            else
              (8,27)
    else
      if i.val < 14 then
        if i.val < 11 then
          if i.val < 10 then
            (9,28)
          else
            (10,29)
        else
          if i.val < 12 then
            (11,30)
          else
            if i.val < 13 then
              (12,31)
            else
              (13,32)
      else
        if i.val < 16 then
          if i.val < 15 then
            (14,33)
          else
            (15,34)
        else
          if i.val < 17 then
            (16,35)
          else
            if i.val < 18 then
              (17,36)
            else
              (18,37)
  else
    if i.val < 29 then
      if i.val < 24 then
        if i.val < 21 then
          if i.val < 20 then
            (1,19)
          else
            (2,20)
        else
          if i.val < 22 then
            (3,21)
          else
            if i.val < 23 then
              (4,22)
            else
              (5,23)
      else
        if i.val < 26 then
          if i.val < 25 then
            (6,24)
          else
            (6,26)
        else
          if i.val < 27 then
            (7,27)
          else
            if i.val < 28 then
              (8,28)
            else
              (9,29)
    else
      if i.val < 34 then
        if i.val < 31 then
          if i.val < 30 then
            (10,30)
          else
            (11,31)
        else
          if i.val < 32 then
            (12,32)
          else
            if i.val < 33 then
              (14,32)
            else
              (15,33)
      else
        if i.val < 36 then
          if i.val < 35 then
            (16,34)
          else
            (17,35)
        else
          if i.val < 37 then
            (18,36)
          else
            if i.val < 38 then
              (19,37)
            else
              (0,0)

def localRows : Rows 38 := fun i =>
  if i.val < 19 then
    if i.val < 9 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 19]
        else
          if i.val < 3 then
            [2, 20]
          else
            [3, 21]
      else
        if i.val < 6 then
          if i.val < 5 then
            [4, 22]
          else
            [5, 23]
        else
          if i.val < 7 then
            [6, 24, 25]
          else
            if i.val < 8 then
              [7, 26]
            else
              [8, 27]
    else
      if i.val < 14 then
        if i.val < 11 then
          if i.val < 10 then
            [9, 28]
          else
            [10, 29]
        else
          if i.val < 12 then
            [11, 30]
          else
            if i.val < 13 then
              [12, 31]
            else
              [13]
      else
        if i.val < 16 then
          if i.val < 15 then
            [14, 32]
          else
            [15, 33]
        else
          if i.val < 17 then
            [16, 34]
          else
            if i.val < 18 then
              [17, 35]
            else
              [18, 36]
  else
    if i.val < 29 then
      if i.val < 24 then
        if i.val < 21 then
          if i.val < 20 then
            [0, 19, 37]
          else
            [1, 20]
        else
          if i.val < 22 then
            [2, 21]
          else
            if i.val < 23 then
              [3, 22]
            else
              [4, 23]
      else
        if i.val < 26 then
          if i.val < 25 then
            [5, 24]
          else
            [6]
        else
          if i.val < 27 then
            [7, 25]
          else
            if i.val < 28 then
              [8, 26]
            else
              [9, 27]
    else
      if i.val < 34 then
        if i.val < 31 then
          if i.val < 30 then
            [10, 28]
          else
            [11, 29]
        else
          if i.val < 32 then
            [12, 30]
          else
            if i.val < 33 then
              [13, 31, 32]
            else
              [14, 33]
      else
        if i.val < 36 then
          if i.val < 35 then
            [15, 34]
          else
            [16, 35]
        else
          if i.val < 37 then
            [17, 36]
          else
            if i.val < 38 then
              [18, 37]
            else
              []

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
theorem checkedFrom0 : Segment sampleCheck 0 11 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom11 : Segment sampleCheck 11 22 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom22 : Segment sampleCheck 22 33 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom33 : Segment sampleCheck 33 44 :=
  Segment.checked (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem checkedFrom44 : Segment sampleCheck 44 55 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order38
