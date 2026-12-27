module

public import Diameter.StationaryChunks
public import Diameter.StationarySparse
public import Diameter.StationaryGrid26

@[expose] public section

namespace Erdos1045.Stationary.Order26

open Grid

def center : Input 26 := fun i =>
  SecantMatrix.signedDigit 170 0x2000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000000000000000000000080586ed7ba5968529ea14d68a840da2f2e756b53cc602403831add914a0d5dd72e1f5ba194d7432b4c7d98096995feff9f48baca5f7b92a5642a8fcc2a42a84e01ac58effb283e0cf4a7e4ac624a4db3ed4569d9cf803d0f730e8e1d7c7971654ab768637e35ca9aa5f3e01c751305fe3ea94c921b888eba62844c2b36af94f807fcc9b48d8f3a031673927911c0aa9cea7870cc7201c751305fe3ea94c921b888eba62844c2b36af94f803d0f730e8e1d7c7971654ab768637e35ca9aa5f3e01ac58effb283e0cf4a7e4ac624a4db3ed4569d9cf8096995feff9f48baca5f7b92a5642a8fcc2a42a84e02403831add914a0d5dd72e1f5ba194d7432b4c7d980586ed7ba5968529ea14d68a840da2f2e756b53cc60f4d512b3d27935fb1fd36d314cedce426cad79e2083b3f64ecda052cd67bf66c636ea1646034b7ac68020f173b42f3be1a00e6398fde665c8778644d0950da83f0c52b87287fb822b15be67a346d2e1a99c3425be0fbc85673edbb15d0105c79cf6ddede145288a583583ce47c0c3c2c62109b3c4859b1fbeba8c9dcd7835e0f391f030f0b188426cf12166c7efaea327735e0d783ef2159cfb6ec57404171e73db77b78514a22960d60fc314ae1ca1fee08ac56f99e8d1b4b86a670d096f83c5ced0bcef8680398e63f7999721de1913425436a0ecfd93b36814b359efd9b18dba859180d2deb1a0083d3544acf49e4d7ec7f4db4c533b73909b2b5e78820fbdce1ccb022ead86af628bd6c78328805c4cdde37ff55a5e7f6553b6697f0fc5ddef49bf78b25bb575a00a737907118a9bac1c9f4d88c3424f10379ac247b7feb23aa8fccae1643fa69072d83213aab52e3ca172009a78d8d8e7f669c8178793d3e3d5d7472a0aef4d7fe1fead3da965197e994b7664f8d4001a67070b5e2008452913173ca3d40cef381974739fa02a348e45d7fda783fea1655182ab89a93a42378662c7488b327e006627e8a726a347c3cdd84983b614e853095858467fd61fabf8a82a41c566164ab852af7b77b4315d9aa003f8d31df9ad9ff8f430187657c30c0b0d4e89fd17fd4359cbebc6f1a8a5a63d3b5202fc00000000027a0015d2ed6cc1255b892a2ab2acbd36dc7002a7e4017fd4d94442fb0f32db4cc5b391fe0ed6edaeff6b871ffeb92d7574addd822e55c8c09d6bea702828bd27b7fd7fdcd881e5185003b2f552819926f7e58276bbbdffc345cd5aee5a02afa4b47d618e3496a41e4371ba7fdd69d5036ebad73d565150a504ee20afd730b4175ff9f5ffe54c0cf4742878fa59acdaa057f052ecea97fe3e2a16f3b7f7d93d280fda135f4ed544c24044d1ff7e40b231f013a678cc994d8eaa199baa3df06c8e7fec2702f17ca3002ee5385c92e6e92285787468e6dff644a53bb470e593b720fa6731d1def6559b308467ff5b872ea07c93d30740495f740492c6bfc34f8addff530a27e59ebcdb219c16e34142511c4873f0fa7d7ffffffffffffffffffffffffffffffffffffffeb85ff4b7d9fb22ac9689791ba56fdf5e7cdc12684d282800a478d15f836c2cf8bfb6a08bfb6d39403cb04de5ff530a27e59ebcdb219c16e34142511c4873f0f8278013d8fd0e835cffd11ac7a36d1916dd7a878b94e3dff644a53bb470e593b720fa6731d1def6559b303c5801c1d5e90c480826c2d7f025eca0b12abb3dbf9dbdff7e40b231f013a678cc994d8eaa199baa3df0662c8022962afc914528c2a9aeaf5afb11df5028cf4a8a1ff9f5ffe54c0cf4742878fa59acdaa057f052ec6d08028023277e1ae7affc4d0aad7e66d9081a7d89367dffc345cd5aee5a02afa4b47d618e3496a41e4368a6802b26bbbd04f0cd24b33a4c6e01f129125100942edffeb92d7574addd822e55c8c09d6bea702828bc8b1802bca63414390e575a59c2c4adfd0400000000027a0015d2ed6cc1255b892a2ab2acbd36dc7002a7da128029e0540757d5be3a99e9b547ad5084884bcea34c6003f8d31df9ad9ff8f430187657c30c0b0d4e89651802587c015e9aae7d547656c5bdc8799d38b774e4b6006627e8a726a347c3cdd84983b614e85309584fc1801e0152c2569ae68166b4899b072bffe598f8f6826008452913173ca3d40cef381974739fa02a348dd8e8014dc55703351e9bc0596f8d27cdec554ad1c3819e009a78d8d8e7f669c8178793d3e3d5d7472a0aea91800aa5a1809aac499680f03a2210b640874da44ce9a00a737907118a9bac1c9f4d88c3424f10379ac2210800000000000000000000000000000000000000134600a9d0b9bc47509444be9bb954f469cdc12684d282 (number i)

def directions : Directions 26 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff5852db9daabbc9228b56d5908be5a87ea3cd0fba00aa1289716753cf0bd3d6940235e14074e338a14b7feba645e75a9d2008c5d71592b5a45cae145921032009b1938ae246af117a2c1fdecbff9e13654ba7cdc7fe2f6234d55b5bb734dfefe1e5b4beb09f047efb7200831c61fe0321b4356bacaba6eb4bdd9baec2b4207fdbf60822c3dbf30325e4a38dd168ac63b053f7f82006380e77bb59c69554ce6de65c00d36bbf20f53067fd70e1afb7f64eb90c860d19857cac6ede73ec19da003e1d0877bb2f44db0b3c299b9d7cbf8f04b56eb27fd48759400dda7bdff3627782e323b498cc79f4ada00151d0d3ac47ba2c40fde345c7f0245ad4fe6f43c7fd48759400dda7bdff3627782e323b498cc79f4ad9ffeae2f2c53b845d3bf021cba380fdba52b0190bc47fd70e1afb7f64eb90c860d19857cac6ede73ec19d9ffc1e2f78844d0bb24f4c3d66462834070fb4a914e7fdbf60822c3dbf30325e4a38dd168ac63b053f7f81ff9c7f18844a6396aab319219a3ff2c9440df0acfa7fe2f6234d55b5bb734dfefe1e5b4beb09f047efb71ff7ce39e01fcde4bca9453545914b42264513d4be07feba645e75a9d2008c5d71592b5a45cae145921031ff64e6c751db950ee85d3e021340061ec9ab4583247ff5852db9daabbc9228b56d5908be5a87ea3cd0fb9ff55ed768e98ac30f42c296bfdca1ebf8b1cc75eb58000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000800a7ad2462554436dd74a92a6f741a57815c32f049ff55ed768e98ac30f42c296bfdca1ebf8b1cc75eb5801459ba18a562dff73a28ea6d4a5ba351eba6defd1ff64e6c751db950ee85d3e021340061ec9ab458324801d09dcb2aa4a448cb20101e1a4b414f60fb810491ff7ce39e01fcde4bca9453545914b42264513d4be0802409f7dd3c240cfcda1b5c722e97539c4fac08081ff9c7f18844a6396aab319219a3ff2c9440df0acfa8028f1e504809b146f379f2e67a835391218c13e629ffc1e2f78844d0bb24f4c3d66462834070fb4a914e802b78a6bff22584200c9d887d1cdc4b6733860b529ffeae2f2c53b845d3bf021cba380fdba52b0190bc4802b78a6bff22584200c9d887d1cdc4b6733860b52a00151d0d3ac47ba2c40fde345c7f0245ad4fe6f43c8028f1e504809b146f379f2e67a835391218c13e62a003e1d0877bb2f44db0b3c299b9d7cbf8f04b56eb2802409f7dd3c240cfcda1b5c722e97539c4fac08082006380e77bb59c69554ce6de65c00d36bbf20f5306801d09dcb2aa4a448cb20101e1a4b414f60fb81049200831c61fe0321b4356bacaba6eb4bdd9baec2b420801459ba18a562dff73a28ea6d4a5ba351eba6defd2009b1938ae246af117a2c1fdecbff9e13654ba7cdc800a7ad2462554436dd74a92a6f741a57815c32f04a00aa1289716753cf0bd3d6940235e14074e338a14b800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 26 := fun i =>
  if i.val < 13 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          (0,13)
        else
          if i.val < 2 then
            (1,14)
          else
            (2,15)
      else
        if i.val < 4 then
          (3,16)
        else
          if i.val < 5 then
            (4,17)
          else
            (5,18)
    else
      if i.val < 9 then
        if i.val < 7 then
          (6,19)
        else
          if i.val < 8 then
            (7,20)
          else
            (8,21)
      else
        if i.val < 11 then
          if i.val < 10 then
            (9,22)
          else
            (10,23)
        else
          if i.val < 12 then
            (11,24)
          else
            (12,25)
  else
    if i.val < 20 then
      if i.val < 16 then
        if i.val < 14 then
          (1,13)
        else
          if i.val < 15 then
            (2,14)
          else
            (3,15)
      else
        if i.val < 18 then
          if i.val < 17 then
            (4,16)
          else
            (4,18)
        else
          if i.val < 19 then
            (5,19)
          else
            (6,20)
    else
      if i.val < 23 then
        if i.val < 21 then
          (7,21)
        else
          if i.val < 22 then
            (8,22)
          else
            (10,22)
      else
        if i.val < 25 then
          if i.val < 24 then
            (11,23)
          else
            (12,24)
        else
          if i.val < 26 then
            (13,25)
          else
            (0,0)

def localRows : Rows 26 := fun i =>
  if i.val < 13 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          [0]
        else
          if i.val < 2 then
            [1, 13]
          else
            [2, 14]
      else
        if i.val < 4 then
          [3, 15]
        else
          if i.val < 5 then
            [4, 16, 17]
          else
            [5, 18]
    else
      if i.val < 9 then
        if i.val < 7 then
          [6, 19]
        else
          if i.val < 8 then
            [7, 20]
          else
            [8, 21]
      else
        if i.val < 11 then
          if i.val < 10 then
            [9]
          else
            [10, 22]
        else
          if i.val < 12 then
            [11, 23]
          else
            [12, 24]
  else
    if i.val < 20 then
      if i.val < 16 then
        if i.val < 14 then
          [0, 13, 25]
        else
          if i.val < 15 then
            [1, 14]
          else
            [2, 15]
      else
        if i.val < 18 then
          if i.val < 17 then
            [3, 16]
          else
            [4]
        else
          if i.val < 19 then
            [5, 17]
          else
            [6, 18]
    else
      if i.val < 23 then
        if i.val < 21 then
          [7, 19]
        else
          if i.val < 22 then
            [8, 20]
          else
            [9, 21, 22]
      else
        if i.val < 25 then
          if i.val < 24 then
            [10, 23]
          else
            [11, 24]
        else
          if i.val < 26 then
            [12, 25]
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

end Erdos1045.Stationary.Order26
