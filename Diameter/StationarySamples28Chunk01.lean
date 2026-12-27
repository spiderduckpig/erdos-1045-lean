module

public import Diameter.StationaryChunks
public import Diameter.StationarySparse
public import Diameter.StationaryGrid28

@[expose] public section

namespace Erdos1045.Stationary.Order28

open Grid

def center : Input 28 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000805672839b36a8b7f8c5ab140cbb5f259d6671edfda0229de00cc35e5972d26371c627ad303161be51c7e8093e0713cfb5e4e269051c0e4c8e82133b49d6c09e01f9c75a017cb967a5838437f2f0562bd49123e07a804000724651a290fa82eb3bf24bb14866a475806f601ce7b78ac276b5d1b476e36bb13794a9d52d0115380a86a27d6a8472ea95e0b871ea8909e4379706c3c202a1a89f5aa11cbaa5782e1c7aa242790de5c1b0f080739ede2b09dad746d1db8daec4de52a754b40454e010001c919468a43ea0bacefc92ec5219a91d601bd807e71d6805f2e59e960e10dfcbc158af52448f81ea024f81c4f3ed79389a4147039323a084ced275b027808a7780330d7965cb498dc7189eb4c0c586f9471fa0159ca0e6cdaa2dfe316ac5032ed7c967599c7b7f6842d5a5f15b9308a890aa0b9fbf4018d6cc97cccbb2103d80f58e3afe030f734416ab26ecb8e74011f6fc8415aab6f3d9de13342ed63525985845cb1300d8c9a10fe335c0b541d30f35f67e182c8d708576bc78f3684448f14fee4eff5b796800af9d05f7ae39b2fa7fb6104322270642486c5f294d3eb7381a217947bd290583f67e1a051acfa0a5e4e1e7dc2c7394f68cece753a104322270642486c5f294d3eb7381a217947bd290584448f14fee4eff5b796800af9d05f7ae39b2fa7fb610fe335c0b541d30f35f67e182c8d708576bc78f368415aab6f3d9de13342ed63525985845cb1300d8c9a103d80f58e3afe030f734416ab26ecb8e74011f6fc842d5a5f15b9308a890aa0b9fbf4018d6cc97cccbb21114e569422e35f9e27d43e5ef3d1716f06058461f7ff64cdd546d5e9c0e17968b9e01a537496294cda6200a6b639380183a8e127818a337b466ae572804db37fecef0d72e2d8e3d715b5f38819a54ef67fbfa0992009bf388b2b9d27483cf7e7b12eafa72cd84186e6c7fe4651b0508b33903ad0604c9238d4f2a13a69171e0089193edd83ff7e5c1421eaffff22b28396674a547fdd1d249305bf8b61ba565eec1d5c882a46b7fa162006f1617682624c1cbe0702dd8cd54a64b5423fa2c7fd77a381424f8d9cf58ec0a1bd2f86b14d908d814e004f54f12d21c83622a3322950d0649218560ba4da7fd4c2fa51169d11578f2fe11abaf20dde2de19858a0029ae7b7de123c8326c817c076b114048ecf43aa27fd4359cbebc6f1a8a5a63d3b5202fc00000000004a00026761e72a07f78f796caf58240aa75c46ec57417fd5dd17242abd5b0049a19dde0d0ddc56a91abb191ffdb8ab767903a3bb2693310a16991294079408ebf7fd9a3c4cf87b634f80aa72472f76a2bbc4bf35adadffb71fb7c0c83c72f99dbe8c30b23841eee50594187fde670fbcace90d2d9c1e7a9d5a8de985c06f7b42dff94b645b81969c3ee443a49deeb101ef40619e0cd7fe4fed2e53a6748cb079cc05ef58d27c5b9fe0366dff773730bef8b02304c330248b5570689014dff7877fed1418aec2d30ad8d556baa7fe5dceab3c96ffb01ff604bc4899aa7ce5ce29259c4fd44fe70714a6ac77ff63e665b04de08389b8f76a49a9ab0d0178e59bb5ff51240ac3a592405b4ee3e01350a7063f43b321bf7ffffffffffffffffffffffffffffffffffffffeb4dff4a8ad74bb4837260b50a96f04450585d66b26d4c8009c199a4fb21f7c76470895b65654f2fe871a3c61ff51240ac3a592405b4ee3e01350a7063f43b31f858012ebe7513d2cf5272aa9455801a23154c368fe08dff604bc4899aa7ce5ce29259c4fd44fe70714a6675801b012d1ac598b734f8633fa10a72d83a4601faa59ff773730bef8b02304c330248b5570689014dff15d802198f0435316f2d263e18562a572167a3f9083355ff94b645b81969c3ee443a49deeb101ef40619d92280265c3b307849cb07f558db8d0895d443b40ca41b1ffb71fb7c0c83c72f99dbe8c30b23841eee5058b57802a22e8dbd542a4ffb65e6221f2f223a956e54461dffdb8ab767903a3bb2693310a16991294079408521802bca63414390e575a59c2c4adfd0400000000004a00026761e72a07f78f796caf58240aa75c46ec4d42802b3d05aee962eea870d01ee5450df221d21e683fe0029ae7b7de123c8326c817c076b114048ecf430c4802885c7ebdb072630a713f5e42d0794eb26f7290d2004f54f12d21c83622a3322950d0649218560b9b9a8022e2db6cfa40749e45a9a113e2a377d5b948077fe006f1617682624c1cbe0702dd8cd54a64b5423f235801b9ae4faf74cc6fc52f9fb36dc72b0d5ec59708320089193edd83ff7e5c1421eaffff22b28396674407801310f28d1d271c28ea4a0c77e65ab109804061a0a009bf388b2b9d27483cf7e7b12eafa72cd84186a128009b322ab92a163f1e8697461fe5ac8b69d6b34bb200a6b639380183a8e127818a337b466ae572804b7c800000000000000000000000000000000000000134a00a8ddf155d10a9e0de1ebf94742d2585d66b26d4c (number i)

def directions : Directions 28 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff641743cff24fd8cd9a1d3689241031ef56fd3e0e00aac54791125e599334587dee766aa0e8850f7dac7fecfffebc5895e22cae4f0b5fcfd6f063a4ce01e56009dd0d7603711b0fba0f49593096e8267dde82f147fe4b2700593290408c432c4293fcd8284fdf5c81c20088f28943572847feec5f208e510e6f66c206c9b57fddc35daf2a35ee0044e837dc6bbc64264f7e4d92e006d363fe9b35befdcef34ef5b00c9f5ec0828df907fd88bca27f23b93c117c2da9b3da45f660885f43b2004c00050e9da8774d46c3d280c0a43e716cc7f86b7fd54eae1bbb68699b32e9e084626557c5debc209520026fa2f0c036c09cc9978b25db6fbf3842a40b07d7fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd54eae1bbb68699b32e9e084626557c5debc20951ffd905d0f3fc93f63366874da249040c7bd5bf4f837fd88bca27f23b93c117c2da9b3da45f660885f43b1ffb3fffaf1625788b2b93c2d7f3f5bc18e933807957fddc35daf2a35ee0044e837dc6bbc64264f7e4d92dff92c9c0164ca4102310cb10a4ff360a13f7d720707fe4b2700593290408c432c4293fcd8284fdf5c81c1ff770d76bca8d7b80113a0df71aef190993df9364b7fecfffebc5895e22cae4f0b5fcfd6f063a4ce01e55ff622f289fc8ee4f045f0b6a6cf6917d982217d0ec7ff641743cff24fd8cd9a1d3689241031ef56fd3e0dff553ab86eeda1a66ccba7821189955f177af082548000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008009be8bc300db0273265e2c976dbefce10a902c1f5ff553ab86eeda1a66ccba7821189955f177af082548013000143a76a1dd351b0f4a030290f9c5b31fe1adff622f289fc8ee4f045f0b6a6cf6917d982217d0ec801b4d8ffa6cd6fbf73bcd3bd6c0327d7b020a37e41ff770d76bca8d7b80113a0df71aef190993df9364b80223ca250d5ca11ffbb17c82394439bd9b081b26d5ff92c9c0164ca4102310cb10a4ff360a13f7d7207080277435d80dc46c3ee83d2564c25ba099f77a0bc51ffb3fffaf1625788b2b93c2d7f3f5bc18e93380795802ab151e444979664cd161f7b9d9aa83a2143df6b1ffd905d0f3fc93f63366874da249040c7bd5bf4f83802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000802ab151e444979664cd161f7b9d9aa83a2143df6b20026fa2f0c036c09cc9978b25db6fbf3842a40b07d80277435d80dc46c3ee83d2564c25ba099f77a0bc52004c00050e9da8774d46c3d280c0a43e716cc7f86b80223ca250d5ca11ffbb17c82394439bd9b081b26d6006d363fe9b35befdcef34ef5b00c9f5ec0828df90801b4d8ffa6cd6fbf73bcd3bd6c0327d7b020a37e420088f28943572847feec5f208e510e6f66c206c9b58013000143a76a1dd351b0f4a030290f9c5b31fe1ae009dd0d7603711b0fba0f49593096e8267dde82f148009be8bc300db0273265e2c976dbefce10a902c1f600aac54791125e599334587dee766aa0e8850f7dac800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 28 := fun i =>
  if i.val < 14 then
    if i.val < 7 then
      if i.val < 3 then
        if i.val < 1 then
          (0,14)
        else
          if i.val < 2 then
            (1,15)
          else
            (2,16)
      else
        if i.val < 5 then
          if i.val < 4 then
            (3,17)
          else
            (4,18)
        else
          if i.val < 6 then
            (5,19)
          else
            (6,20)
    else
      if i.val < 10 then
        if i.val < 8 then
          (7,21)
        else
          if i.val < 9 then
            (8,22)
          else
            (9,23)
      else
        if i.val < 12 then
          if i.val < 11 then
            (10,24)
          else
            (11,25)
        else
          if i.val < 13 then
            (12,26)
          else
            (13,27)
  else
    if i.val < 21 then
      if i.val < 17 then
        if i.val < 15 then
          (1,14)
        else
          if i.val < 16 then
            (2,15)
          else
            (3,16)
      else
        if i.val < 19 then
          if i.val < 18 then
            (4,17)
          else
            (5,18)
        else
          if i.val < 20 then
            (5,20)
          else
            (6,21)
    else
      if i.val < 25 then
        if i.val < 23 then
          if i.val < 22 then
            (7,22)
          else
            (8,23)
        else
          if i.val < 24 then
            (10,23)
          else
            (11,24)
      else
        if i.val < 27 then
          if i.val < 26 then
            (12,25)
          else
            (13,26)
        else
          if i.val < 28 then
            (14,27)
          else
            (0,0)

def localRows : Rows 28 := fun i =>
  if i.val < 14 then
    if i.val < 7 then
      if i.val < 3 then
        if i.val < 1 then
          [0]
        else
          if i.val < 2 then
            [1, 14]
          else
            [2, 15]
      else
        if i.val < 5 then
          if i.val < 4 then
            [3, 16]
          else
            [4, 17]
        else
          if i.val < 6 then
            [5, 18, 19]
          else
            [6, 20]
    else
      if i.val < 10 then
        if i.val < 8 then
          [7, 21]
        else
          if i.val < 9 then
            [8, 22]
          else
            [9]
      else
        if i.val < 12 then
          if i.val < 11 then
            [10, 23]
          else
            [11, 24]
        else
          if i.val < 13 then
            [12, 25]
          else
            [13, 26]
  else
    if i.val < 21 then
      if i.val < 17 then
        if i.val < 15 then
          [0, 14, 27]
        else
          if i.val < 16 then
            [1, 15]
          else
            [2, 16]
      else
        if i.val < 19 then
          if i.val < 18 then
            [3, 17]
          else
            [4, 18]
        else
          if i.val < 20 then
            [5]
          else
            [6, 19]
    else
      if i.val < 25 then
        if i.val < 23 then
          if i.val < 22 then
            [7, 20]
          else
            [8, 21]
        else
          if i.val < 24 then
            [9, 22, 23]
          else
            [10, 24]
      else
        if i.val < 27 then
          if i.val < 26 then
            [11, 25]
          else
            [12, 26]
        else
          if i.val < 28 then
            [13, 27]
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

end Erdos1045.Stationary.Order28
