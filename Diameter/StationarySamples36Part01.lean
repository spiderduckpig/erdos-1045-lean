module

public import Diameter.StationaryFast
public import Diameter.StationaryAuto
public import Diameter.StationaryGrid36
import Diameter.BuildGroup0160

@[expose] public section

namespace Erdos1045.Stationary.Order36

open Grid

def center : Input 36 := fun i =>
  SecantMatrix.signedDigit 170 0x200000000000000000000000000000000000000000080000000000000000000000000000000000000000020000000000000000000000000000000000000000008063eeaab48e227423e53f594d42400af397f9871e602b9a624a4ffd39674e6684e0f1ac92463a2d0293c80cc184900e1118996419b84f8d5b6cc0826773b956033061240384462659066e13e356db302099dcee5580ae6989293ff4e59d399a1383c6b24918e8b40a4f2018fbaaad23889d08f94fd653509002bce5fe61c798063eeaab48e227423e53f594d42400af397f9871e602b9a624a4ffd39674e6684e0f1ac92463a2d0293c80cc184900e1118996419b84f8d5b6cc0826773b956033061240384462659066e13e356db302099dcee5580ae6989293ff4e59d399a1383c6b24918e8b40a4f2018fbaaad23889d08f94fd653509002bce5fe61c798063eeaab48e227423e53f594d42400af397f9871e602b9a624a4ffd39674e6684e0f1ac92463a2d0293c80cc184900e1118996419b84f8d5b6cc0826773b956033061240384462659066e13e356db302099dcee5580ae6989293ff4e59d399a1383c6b24918e8b40a4f2018fbaaad23889d08f94fd653509002bce5fe61c7985737800fdbe4a6b47c1004c50bedb5ade0865d83c614fea33df7e0fc6834a1ddcbda2153725fc180b9b08530e27b5973f9d2282e86d8812ceef1e92df9aa51214fea33df7e0fc6834a1ddcbda2153725fc180b9b085737800fdbe4a6b47c1004c50bedb5ade0865d83c616600155ecb5f65c045ef06b2080cb7c0648c2b96785737800fdbe4a6b47c1004c50bedb5ade0865d83c614fea33df7e0fc6834a1ddcbda2153725fc180b9b08530e27b5973f9d2282e86d8812ceef1e92df9aa51214fea33df7e0fc6834a1ddcbda2153725fc180b9b085737800fdbe4a6b47c1004c50bedb5ade0865d83c616600155ecb5f65c045ef06b2080cb7c0648c2b96785737800fdbe4a6b47c1004c50bedb5ade0865d83c614fea33df7e0fc6834a1ddcbda2153725fc180b9b08530e27b5973f9d2282e86d8812ceef1e92df9aa51214fea33df7e0fc6834a1ddcbda2153725fc180b9b085737800fdbe4a6b47c1004c50bedb5ade0865d83c616600155ecb5f65c045ef06b2080cb7c0648c2b9677ff860e083523e04faa04dcad024f641be9ff2c4cf200a96ae0e61383f9805a036c88d499f9192b6b3fd67ff0e9d7bde8282c3326b91f62d4d4442240fd4292e00a2ce1f868b928b94ab4ef99c8a35f3c1d0d76c397fe9d92d62dbc1b06c2b9de29562dfc80ad58482d4200971a5bdd3f00bb7b63cfc29ade6bfa1d399f64a27fe36630ae49a0fbf0bbd7489ab7be0766b4b31c6b20086aad6dd8ee38de4e10a00c863ec7c2c52cf27997fddc3540481f11d68444405eebe014b0d78c56ed6a007200673363ee43ac64c912b8ffcdcf9b990b99287fd91ec5885ec7fab4f6c95b9aed75d5bb9d083206a0059c9ff11340c8a420d766e63fe78c6ea9a05000f7fd6330e335b159e4123eaee63259c07ace4773ef86003d99831f49092ae03c2f1aa29d6326309bfaa9d67fd48b12cb9e4e983bf10e41d9e47fd826af6458a9a001fbe12d9c4cc3645a6ae1cd0f7ea09dad49e9f507fd4359cbebc6f1a8a5a63d3b5202fc00000000002600012f206e980203c3a58b1dd0b6f804966dd89fa97fd53557cfc3601e88f7735dd448ec0a1e2c705cfa9ffe2dbd7f7b9514a30cd62477b3f79fa874e0ac3cc7fd7825e2bf4eb8ce986dd8ed4c0671b5a66b627ba9ffc5b172f60ffb8d680be88a0dc48be4fc72bc2a9a7fdb08446d5bb7269c6debfba375962c102ab1f6555ffaaa0720c25c8f46b7705bd387f37c6ea9a04ffd67fdf217da8a2ad87eee68fc4049b70d99bc6c363c45ff90e3ac23dc8079179a14096966da21ea61d89ef77fe44b8011db37f255d0ba3e717417c5fbeb731ad41ff7a560881bb1c2a3a874ebee8365011b6e11dd9eb7fea5c6f5be0ad6a1e2ec5f11fbd4ff7f52a7b7d2a1ff67b683b428fd40c0f6a51f946a9c014c588805e07ff124e21d54ad9c4b3536f93f2cc1d0bffab13bc89ff59971648ac503bd57847e266a42979f8d892432e7ff86fba2ed92480d8dfa6e874679abc9f6bb1cf3d1ff506615ad530891735f07d2a462cf0a33caf9c6b77ffffffffffffffffffffffffffffffffffffffeb29ff4c6c01dd97e6eb7be5132338030e722acbf608e980079045d126db7f272059178b98654360944e2e36dff506615ad530891735f07d2a462cf0a33caf9c4f5800edb1de2ab5263b4cac906c0d33e2f40054ec1cd5ff59971648ac503bd57847e266a42979f8d8923fbb8015a390a41f5295e1d13a0ee042b0080ad58480a09ff67b683b428fd40c0f6a51f946a9c014c588800da801bb47fee24c80daa2f45c18e8be83a04148ce33b9ff7a560881bb1c2a3a874ebee8365011b6e11dd37c8020de82575d52781119703bfb648f2664393c9a9f1ff90e3ac23dc8079179a14096966da21ea61d897558024f7bb92a448d9639214045c8a69d3efd54e086ddffaaa0720c25c8f46b7705bd387f37c6ea9a04f74180287da1d40b1473167922712b3f98e4a59949d76d1ffc5b172f60ffb8d680be88a0dc48be4fc72bc2133802acaa8303c9fe177088ca22bb713f5e1d38fa2995ffe2dbd7f7b9514a30cd62477b3f79fa874e0ab9dc802bca63414390e575a59c2c4adfd0400000000002600012f206e980203c3a58b1dd0b6f804966dd8957e802b74ed3461b167c40ef1be261b8027d9509ba7cc6001fbe12d9c4cc3645a6ae1cd0f7ea09dad49e95398029ccf1cca4ea61bedc15119cda63f8531b88c1eca003d99831f49092ae03c2f1aa29d6326309bfaa0218026e13a77a138054b0936a465128a2a4462f7cf4720059c9ff11340c8a420d766e63fe78c6ea9a04f70880223cabfb7e0ee297bbbbfa1141feb4f2873a92d12007200673363ee43ac64c912b8ffcdcf9b990b9135801c99cf51b65f040f4428b7654841f8994b4ce58960086aad6dd8ee38de4e10a00c863ec7c2c52cf20f5801626d29d243e4f93d4621d6a9d2037f52a7b7f5da00971a5bdd3f00bb7b63cfc29ade6bfa1d399f5f7d800f16284217d7d3ccd946e09d2b2bbbddbf02bfca200a2ce1f868b928b94ab4ef99c8a35f3c1d0d768b880079f1f7cadc1fb055fb2352fdb09be41600d3da6a00a96ae0e61383f9805a036c88d499f9192b6b3e1180000000000000000000000000000000000000013d600aabf1be7b46e172911f4858f0190722acbf608e9 (number i)

def directions : Directions 36 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff865562b9382997cb891f19146359a4df89037c0200ac804e93c7940e93cae8c7badd1b4d2d4a713a087ff105d25388850270a0d021cb977f991f64af06e9a00a49946421baa0b5be75c6fb5ed5079704a4040787fea1ace5f5e378d452d31e9da9017e0000000000020097b1ec148b01bd5d3695518339e7fc68708baf597fe3da1a078595f9ea6c75ac45b139939548b4aa94a00862e9ef069b4714ec9a435fb0626e2a82c811f787fde745843e592e3ac4d96f2813e764755f4dfb822200709797e1e9a818564e294ee93b19b1aadd2d55ae7fda1384fadd3f90a8b25aab9f318600e5e3dd1429e005794c6828721caeb4b385895bfa08000000000007fd6d9ae6f79157d290628e41284abe1a3ed6fefe22003be8b6b1ddebf63d7cbf78d1a2019b826d43e45a7fd4dfec5b0e1afc5b0d45ce1148b92cb4ad63b17e2001e6aa751b1f59a0d1db839bae72996c81dbf21007fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd4dfec5b0e1afc5b0d45ce1148b92cb4ad63b17e1ffe19558ae4e0a65f2e247c64518d66937e240df007fd6d9ae6f79157d290628e41284abe1a3ed6fefe21ffc417494e221409c28340872e5dfe647d92bc1ba67fda1384fadd3f90a8b25aab9f318600e5e3dd1429dffa86b397d78de3514b4c7a76a405f8000000000007fde745843e592e3ac4d96f2813e764755f4dfb8221ff8f68681e1657e7a9b1d6b116c4e64e5522d2aa527fe3da1a078595f9ea6c75ac45b139939548b4aa949ff79d1610f964b8eb1365bca04f9d91d57d37ee0887fea1ace5f5e378d452d31e9da9017e000000000001ff684e13eb74fe42a2c96aae7cc61803978f7450a77ff105d25388850270a0d021cb977f991f64af06e99ff5b66b9bde455f4a418a3904a12af868fb5bfbf887ff865562b9382997cb891f19146359a4df89037c01ff537fb16c386bf16c3517384522e4b2d2b58ec5f88000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf00000000000080079aa9d46c7d6683476e0e6eb9ca65b2076fc8401ff537fb16c386bf16c3517384522e4b2d2b58ec5f8800efa2dac777afd8f5f2fde34688066e09b50f9169ff5b66b9bde455f4a418a3904a12af868fb5bfbf888015e531a0a1c872bad2ce16256fe82000000000001ff684e13eb74fe42a2c96aae7cc61803978f7450a7801c25e5f87a6a0615938a53ba4ec66c6ab74b556b9ff79d1610f964b8eb1365bca04f9d91d57d37ee08880218ba7bc1a6d1c53b2690d7ec189b8aa0b2047de1ff8f68681e1657e7a9b1d6b116c4e64e5522d2aa528025ec7b0522c06f574da55460ce79ff1a1c22ebd65ffa86b397d78de3514b4c7a76a405f800000000000802926519086ea82d6f9d71bed7b541e5c1290101e1ffc417494e221409c28340872e5dfe647d92bc1ba6802b2013a4f1e503a4f2ba31eeb746d34b529c4e821ffe19558ae4e0a65f2e247c64518d66937e240df00802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000802b2013a4f1e503a4f2ba31eeb746d34b529c4e822001e6aa751b1f59a0d1db839bae72996c81dbf2100802926519086ea82d6f9d71bed7b541e5c1290101e2003be8b6b1ddebf63d7cbf78d1a2019b826d43e45a8025ec7b0522c06f574da55460ce79ff1a1c22ebd66005794c6828721caeb4b385895bfa080000000000080218ba7bc1a6d1c53b2690d7ec189b8aa0b2047de200709797e1e9a818564e294ee93b19b1aadd2d55ae801c25e5f87a6a0615938a53ba4ec66c6ab74b556ba00862e9ef069b4714ec9a435fb0626e2a82c811f788015e531a0a1c872bad2ce16256fe820000000000020097b1ec148b01bd5d3695518339e7fc68708baf59800efa2dac777afd8f5f2fde34688066e09b50f916a00a49946421baa0b5be75c6fb5ed5079704a40407880079aa9d46c7d6683476e0e6eb9ca65b2076fc840200ac804e93c7940e93cae8c7badd1b4d2d4a713a08800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 36 := fun i =>
  if i.val < 18 then
    if i.val < 9 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            (0,18)
          else
            (1,19)
        else
          if i.val < 3 then
            (2,20)
          else
            (3,21)
      else
        if i.val < 6 then
          if i.val < 5 then
            (4,22)
          else
            (5,23)
        else
          if i.val < 7 then
            (6,24)
          else
            if i.val < 8 then
              (7,25)
            else
              (8,26)
    else
      if i.val < 13 then
        if i.val < 11 then
          if i.val < 10 then
            (9,27)
          else
            (10,28)
        else
          if i.val < 12 then
            (11,29)
          else
            (12,30)
      else
        if i.val < 15 then
          if i.val < 14 then
            (13,31)
          else
            (14,32)
        else
          if i.val < 16 then
            (15,33)
          else
            if i.val < 17 then
              (16,34)
            else
              (17,35)
  else
    if i.val < 27 then
      if i.val < 22 then
        if i.val < 20 then
          if i.val < 19 then
            (1,18)
          else
            (2,19)
        else
          if i.val < 21 then
            (3,20)
          else
            (4,21)
      else
        if i.val < 24 then
          if i.val < 23 then
            (5,22)
          else
            (6,23)
        else
          if i.val < 25 then
            (6,25)
          else
            if i.val < 26 then
              (7,26)
            else
              (8,27)
    else
      if i.val < 32 then
        if i.val < 29 then
          if i.val < 28 then
            (9,28)
          else
            (10,29)
        else
          if i.val < 30 then
            (11,30)
          else
            if i.val < 31 then
              (13,30)
            else
              (14,31)
      else
        if i.val < 34 then
          if i.val < 33 then
            (15,32)
          else
            (16,33)
        else
          if i.val < 35 then
            (17,34)
          else
            if i.val < 36 then
              (18,35)
            else
              (0,0)

def localRows : Rows 36 := fun i =>
  if i.val < 18 then
    if i.val < 9 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 18]
        else
          if i.val < 3 then
            [2, 19]
          else
            [3, 20]
      else
        if i.val < 6 then
          if i.val < 5 then
            [4, 21]
          else
            [5, 22]
        else
          if i.val < 7 then
            [6, 23, 24]
          else
            if i.val < 8 then
              [7, 25]
            else
              [8, 26]
    else
      if i.val < 13 then
        if i.val < 11 then
          if i.val < 10 then
            [9, 27]
          else
            [10, 28]
        else
          if i.val < 12 then
            [11, 29]
          else
            [12]
      else
        if i.val < 15 then
          if i.val < 14 then
            [13, 30]
          else
            [14, 31]
        else
          if i.val < 16 then
            [15, 32]
          else
            if i.val < 17 then
              [16, 33]
            else
              [17, 34]
  else
    if i.val < 27 then
      if i.val < 22 then
        if i.val < 20 then
          if i.val < 19 then
            [0, 18, 35]
          else
            [1, 19]
        else
          if i.val < 21 then
            [2, 20]
          else
            [3, 21]
      else
        if i.val < 24 then
          if i.val < 23 then
            [4, 22]
          else
            [5, 23]
        else
          if i.val < 25 then
            [6]
          else
            if i.val < 26 then
              [7, 24]
            else
              [8, 25]
    else
      if i.val < 32 then
        if i.val < 29 then
          if i.val < 28 then
            [9, 26]
          else
            [10, 27]
        else
          if i.val < 30 then
            [11, 28]
          else
            if i.val < 31 then
              [12, 29, 30]
            else
              [13, 31]
      else
        if i.val < 34 then
          if i.val < 33 then
            [14, 32]
          else
            [15, 33]
        else
          if i.val < 35 then
            [16, 34]
          else
            if i.val < 36 then
              [17, 35]
            else
              []

set_option maxHeartbeats 3000000 in
theorem rows_checked : checkRows edges localRows = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sharp_checked : checkSharp (Grid.eval edges directions) center = true := by decide +kernel

theorem center_checked : checkCenter (Grid.eval edges directions) center = true :=
  center_of_sharp sharp_checked

def jgrid : Grid.Table := generated edges localRows directions center

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  generated_samples directions center rows_checked

set_option maxHeartbeats 3000000 in
theorem size_checked : checkSize center = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem separation_checked : checkSeparation center = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
theorem nearby : Nearby directions (regular 36) :=
  nearby_of_check (terms := 70) (by decide +kernel)

theorem jgrid_bound (i j : ℕ) : |jgrid i j| ≤ (2:ℤ)^90 :=
  generated_bound (by decide : 36 ≤ 126) size_checked separation_checked nearby rows_checked i j

end Erdos1045.Stationary.Order36
