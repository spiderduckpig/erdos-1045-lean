module

public import Diameter.StationaryChunks
public import Diameter.StationaryEvaluator
public import Diameter.StationaryGrid18
import Diameter.BuildGroup0202

@[expose] public section

namespace Erdos1045.Stationary.Order18

open Grid

def center : Input 18 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000804687193535f2351ac5086a2c13ef8454158fba75a0186590d05aa1f3597e065676c48f4bd008b15a508804687193535f2351ac5086a2c13ef8454158fba75a011a1c64d4d7c8d46b1421a8b04fbe1150563ee9d680619643416a87cd65f81959db123d2f4022c569422011a1c64d4d7c8d46b1421a8b04fbe1150563ee9d6804687193535f2351ac5086a2c13ef8454158fba75a0186590d05aa1f3597e065676c48f4bd008b15a508804687193535f2351ac5086a2c13ef8454158fba75a0a537bed41eb758f8d81faba801cfbe82b3d864a8c8294defb507add63e3607eaea0073efa0acf6192a320a83bd66cea6dadc36ebd51ddd378a50084d5ff2358294defb507add63e3607eaea0073efa0acf6192a320a537bed41eb758f8d81faba801cfbe82b3d864a8c82a0ef59b3a9b6b70dbaf547774de294021357fc8d60a537bed41eb758f8d81faba801cfbe82b3d864a8c8294defb507add63e3607eaea0073efa0acf6192a320a83bd66cea6dadc36ebd51ddd378a50084d5ff2357ff0d0bdb4f1e6904231615583120bde242a701125200a1023186ea35ef344258bd7f74f8bf7a7ea26c7d7fe2ef2b8a7940d50f6a95818768863a2bd624637ce008722b3c97317b0e8fbb53fbbf68286931ab1bed47fd82919dafc7288ffd05326e2cf8f3e4390bcf801e005c01592ca7b46655b34f15bad5ed97e29ac5313a7fd4359cbebc6f1a8a5a63d3b5202fc0000000003a200211e70962fd418e875c0238e86caebaaabb3ec2d7fd58c5eaf3d7695756f6f9b7578c2eafd3c7dfc145ffe418c367bb1019889eb18ed1b56887933488499a7fdbfdf01abe0c98519462305b937cc38836fd30611ffacd7cc279970d07f1cde648f56ac97e29ac530cf7fe4bba0fa4b9005333e0e45f266b70cd9120deb50dff7ae50b115ab9f7431ef5b3aed59eb8f24cd553307ff1467134432e457aefce522db7a985d429db9c499ff57bedba05d14362e8e8a9cb582b28dc2399a5e917ffffffffffffffffffffffffffffffffffffffebe5ff47fd4da6b09733549961d48a5424d03aca75a641800eb98ecbbcd1ba851031add248567a2bd624616a5ff57bedba05d14362e8e8a9cb582b28dc2399a5b59801b445f05b46ffaccc1f1ba0d9948f326edf212dddff7ae50b115ab9f7431ef5b3aed59eb8f24cd54d3a8024020fe541f367ae6b9dcfa46c833c77c902ce7c5ffacd7cc279970d07f1cde648f56ac97e29ac528f1802a73a150c2896a8a9090648a873d1502c382038a5ffe418c367bb1019889eb18ed1b568879334884054802bca63414390e575a59c2c4adfd040000000003a200211e70962fd418e875c0238e86caebaaabb3e29b8027d6e625038d77002facd91d3070c1bc6f43093fe005c01592ca7b46655b34f15bad5ed97e29ac52885801d10d47586bf2af0956a7e789779c5d429db9e5be008722b3c97317b0e8fbb53fbbf68286931ab1b87a800f2f424b0e196fbdce9eaa7cedf421dbd58ff10e200a1023186ea35ef344258bd7f74f8bf7a7ea2692b800000000000000000000000000000000000000122e00a65067b0cd1e5f01c64336e152a6d03aca75a641 (number i)

def directions : Directions 18 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff105d25388850270a0d021cb977f991f64af06e9a00a49946421baa0b5be75c6fb5ed5079704a4040787fe3da1a078595f9ea6c75ac45b139939548b4aa94a00862e9ef069b4714ec9a435fb0626e2a82c811f787fda1384fadd3f90a8b25aab9f318600e5e3dd1429e005794c6828721caeb4b385895bfa08000000000007fd4dfec5b0e1afc5b0d45ce1148b92cb4ad63b17e2001e6aa751b1f59a0d1db839bae72996c81dbf21007fd4dfec5b0e1afc5b0d45ce1148b92cb4ad63b17e1ffe19558ae4e0a65f2e247c64518d66937e240df007fda1384fadd3f90a8b25aab9f318600e5e3dd1429dffa86b397d78de3514b4c7a76a405f8000000000007fe3da1a078595f9ea6c75ac45b139939548b4aa949ff79d1610f964b8eb1365bca04f9d91d57d37ee0887ff105d25388850270a0d021cb977f991f64af06e99ff5b66b9bde455f4a418a3904a12af868fb5bfbf888000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000800efa2dac777afd8f5f2fde34688066e09b50f9169ff5b66b9bde455f4a418a3904a12af868fb5bfbf88801c25e5f87a6a0615938a53ba4ec66c6ab74b556b9ff79d1610f964b8eb1365bca04f9d91d57d37ee0888025ec7b0522c06f574da55460ce79ff1a1c22ebd65ffa86b397d78de3514b4c7a76a405f800000000000802b2013a4f1e503a4f2ba31eeb746d34b529c4e821ffe19558ae4e0a65f2e247c64518d66937e240df00802b2013a4f1e503a4f2ba31eeb746d34b529c4e822001e6aa751b1f59a0d1db839bae72996c81dbf21008025ec7b0522c06f574da55460ce79ff1a1c22ebd66005794c6828721caeb4b385895bfa0800000000000801c25e5f87a6a0615938a53ba4ec66c6ab74b556ba00862e9ef069b4714ec9a435fb0626e2a82c811f78800efa2dac777afd8f5f2fde34688066e09b50f916a00a49946421baa0b5be75c6fb5ed5079704a404078800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 18 := fun i =>
  if i.val < 9 then
    if i.val < 4 then
      if i.val < 2 then
        if i.val < 1 then
          (0,9)
        else
          (1,10)
      else
        if i.val < 3 then
          (2,11)
        else
          (3,12)
    else
      if i.val < 6 then
        if i.val < 5 then
          (4,13)
        else
          (5,14)
      else
        if i.val < 7 then
          (6,15)
        else
          if i.val < 8 then
            (7,16)
          else
            (8,17)
  else
    if i.val < 14 then
      if i.val < 11 then
        if i.val < 10 then
          (1,9)
        else
          (2,10)
      else
        if i.val < 12 then
          (3,11)
        else
          if i.val < 13 then
            (3,13)
          else
            (4,14)
    else
      if i.val < 16 then
        if i.val < 15 then
          (5,15)
        else
          (7,15)
      else
        if i.val < 17 then
          (8,16)
        else
          if i.val < 18 then
            (9,17)
          else
            (0,0)

def localRows : Rows 18 := fun i =>
  if i.val < 9 then
    if i.val < 4 then
      if i.val < 2 then
        if i.val < 1 then
          [0]
        else
          [1, 9]
      else
        if i.val < 3 then
          [2, 10]
        else
          [3, 11, 12]
    else
      if i.val < 6 then
        if i.val < 5 then
          [4, 13]
        else
          [5, 14]
      else
        if i.val < 7 then
          [6]
        else
          if i.val < 8 then
            [7, 15]
          else
            [8, 16]
  else
    if i.val < 14 then
      if i.val < 11 then
        if i.val < 10 then
          [0, 9, 17]
        else
          [1, 10]
      else
        if i.val < 12 then
          [2, 11]
        else
          if i.val < 13 then
            [3]
          else
            [4, 12]
    else
      if i.val < 16 then
        if i.val < 15 then
          [5, 13]
        else
          [6, 14, 15]
      else
        if i.val < 17 then
          [7, 16]
        else
          if i.val < 18 then
            [8, 17]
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
theorem checkedFrom50 : Segment sampleCheck 50 57 :=
  Segment.checked (by decide +kernel)

theorem samples_checked : checkSamples (Grid.eval edges directions) center jgrid = true :=
  checkSamples_of_segments rows_checked
    (Grid.Segment.join (Grid.Segment.join checkedFrom0 (Grid.Segment.join checkedFrom10 checkedFrom20)) (Grid.Segment.join checkedFrom30 (Grid.Segment.join checkedFrom40 checkedFrom50)))

end Erdos1045.Stationary.Order18
