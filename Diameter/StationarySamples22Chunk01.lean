module

public import Diameter.StationaryChunks
public import Diameter.StationaryEvaluator
public import Diameter.StationaryGrid22

@[expose] public section

namespace Erdos1045.Stationary.Order22

open Grid

def center : Input 22 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000804b949b4c602ef5b814d77d1d52fea958c39de0ac601ba24eceafbaf111b11085ab916e93fda0eb9fc9480670124f045dce249fba32de626e2e09f86075fc7a00da653cddf670d5528a055af2d2795b60f2a4aea980685fde2913cf19b2ab357f5ea5c01d23aec4c30ca0223097cb40d2256a1757612d29389ee64a4882dde80685fde2913cf19b2ab357f5ea5c01d23aec4c30ca00da653cddf670d5528a055af2d2795b60f2a4aea980670124f045dce249fba32de626e2e09f86075fc7a01ba24eceafbaf111b11085ab916e93fda0eb9fc94804b949b4c602ef5b814d77d1d52fea958c39de0ac60ce8441240d6b566046b159a20a944d2db24a53e84832d5353c99582506a831766a17de4bb19c7c857db20d260149769c17ff1f745f78d0796b9308dc37ce7683486f2e0ad610d2520c87c6c29413656276f989d020c7f295d2921e57a5c2da4c1a7b6a4579682d77113831fca574a48795e970b693069eda915e5a0b5dc44e0d21bcb82b58434948321f1b0a504d9589dbe62740834980525da705ffc7dd17de341e5ae4c2370df39da0cb54d4f26560941aa0c5d9a85f792ec671f215f6c833a11049035ad59811ac566882a5134b6c9294fa120d21c1fbb798c3ae9a9f6ff8b22de0236e97f256327ff3bd861dee2239f0ec1cb1481a3643f4da641fee600a38040528678ac7e69bae362502c737b44f991ca7fe82b4af8161534b8c90a0ef9f0f46670ea0bd014a00924f5ce4920818f9d14a111236ea8ece69a1d5bc7fde437cc637c8240db54f50847aec0864bdb6046160074b3456b6272de3b3f3e1bb18e4c3ba477abdeac7fd6ddb7d64332d367468b784645ec77de64822ea9a004d3be7cecef5374c756f1c174b1f3e6115fc64507fd4359cbebc6f1a8a5a63d3b5202fc000000000332001c7f4b18acb3e1204e60bb88caa0477920cbfcc37fd51bd4f7b5fcc4b2c0e81cbf7e707ba6b543f9e4dffea6c4e1c3fa3c6d4c0040fde32dd4e1c0904f57e7fd98333600984d5cd15d139e7cd2685e1543146539ffbb4efec7bbaf7fef78896aead56fd502ff1389907fdf8933eefddbe2bdab50e6fc0fd7be1fdb846ef71ff8f5657736f895756d0fc6581c979e0c49b8c5b867fe87c9dc2ef4610c42408e0be0980bff3e503603adff6b954af195a2b3f57296f98082f3bef5c152d40d7ff3a09b1ad76a338c0c7d84d5dfe7a2fbbd3cb7795ff53514817ca03a0273f4deba41acab34d1425eac47ffffffffffffffffffffffffffffffffffffffeb85ff48a02610309cbbd1700da19ee616c61129d2e15e800c5f64e52895cc73f3827b2a20185d0442c3461d5ff53514817ca03a0273f4deba41acab34d1425e800801783623d10b9ef3bdbf71f41f67f400c1afc9db29ff6b954af195a2b3f57296f98082f3bef5c152cecc802076cc1102241d4254af1903f02841e0247b8f761ff8f5657736f895756d0fc6581c979e0c49b8c544480267ccc9ff67b2a32ea2ec61832d97a1eabceb8b6dffbb4efec7bbaf7fef78896aead56fd502ff1380f6802ae42b084a033b4d3f17e340818f84594abc05ce5ffea6c4e1c3fa3c6d4c0040fde32dd4e1c0904ebe8802bca63414390e575a59c2c4adfd04000000000332001c7f4b18acb3e1204e60bb88caa0477920cbf2f98029224829bccd2c98b97487b9ba1388219b7dd26ae004d3be7cecef5374c756f1c174b1f3e6115fc5b1f8021bc8339c837dbf24ab0af7b8513f79b4249fd4020074b3456b6272de3b3f3e1bb18e4c3ba477abd7228017d4b507e9eacb4736f5f1060f0b998f15f431f6a00924f5ce4920818f9d14a111236ea8ece69a1d068800c4279e211ddc60f13e34eb7e5c9bc0b259be25a600a38040528678ac7e69bae362502c737b44f98f0c80000000000000000000000000000000000000012aa00a6f3401a4d23e77e9cef03f5e498c61129d2e15e (number i)

def directions : Directions 22 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff3a9ab36de6dc9d88e095e96fb80420de8895988e00a811272958034067cca4a4cc9e9785829c418ba67fe85334f2491ec7cbaba5a6b36f50ed1bc1c55bb9a00935b1cf2a1803e72ff2f19b4b7452d4c0d7945f57fdee7c116f1a2a7872a12c68881ec464b40b9ca73e0072b4f88d51eebb537a93a98485ea3af1889734697fd82aac33155e8d208ab428d17c03015c4fb3f07160048c3da7a93829925e71aace35e57056ee8a995817fd4a7b7c637640a5a5a72a35489f3e57c9251c8d4e0018ed9e391232a6c8ea49d0dcb0baf246d14a1b667fd4a7b7c637640a5a5a72a35489f3e57c9251c8d4dffe71261c6edcd593715b62f234f450db92eb5e49a7fd82aac33155e8d208ab428d17c03015c4fb3f0715ffb73c25856c7d66da18e5531ca1a8fa9117566a7f7fdee7c116f1a2a7872a12c68881ec464b40b9ca73dff8d4b0772ae1144ac856c567b7a15c50e7768cb977fe85334f2491ec7cbaba5a6b36f50ed1bc1c55bb99ff6ca4e30d5e7fc18d00d0e64b48bad2b3f286ba0b7ff3a9ab36de6dc9d88e095e96fb80420de8895988dff57eed8d6a7fcbf98335b5b3361687a7d63be745a8000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000800c5654c92192362771f6a169047fbdf21776a6775ff57eed8d6a7fcbf98335b5b3361687a7d63be745a8017accb0db6e13834545a594c90af12e43e3aa4469ff6ca4e30d5e7fc18d00d0e64b48bad2b3f286ba0b8021183ee90e5d5878d5ed39777e13b9b4bf46358c5ff8d4b0772ae1144ac856c567b7a15c50e7768cb978027d553cceaa172df754bd72e83fcfea3b04c0f8edffb73c25856c7d66da18e5531ca1a8fa9117566a7f802b584839c89bf5a5a58d5cab760c1a836dae372b5ffe71261c6edcd593715b62f234f450db92eb5e49a802b584839c89bf5a5a58d5cab760c1a836dae372b60018ed9e391232a6c8ea49d0dcb0baf246d14a1b668027d553cceaa172df754bd72e83fcfea3b04c0f8ee0048c3da7a93829925e71aace35e57056ee8a995818021183ee90e5d5878d5ed39777e13b9b4bf46358c60072b4f88d51eebb537a93a98485ea3af1889734698017accb0db6e13834545a594c90af12e43e3aa446a00935b1cf2a1803e72ff2f19b4b7452d4c0d7945f5800c5654c92192362771f6a169047fbdf21776a677600a811272958034067cca4a4cc9e9785829c418ba6800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 22 := fun i =>
  if i.val < 11 then
    if i.val < 5 then
      if i.val < 2 then
        if i.val < 1 then
          (0,11)
        else
          (1,12)
      else
        if i.val < 3 then
          (2,13)
        else
          if i.val < 4 then
            (3,14)
          else
            (4,15)
    else
      if i.val < 8 then
        if i.val < 6 then
          (5,16)
        else
          if i.val < 7 then
            (6,17)
          else
            (7,18)
      else
        if i.val < 9 then
          (8,19)
        else
          if i.val < 10 then
            (9,20)
          else
            (10,21)
  else
    if i.val < 17 then
      if i.val < 14 then
        if i.val < 12 then
          (1,11)
        else
          if i.val < 13 then
            (2,12)
          else
            (3,13)
      else
        if i.val < 15 then
          (4,14)
        else
          if i.val < 16 then
            (4,16)
          else
            (5,17)
    else
      if i.val < 20 then
        if i.val < 18 then
          (6,18)
        else
          if i.val < 19 then
            (8,18)
          else
            (9,19)
      else
        if i.val < 21 then
          (10,20)
        else
          if i.val < 22 then
            (11,21)
          else
            (0,0)

def localRows : Rows 22 := fun i =>
  if i.val < 11 then
    if i.val < 5 then
      if i.val < 2 then
        if i.val < 1 then
          [0]
        else
          [1, 11]
      else
        if i.val < 3 then
          [2, 12]
        else
          if i.val < 4 then
            [3, 13]
          else
            [4, 14, 15]
    else
      if i.val < 8 then
        if i.val < 6 then
          [5, 16]
        else
          if i.val < 7 then
            [6, 17]
          else
            [7]
      else
        if i.val < 9 then
          [8, 18]
        else
          if i.val < 10 then
            [9, 19]
          else
            [10, 20]
  else
    if i.val < 17 then
      if i.val < 14 then
        if i.val < 12 then
          [0, 11, 21]
        else
          if i.val < 13 then
            [1, 12]
          else
            [2, 13]
      else
        if i.val < 15 then
          [3, 14]
        else
          if i.val < 16 then
            [4]
          else
            [5, 15]
    else
      if i.val < 20 then
        if i.val < 18 then
          [6, 16]
        else
          if i.val < 19 then
            [7, 17, 18]
          else
            [8, 19]
      else
        if i.val < 21 then
          [9, 20]
        else
          if i.val < 22 then
            [10, 21]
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

end Erdos1045.Stationary.Order22
