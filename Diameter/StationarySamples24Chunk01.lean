module

public import Diameter.StationaryChunks
public import Diameter.StationarySparse
public import Diameter.StationaryGrid24

@[expose] public section

namespace Erdos1045.Stationary.Order24

open Grid

def center : Input 24 := fun i =>
  SecantMatrix.signedDigit 170 0x2000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000000000000000000000080529ae5dc6fdd823df1b3a344b6a16aa6fe78ac7d6020383946e8efc478f9bb1d95afb077cbdc5c850f18080e0e51ba3bf11e3e6ec7656bec1df2f7172143c6014a6b9771bf7608f7c6ce8d12da85aa9bf9e2b1f580529ae5dc6fdd823df1b3a344b6a16aa6fe78ac7d6020383946e8efc478f9bb1d95afb077cbdc5c850f18080e0e51ba3bf11e3e6ec7656bec1df2f7172143c6014a6b9771bf7608f7c6ce8d12da85aa9bf9e2b1f580529ae5dc6fdd823df1b3a344b6a16aa6fe78ac7d6020383946e8efc478f9bb1d95afb077cbdc5c850f18080e0e51ba3bf11e3e6ec7656bec1df2f7172143c6014a6b9771bf7608f7c6ce8d12da85aa9bf9e2b1f58385a80c647eae95f6f0bd67170f9df35977a6107a20dbb1920d9a76973aad914690a8fb48e82f12801188385a80c647eae95f6f0bd67170f9df35977a6107a20e6eb6d212e68714acec7f3d03039d87fdd251754d8385a80c647eae95f6f0bd67170f9df35977a6107a20dbb1920d9a76973aad914690a8fb48e82f12801188385a80c647eae95f6f0bd67170f9df35977a6107a20e6eb6d212e68714acec7f3d03039d87fdd251754d8385a80c647eae95f6f0bd67170f9df35977a6107a20dbb1920d9a76973aad914690a8fb48e82f12801188385a80c647eae95f6f0bd67170f9df35977a6107a20e6eb6d212e68714acec7f3d03039d87fdd251754d7ff496a1c1a783099b11b4f6b5e12bb392f984aaa9600a58bf2b06273e3a03da1675387605a8c51a6ed887fe9b83ffb16be3d640e9327f0cdd9454a0d158c2fe0096ce50fc880dd1283c8e714d21d5b19554f81aa87fe02d964b6e5a38b66306f2f79dec57ac6523e4532007d4c20c450d811b5ebd8ca26c42ad09ef3e872e67fd8a418e153252d2d3cf7133a453ac91ffe61abcea005ae54d016b9e3e40686dca26b89303d995cc19137fd4f61badb756b1f061f4e71de509d9040bfe23e2e002f95f029104b94851f1dd53d8a17e4ba615afc537fd4359cbebc6f1a8a5a63d3b5202fc0000000000360001c7363005e7d869f40dc06c302495a6372733577fd673c9bca905ba144fe1994cab86809d9dbe41901ffd4c1f12c8ea126f30c6a13f1178263aaadc73e357fdb82f1146759f42427be44041dd138abc9587c911ffabbbbffc5d5aa869d1fd18fb395203d995cc18c07fe1dd27fb0182b0793e2ca296ca5acd0aa4399782dff85b21c230eeaf56cb5f484bb611d41c90091dda07fea7d5cc3a5b0dd264bd0abc452567ab5f2ea73cd1ff676a78d3720a566dcf63ce46ae05b8c473e0bbdf7ff4c8856248fc7939feedf426471d8157a6da3ee41ff531def129edc59c4f509609bb1bd4aa6aabc9a797ffffffffffffffffffffffffffffffffffffffeb85ff4a3565fd28c3837f2f246bb28ed9f84cd467d6b8800b377a9db70386c601120bd9b8e27ea85925beac9ff531def129edc59c4f509609bb1bd4aa6aabc97f2801582a33c5a4f22d9b42f543bada9854a0d158a0cdff676a78d3720a566dcf63ce46ae05b8c473e0b707801e22d804fe7d4f86c1d35d6935a532f55bc666c45ff85b21c230eeaf56cb5f484bb611d41c90091d6d680247d0eeb98a60bdbd841bbfbe22ec75436a7823f5ffabbbbffc5d5aa869d1fd18fb395203d995cc108780298c364356fa45ebb01e66b354797f626241bdd41ffd4c1f12c8ea126f30c6a13f1178263aaadc734d8802bca63414390e575a59c2c4adfd040000000000360001c7363005e7d869f40dc06c302495a637272979802b09e45248a94e0f9e0b18e21af626fbf401dcc8e002f95f029104b94851f1dd53d8a17e4ba615af2a080275be71eacdad2d2c308ecc5bac536e0019e55796005ae54d016b9e3e40686dca26b89303d995cc1035801fd269b491a5c7499cf90d086213a8539adc1d70e007d4c20c450d811b5ebd8ca26c42ad09ef3e86bba801647c004e941c29bf16cd80f3226bab5f2ea75f020096ce50fc880dd1283c8e714d21d5b19554f815a3800b695e3e587cf664ee4b094a1ed44c6d067b57abe00a58bf2b06273e3a03da1675387605a8c51a6eaf580000000000000000000000000000000000000012fe00a8888007454aaf2c5c05ce098d5bf84cd467d6b8 (number i)

def directions : Directions 24 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff4aa89c49f7b9e14cbe37f35b8e812be7692b10e200a9319cb04a560330dddbb7cca0a54b1c6d94a9607fea1ace5f5e378d452d31e9da9017e0000000000020097b1ec148b01bd5d3695518339e7fc68708baf597fe1090f0f4deee11efca592d71eee9a7a6e08249a2007bdbc3c2c8447b840d69b4a38445961647df6d987fda1384fadd3f90a8b25aab9f318600e5e3dd1429e005794c6828721caeb4b385895bfa08000000000007fd5b398d3ed6a7f33c889120cd7d6ad38e49ad5a82002d55d8ed821187acd07203291c5fb50625b53bc87fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd5b398d3ed6a7f33c889120cd7d6ad38e49ad5a81ffd2aa27127dee78532f8dfcd6e3a04af9da4ac4387fda1384fadd3f90a8b25aab9f318600e5e3dd1429dffa86b397d78de3514b4c7a76a405f8000000000007fe1090f0f4deee11efca592d71eee9a7a6e08249a1ff84243c3d37bb847bf2964b5c7bba69e9b82092687fea1ace5f5e378d452d31e9da9017e000000000001ff684e13eb74fe42a2c96aae7cc61803978f7450a77ff4aa89c49f7b9e14cbe37f35b8e812be7692b10e1ff56ce634fb5a9fccf222448335f5ab4e3926b56a08000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000800b55763b608461eb341c80ca4717ed41896d4ef21ff56ce634fb5a9fccf222448335f5ab4e3926b56a08015e531a0a1c872bad2ce16256fe82000000000001ff684e13eb74fe42a2c96aae7cc61803978f7450a7801ef6f0f0b2111ee1035a6d28e111658591f7db661ff84243c3d37bb847bf2964b5c7bba69e9b82092688025ec7b0522c06f574da55460ce79ff1a1c22ebd65ffa86b397d78de3514b4c7a76a405f800000000000802a4c672c129580cc3776edf3282952c71b652a581ffd2aa27127dee78532f8dfcd6e3a04af9da4ac438802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000802a4c672c129580cc3776edf3282952c71b652a582002d55d8ed821187acd07203291c5fb50625b53bc88025ec7b0522c06f574da55460ce79ff1a1c22ebd66005794c6828721caeb4b385895bfa0800000000000801ef6f0f0b2111ee1035a6d28e111658591f7db662007bdbc3c2c8447b840d69b4a38445961647df6d988015e531a0a1c872bad2ce16256fe820000000000020097b1ec148b01bd5d3695518339e7fc68708baf59800b55763b608461eb341c80ca4717ed41896d4ef2200a9319cb04a560330dddbb7cca0a54b1c6d94a960800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 24 := fun i =>
  if i.val < 12 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          (0,12)
        else
          if i.val < 2 then
            (1,13)
          else
            (2,14)
      else
        if i.val < 4 then
          (3,15)
        else
          if i.val < 5 then
            (4,16)
          else
            (5,17)
    else
      if i.val < 9 then
        if i.val < 7 then
          (6,18)
        else
          if i.val < 8 then
            (7,19)
          else
            (8,20)
      else
        if i.val < 10 then
          (9,21)
        else
          if i.val < 11 then
            (10,22)
          else
            (11,23)
  else
    if i.val < 18 then
      if i.val < 15 then
        if i.val < 13 then
          (1,12)
        else
          if i.val < 14 then
            (2,13)
          else
            (3,14)
      else
        if i.val < 16 then
          (4,15)
        else
          if i.val < 17 then
            (4,17)
          else
            (5,18)
    else
      if i.val < 21 then
        if i.val < 19 then
          (6,19)
        else
          if i.val < 20 then
            (7,20)
          else
            (9,20)
      else
        if i.val < 23 then
          if i.val < 22 then
            (10,21)
          else
            (11,22)
        else
          if i.val < 24 then
            (12,23)
          else
            (0,0)

def localRows : Rows 24 := fun i =>
  if i.val < 12 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          [0]
        else
          if i.val < 2 then
            [1, 12]
          else
            [2, 13]
      else
        if i.val < 4 then
          [3, 14]
        else
          if i.val < 5 then
            [4, 15, 16]
          else
            [5, 17]
    else
      if i.val < 9 then
        if i.val < 7 then
          [6, 18]
        else
          if i.val < 8 then
            [7, 19]
          else
            [8]
      else
        if i.val < 10 then
          [9, 20]
        else
          if i.val < 11 then
            [10, 21]
          else
            [11, 22]
  else
    if i.val < 18 then
      if i.val < 15 then
        if i.val < 13 then
          [0, 12, 23]
        else
          if i.val < 14 then
            [1, 13]
          else
            [2, 14]
      else
        if i.val < 16 then
          [3, 15]
        else
          if i.val < 17 then
            [4]
          else
            [5, 16]
    else
      if i.val < 21 then
        if i.val < 19 then
          [6, 17]
        else
          if i.val < 20 then
            [7, 18]
          else
            [8, 19, 20]
      else
        if i.val < 23 then
          if i.val < 22 then
            [9, 21]
          else
            [10, 22]
        else
          if i.val < 24 then
            [11, 23]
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

end Erdos1045.Stationary.Order24
