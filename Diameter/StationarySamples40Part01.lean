module

public import Diameter.StationaryFast
public import Diameter.StationaryChunks
public import Diameter.StationaryGrid40
import Diameter.BuildGroup0138

@[expose] public section

namespace Erdos1045.Stationary.Order40

open Grid

def center : Input 40 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000806684fe13d5da8cd7f465159be0d324d5045397a0202d3a2d38c175254bc64bf88fb1dac4b43628ecfab80d6fdf7e522bc08739390fcfd76097045aad3409be03783bcb91ebeb7a62ff3e014021c07d45e5d2929b80ce368d4ddc57b926f7716d84af89a2995a077f6ba028f9d32fc9fd448ea0e6b8de7f8f0c83a946186c4804e6b720eeda9e542e6ba45e1cf92ca37062ee8622020f1f3d7ec7329b410786bff140f59ffbcd822acf80d4a232114b214b61d4b6d42a5a180c9e4765aec2603d5a10d67a70543fda0fa1eed50531e4e7be3f8a980f5684359e9c150ff683e87bb5414c7939ef8fe2a6035288c8452c852d8752db50a9686032791d96bb098083c7cf5fb1cca6d041e1affc503d67fef3608ab3e0139adc83bb6a7950b9ae917873e4b28dc18bba18880a3e74cbf27f5123a839ae379fe3c320ea51861b120338da3537715ee49bddc5b612be268a65681dfdae80de0ef2e47afade98bfcf805008701f517974a4a6e035bf7df948af021ce4e43f3f5d825c116ab4d026f80b4e8b4e305d4952f192fe23ec76b12d0d8a3b3eae019a13f84f576a335fd194566f834c9354114e5e80861d9ca3690d66d0ed4273d871a7133ceb243c45bf617976e78195a7d931f646665c3fb15e39264b6b54c85d1822e7555d48608adf6bfbe694b4a93f18357a661757ff30821a89eb3e18d4a0922ef9b64ba80676e085f3135adc460e1761319ec8d067fb4ed7587c16d1218cb3f1971a2c8afdba003f672b36a334ff0d6353b8642898de1071ceeaae6aafbe6472425115c52a29a617ff259049d662d9152e6c0d8963ead8091cc31b1385c71f4c15e69ebda483c7ce80e4a900b990ef0e66a16db1659384149693898bc616ad07d816fc1a275a185c71f4c15e69ebda483c7ce80e4a900b990ef0e66a17ff259049d662d9152e6c0d8963ead8091cc31b138642898de1071ceeaae6aafbe6472425115c52a29a618cb3f1971a2c8afdba003f672b36a334ff0d6353b85f3135adc460e1761319ec8d067fb4ed7587c16d121757ff30821a89eb3e18d4a0922ef9b64ba80676e085d1822e7555d48608adf6bfbe694b4a93f18357a6617976e78195a7d931f646665c3fb15e39264b6b54c861d9ca3690d66d0ed4273d871a7133ceb243c45bf6190e5502ba0fb4557ebecf3fe631b840b02b5bd8527ff92b4d13b14f44077f42a1266679896aecf7fffaa00a9d066d9ed02bd29b289ebd44fff2b86925eafcb7ff273614f402474125b1e2f7cd6f6c3c6414539c9e00a47aa5f88d675c23984d24ebe057c98bbaab2b0a7fec0596766525c6be5014110006009551c4df3fda6009b002d4f410ba546031606f1802855a5c6f685717fe60a93d8b7dc51b5ec413b25852eabceb17a4868a008d9c1a6ca6e6aaebf3a6b7481ec826655112d0ca7fe0a81c4121a8a7262cbf50a0a6f5e5a088785e3f6007ca22d7c35a144460a91e849552d60877f6e802d7fdc005fcb626757eb05f5e947219ce75270d0f1b6e00687d79142d9a685762449627f8ab033c29131e087fd832ebaffe619f9bcae3c04c925f1b510a523893a0051bac0180ae95b154c32c5da643e9f37adaf24357fd5d284cb25e9e59b2fbbb0beeee1f9c249ba96cbe0037fae101aee87eba4ae5fc44030e589b46d794c87fd47ad2c1c0cd1b1315d763005adee4cc98429c2ce001d012d68223fdc2c0b064dbc52b24514adce4aa77fd4359cbebc6f1a8a5a63d3b5202fc00000000002e00017fe279ee1d01eadce0a35d4083afdc977d9e9e7fd50503bca24af011d5ac479b9da542484f50ddff9ffe62519fa6bda67955c9d6158a7bb7a38e6c5ce877fd6e440221537dba7eb691b1c8882ecfcf3be87351ffcb9e488ebad8b7ff12ea580e74bc3f2cd62446d47fd9c69904ea7c8593cb42b2cd1714941185e8eb2f1ffb29b42db220cdb058c7ea95ca1c79aa1c9e1a8387fdd232a5b55efd0b4e441c3f15469d3af5db553d79ff9a9c465ca7c7b0590ea7b62ef6fb8a1cef837c6b7fe168845fb56b2cf0234a9e2b173fbccd44c5a12f9ff84f09c127141e68b30b33485e278b15c5ef5021c7fe67a6a4e85f0d7fb4a62781fbd7fa9e74b55fa9c5ff723221454f5b355ee57a6675f2527a34077670f27fec38d0e43823cd4bbf16b38b950dd55fe14a38419ff62d974d102251348e99ad6e797ab07c682d981747ff27f6487769101f8029e24613a8513ca46670ac01ff5748d39d9537f022aa38753bd1447ba928bebc0a7ff9263a2f5235b3bf461aee6169de5ef0fbaee458dff4fca56d3fb08f5fa8d138ab8ea0bb0d1ca2ee3f27ffffffffffffffffffffffffffffffffffffffeb0dff4c8e7e851e6adbe2fa62c3668c1b0064661700f58006d9c5d0adca4c40b9e5119e9621a10f04511914dff4fca56d3fb08f5fa8d138ab8ea0bb0d1ca2ee258800d809b78896efe07fd61db9ec57aec35b998f2c99ff5748d39d9537f022aa38753bd1447ba928beb8e38013c72f1bc7dc32b440e94c746af22aa01eb5c5739ff62d974d102251348e99ad6e797ab07c682d97cd680198595b17a0f2804b59d87e042805618b4aa0351dff723221454f5b355ee57a6675f2527a3407766afc801e977ba04a94d30fdcb561d4e8c04332bb3a5d04dff84f09c127141e68b30b33485e278b15c5ef4faf88022dcd5a4aa102f4b1bbe3c0eab962c50a24aaaaddff9a9c465ca7c7b0590ea7b62ef6fb8a1cef83744780263966fb15837a6c34bd4d32e8eb6bee7a1713afdffb29b42db220cdb058c7ea95ca1c79aa1c9e19f4a80291bbfddeac824581496e4e3777d13030c4178075ffcb9e488ebad8b7ff12ea580e74bc3f2cd6243d3a802afafc435db50fee2a53b864625abdb7b0af21a01ffe62519fa6bda67955c9d6158a7bb7a38e6c5c47e802bca63414390e575a59c2c4adfd0400000000002e00017fe279ee1d01eadce0a35d4083afdc977d9464802b852d3e3f32e4ecea289cffa5211b3367bd643fa001d012d68223fdc2c0b064dbc52b24514adce407d802a2d7b34da161a64d0444f41111e063db6456a05a0037fae101aee87eba4ae5fc44030e589b46d78aee8027cd1450019e6064351c3fb36da0e4aef5adc89e20051bac0180ae95b154c32c5da643e9f37adaf1aea8023ffa0349d98a814fa0a16b8de6318ad8f2f0fcfe00687d79142d9a685762449627f8ab033c2913159f801f57e3bede5758d9d340af5f590a1a5f7787a392a007ca22d7c35a144460a91e849552d60877f6e78db8019f56c274823ae4a13bec4da7ad154314e85b9a8e008d9c1a6ca6e6aaebf3a6b7481ec826655112caba8013fa69899ada3941afebeefff9ff6aae3b20c2692009b002d4f410ba546031606f1802855a5c6f680c6800d8c9eb0bfdb8beda4e1d08329093c39bebac89d200a47aa5f88d675c23984d24ebe057c98bbaab27e08006d4b2ec4eb0bbf880bd5ed99986769513080280200a9d066d9ed02bd29b289ebd44fff2b86925eae3280000000000000000000000000000000000000013f600aae1988f3af20790274425bd8a9d0064661700f5 (number i)

def directions : Directions 40 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff9264f1a4b68877eddca6cdfff1db242411d40a2a00ad017a19db477c89ef76eaf9548789c6992313167ff277ccb800aaab17764e41c8535345ac03685b4c600a696d9618b5056bba8e9372814f298abbc18d18e7fec1e9729a4ab07e6ee2ea25e4ac727bcdde3a57de009c121d4752b4c36eb228f95ca8ae8bb3d5400cfc7fe642b30dc55dfeeb5437ffcded1d2a194f90e15d6008db593a284771e8d71ff51747253694ff25e92cf7fe1090f0f4deee11efca592d71eee9a7a6e08249a2007bdbc3c2c8447b840d69b4a38445961647df6d987fdc929b175ee2385ca3802ba2e36b25ac03685b4c60066f533c8ea880452af2000c84b8b579ac1bc7a8b7fd8fb78ae2b52cf245375c1a8d5d45d130aaffcc12004f85a3596d53e06447457686d4e3610c88716a097fd65a49a79d2bea5115c5b235fac359d510f9cb9ca003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf7fd4bfa179892e20dd84224541aade1d8e59b73b3aa001b66c396d25de20488d64c80038936f6fb8afd767fd4359cbebc6f1a8a5a63d3b5202fc0000000000020000000000000000000000000000000000000000007fd4bfa179892e20dd84224541aade1d8e59b73b3a9ffe4993c692da21dfb7729b37ffc76c9090475028a7fd65a49a79d2bea5115c5b235fac359d510f9cb9c9ffc9df32e002aaac5dd93907214d4d16b00da16d317fd8fb78ae2b52cf245375c1a8d5d45d130aaffcc11ffb07a5ca692ac1f9bb8ba89792b1c9ef3778e95f77fdc929b175ee2385ca3802ba2e36b25ac03685b4c5ff990acc371577fbad50dfff37b474a8653e4385757fe1090f0f4deee11efca592d71eee9a7a6e08249a1ff84243c3d37bb847bf2964b5c7bba69e9b82092687fe642b30dc55dfeeb5437ffcded1d2a194f90e15d5ff724a6c5d7b88e1728e00ae8b8dac96b00da16d317fec1e9729a4ab07e6ee2ea25e4ac727bcdde3a57ddff63ede2b8ad4b3c914dd706a35751744c2abff3047ff277ccb800aaab17764e41c8535345ac03685b4c5ff5969269e74afa9445716c8d7eb0d675443e72e727ff9264f1a4b68877eddca6cdfff1db242411d40a29ff52fe85e624b8837610891506ab78763966dcecea8000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf0000000000008006d9b0e5b49778812235932000e24dbdbee2bf5d9ff52fe85e624b8837610891506ab78763966dcecea800d883347ff5554e889b1be37acacba53fc97a4b3dff5969269e74afa9445716c8d7eb0d675443e72e728013e168d65b54f81911d15da1b538d843221c5a825ff63ede2b8ad4b3c914dd706a35751744c2abff3048019bd4cf23aa20114abc8003212e2d5e6b06f1ea2dff724a6c5d7b88e1728e00ae8b8dac96b00da16d31801ef6f0f0b2111ee1035a6d28e111658591f7db661ff84243c3d37bb847bf2964b5c7bba69e9b820926880236d64e8a11dc7a35c7fd45d1c94da53fc97a4b3dff990acc371577fbad50dfff37b474a8653e4385758027048751d4ad30dbac8a3e572a2ba2ecf550033f1ffb07a5ca692ac1f9bb8ba89792b1c9ef3778e95f78029a5b65862d415aeea3a4dca053ca62aef0634639ffc9df32e002aaac5dd93907214d4d16b00da16d31802b405e8676d1df227bddbabe5521e271a648c4c59ffe4993c692da21dfb7729b37ffc76c9090475028a802bca63414390e575a59c2c4adfd04000000000002000000000000000000000000000000000000000000802b405e8676d1df227bddbabe5521e271a648c4c5a001b66c396d25de20488d64c80038936f6fb8afd768029a5b65862d415aeea3a4dca053ca62aef063463a003620cd1ffd5553a226c6f8deb2b2e94ff25e92cf8027048751d4ad30dbac8a3e572a2ba2ecf550033f2004f85a3596d53e06447457686d4e3610c88716a0980236d64e8a11dc7a35c7fd45d1c94da53fc97a4b3e0066f533c8ea880452af2000c84b8b579ac1bc7a8b801ef6f0f0b2111ee1035a6d28e111658591f7db662007bdbc3c2c8447b840d69b4a38445961647df6d988019bd4cf23aa20114abc8003212e2d5e6b06f1ea2e008db593a284771e8d71ff51747253694ff25e92cf8013e168d65b54f81911d15da1b538d843221c5a826009c121d4752b4c36eb228f95ca8ae8bb3d5400cfc800d883347ff5554e889b1be37acacba53fc97a4b3e00a696d9618b5056bba8e9372814f298abbc18d18e8006d9b0e5b49778812235932000e24dbdbee2bf5da00ad017a19db477c89ef76eaf9548789c699231316800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 40 := fun i =>
  if i.val < 20 then
    if i.val < 10 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            (0,20)
          else
            (1,21)
        else
          if i.val < 3 then
            (2,22)
          else
            if i.val < 4 then
              (3,23)
            else
              (4,24)
      else
        if i.val < 7 then
          if i.val < 6 then
            (5,25)
          else
            (6,26)
        else
          if i.val < 8 then
            (7,27)
          else
            if i.val < 9 then
              (8,28)
            else
              (9,29)
    else
      if i.val < 15 then
        if i.val < 12 then
          if i.val < 11 then
            (10,30)
          else
            (11,31)
        else
          if i.val < 13 then
            (12,32)
          else
            if i.val < 14 then
              (13,33)
            else
              (14,34)
      else
        if i.val < 17 then
          if i.val < 16 then
            (15,35)
          else
            (16,36)
        else
          if i.val < 18 then
            (17,37)
          else
            if i.val < 19 then
              (18,38)
            else
              (19,39)
  else
    if i.val < 30 then
      if i.val < 25 then
        if i.val < 22 then
          if i.val < 21 then
            (1,20)
          else
            (2,21)
        else
          if i.val < 23 then
            (3,22)
          else
            if i.val < 24 then
              (4,23)
            else
              (5,24)
      else
        if i.val < 27 then
          if i.val < 26 then
            (6,25)
          else
            (7,26)
        else
          if i.val < 28 then
            (7,28)
          else
            if i.val < 29 then
              (8,29)
            else
              (9,30)
    else
      if i.val < 35 then
        if i.val < 32 then
          if i.val < 31 then
            (10,31)
          else
            (11,32)
        else
          if i.val < 33 then
            (12,33)
          else
            if i.val < 34 then
              (14,33)
            else
              (15,34)
      else
        if i.val < 38 then
          if i.val < 36 then
            (16,35)
          else
            if i.val < 37 then
              (17,36)
            else
              (18,37)
        else
          if i.val < 39 then
            (19,38)
          else
            if i.val < 40 then
              (20,39)
            else
              (0,0)

def localRows : Rows 40 := fun i =>
  if i.val < 20 then
    if i.val < 10 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 20]
        else
          if i.val < 3 then
            [2, 21]
          else
            if i.val < 4 then
              [3, 22]
            else
              [4, 23]
      else
        if i.val < 7 then
          if i.val < 6 then
            [5, 24]
          else
            [6, 25]
        else
          if i.val < 8 then
            [7, 26, 27]
          else
            if i.val < 9 then
              [8, 28]
            else
              [9, 29]
    else
      if i.val < 15 then
        if i.val < 12 then
          if i.val < 11 then
            [10, 30]
          else
            [11, 31]
        else
          if i.val < 13 then
            [12, 32]
          else
            if i.val < 14 then
              [13]
            else
              [14, 33]
      else
        if i.val < 17 then
          if i.val < 16 then
            [15, 34]
          else
            [16, 35]
        else
          if i.val < 18 then
            [17, 36]
          else
            if i.val < 19 then
              [18, 37]
            else
              [19, 38]
  else
    if i.val < 30 then
      if i.val < 25 then
        if i.val < 22 then
          if i.val < 21 then
            [0, 20, 39]
          else
            [1, 21]
        else
          if i.val < 23 then
            [2, 22]
          else
            if i.val < 24 then
              [3, 23]
            else
              [4, 24]
      else
        if i.val < 27 then
          if i.val < 26 then
            [5, 25]
          else
            [6, 26]
        else
          if i.val < 28 then
            [7]
          else
            if i.val < 29 then
              [8, 27]
            else
              [9, 28]
    else
      if i.val < 35 then
        if i.val < 32 then
          if i.val < 31 then
            [10, 29]
          else
            [11, 30]
        else
          if i.val < 33 then
            [12, 31]
          else
            if i.val < 34 then
              [13, 32, 33]
            else
              [14, 34]
      else
        if i.val < 38 then
          if i.val < 36 then
            [15, 35]
          else
            if i.val < 37 then
              [16, 36]
            else
              [17, 37]
        else
          if i.val < 39 then
            [18, 38]
          else
            if i.val < 40 then
              [19, 39]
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
theorem checkedFrom50 : Segment sampleCheck 50 60 :=
  Segment.checked (by decide +kernel)

end Erdos1045.Stationary.Order40
