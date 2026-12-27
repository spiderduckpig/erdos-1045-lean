module

public import Diameter.StationaryFast
public import Diameter.StationaryChunks
public import Diameter.StationaryGrid42

@[expose] public section

namespace Erdos1045.Stationary.Order42

open Grid

def center : Input 42 := fun i =>
  SecantMatrix.signedDigit 170 0x20000000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000000000000000000806a94c7eec42ae783ee5e833eea6e6cc17b0047ab20300d3fd60882355cdbca7ab5ab039b8a8f7e7390480e88cddfb4d0d24bd7cbe265e833cfa72119e226d203d2d8d6e59eb5b67400bd31c6b96d24c1ce5b3e3180e88cddfb4d0d24bd7cbe265e833cfa72119e226d20300d3fd60882355cdbca7ab5ab039b8a8f7e73904806a94c7eec42ae783ee5e833eea6e6cc17b0047ab201aa531fbb10ab9e0fb97a0cfba9b9b305ec011eac80c034ff582208d5736f29ead6ac0e6e2a3df9ce41203a23377ed343492f5f2f8997a0cf3e9c8467889b480f4b635b967ad6d9d002f4c71ae5b49307396cf8c603a23377ed343492f5f2f8997a0cf3e9c8467889b480c034ff582208d5736f29ead6ac0e6e2a3df9ce41201aa531fbb10ab9e0fb97a0cfba9b9b305ec011eac806a94c7eec42ae783ee5e833eea6e6cc17b0047ab20300d3fd60882355cdbca7ab5ab039b8a8f7e7390480e88cddfb4d0d24bd7cbe265e833cfa72119e226d203d2d8d6e59eb5b67400bd31c6b96d24c1ce5b3e3180e88cddfb4d0d24bd7cbe265e833cfa72119e226d20300d3fd60882355cdbca7ab5ab039b8a8f7e73904806a94c7eec42ae783ee5e833eea6e6cc17b0047ab219b7bcf472925dbaaf61efbd8a728dadb488db7737862f336c212f4ebc49a371917c25b8e8fc3723ce58a185425f07ec258436ae44b450c140f3adf000d120d8615097c1fb09610dab912d1430503ceb7c0034483618bccdb084bd3af1268dc645f096e3a3f0dc8f3962866def3d1ca4976eabd87bef629ca36b6d2236ddcde1a60a5ecc7a12658f62d62394de7a2174711f379b9866def3d1ca4976eabd87bef629ca36b6d2236ddcde18bccdb084bd3af1268dc645f096e3a3f0dc8f39628615097c1fb09610dab912d1430503ceb7c00344836185425f07ec258436ae44b450c140f3adf000d120d862f336c212f4ebc49a371917c25b8e8fc3723ce58a19b7bcf472925dbaaf61efbd8a728dadb488db77378698297b31e849963d8b588e5379e885d1c47cde6e619b7bcf472925dbaaf61efbd8a728dadb488db7737862f336c212f4ebc49a371917c25b8e8fc3723ce58a185425f07ec258436ae44b450c140f3adf000d120d8615097c1fb09610dab912d1430503ceb7c0034483618bccdb084bd3af1268dc645f096e3a3f0dc8f3962866def3d1ca4976eabd87bef629ca36b6d2236ddcde1a60a5ecc7a12658f62d62394de7a2174711f379b97ff976cb4a8f81735b703afbd0050866ad26d90c69600aa66b1ed2956b7294bfc41b43a2859323db6849f7ff30684777cd87c18af84278d99340a7d0a809154200a58882021cfd5a3ae01cc3bd611a7c8f00f48ee37fecd6e893e65580918b14822845eda0b8d1c478872009ce0cf4ec4b367e163250972c01e8610a2b46b717fe70b957a7ae96f6a28482cc7f86b9d958646dbc560090a125dca789b19034be02bc0c0c2371dc13b6217fe1c5c82c23fc0756adfa80fed5efc350b94707a8e00810fc55007ca54bb64f54eab7154acb2d42f2fcf7fdd23d2af472c3e9c8a7a52967a2d754756cf72d2a006e867712f0594bccb62e5953655ee35758b140787fd941c622ee9f88373bf59de019dff95b1054411da005979297071b1555688462582eb286ff5369cca117fd6a3fae78c81060e5c3545cfb3680910ed88c4f8a00417f0600090004ab8365bb248c2018ff3516717b7fd4f1921d54e034be96d6901763a2655d661e7a17600282e169ecfc98596eb8aa11bb0edd820b86058ed7fd4359cbebc6f1a8a5a63d3b5202fc0000000001aa000e218c6fc6f0179a03ae9d8e5bb7b1ed28effd687fd47462458865e21e6415ca73f72e69e38ac75f54dfff3ef54996fe107897a84949f28a76c5d83631d267fd5ac79c3dbc6ee740a7002648fd19b71cdc6c36c1ffda2db2fb7be35f627ba52b7ca22208691d1748547fd7d6ce79128c7445e464ec7f03410029ffb8ea559ffc170cec71daa65e14cf3e7a75400564bce1770be7fdae543d2cbdf991a28bfb95e492c0870b765e73d1ffaa4f9c6b636dbf7ff1d574576be76ff5369cc9e07fde60032e830b00ea7429f0aefe38997cd8dfded6dff94287f4bb8fee2f5670fd6a471d75081f432140a7fe2a5f54c5eee725b5aebdad6f69d90f4c34632a5dff8049cb02671f4662a43e10c5fcc37b07e1f432b17fe79d79b1a210618cd901484bb140c92ab902e6fb1ff6f2fdc17cb6b9095225661ee173a0d91d9e8819b7fed2a07444185ab20321ba6ed27c4226a79b924205ff613d4db3918636d5c7935fb5983c2aa0fafc56b77ff32bc9f130e42d67e8dc0f188db2a20cacd771d81ff56c22411286c25adaf801038ddbd7b2c737081597ff98028384554c771d1baf339393a93c996b951311ff4ffa82ed06a6af87c66beb880e8103a9723857bc7ffffffffffffffffffffffffffffffffffffffeb0dff4d0dad1f1c9d5552ef73b4fa29af201592c674ef80067fd7c7baab388e2e450cc6c6c56c366946ac3bdff4ffa82ed06a6af87c66beb880e8103a972385636800cd4360ecf1bd2981723f0e7724d5df353288bae1ff56c22411286c25adaf801038ddbd7b2c73707e588012d5f8bbbe7a54dfcde45912d83bdd958646d98d1ff613d4db3918636d5c7935fb5983c2aa0fafc524e801862864e5def9e7326feb7b44ebf36d546fd16e69ff6f2fdc17cb6b9095225661ee173a0d91d9e87be5801d5a0ab3a1118da4a514252909626f0b3cb9cb7c1ff8049cb02671f4662a43e10c5fcc37b07e1f42bd280219ffcd17cf4ff158bd60f5101c7668327201f955ff94287f4bb8fee2f5670fd6a471d75081f4320c2b80251abc2d342066e5d74046a1b6d3f78f489a17821ffaa4f9c6b636dbf7ff1d574576be76ff5369cc1308028293186ed738bba1b9b1380fcbeffd6004714c01ffc170cec71daa65e14cf3e7a75400564bce176757802a53863c2439118bf58ffd9b702e648e32393c069ffda2db2fb7be35f627ba52b7ca22208691d173e6c802b8b9dba779a1de19bea358c08d1961c7538a07e1fff3ef54996fe107897a84949f28a76c5d836312f4802bca63414390e575a59c2c4adfd040000000001aa000e218c6fc6f0179a03ae9d8e5bb7b1ed28eff328802b0e6de2ab1fcb4169296fe89c5d9aa299e1867f600282e169ecfc98596eb8aa11bb0edd820b8604ed880295c0518737ef9f1a3caba304c97f6ef12773bfce00417f0600090004ab8365bb248c2018ff351667cc8026be39dd116077c8c40a621fe62006a4efabc031e005979297071b1555688462582eb286ff5369cc0ff8022dc2d50b8d3c1637585ad6985d28ab8a9308ecbe006e867712f0594bccb62e5953655ee35758b1384f801e3a37d3dc03f8a952057f012a103caf46b8fa3ae00810fc55007ca54bb64f54eab7154acb2d42f28bb8018f46a8585169095d7b7d3380794626a79b92658a0090a125dca789b19034be02bc0c0c2371dc13b049801329176c19aa7f6e74eb7dd7ba125f472e3b89c4e009ce0cf4ec4b367e163250972c01e8610a2b466f5800cf97b88832783e7507bd87266cbf582f57f7118600a58882021cfd5a3ae01cc3bd611a7c8f00f48bda80068934b5707e8ca48fc5042ffaf79952d926f615200aa66b1ed2956b7294bfc41b43a2859323db68317800000000000000000000000000000000000000141200ab60c729392481001c5517512831201592c674ef (number i)

def directions : Directions 42 := fun i b =>
  SecantMatrix.signedDigit 170 0x7ff9792dac4c2f51901bd5df6cd0e88b256fa92a7aa00ad34b5315dcea13f4b1c513297890ca4aecec3c67ff317ae2280b1ee5190f466a8fc9933120457367ae00a7615dd780a5b1df3ba16205ebc5aec3220a12ab7fecfffebc5895e22cae4f0b5fcfd6f063a4ce01e56009dd0d7603711b0fba0f49593096e8267dde82f147fe754f6b7c69cd95237cf41e18304cca8cbe9009660090b9d3f918d2311deeae716234558c92c655b6357fe236fff93ab67b49a1f579db65cc24b3da64ea1a60080672ecb7d39a812a228afa834c9bb3ef7c9622e7fddc35daf2a35ee0044e837dc6bbc64264f7e4d92e006d363fe9b35befdcef34ef5b00c9f5ec0828df907fda1384fadd3f90a8b25aab9f318600e5e3dd1429e005794c6828721caeb4b385895bfa08000000000007fd73c8b5b76653f9060be17493ca4ef4bbf27780d6003ffe7547aa72b1625be761d796bf16b8a6a5e4367fd54eae1bbb68699b32e9e084626557c5debc209520026fa2f0c036c09cc9978b25db6fbf3842a40b07d7fd454f5741f32bb7ee61e4d4152dbbd0c70b7027ba000d1703671e3f7fddb2462430d518f5d5179278df7fd454f5741f32bb7ee61e4d4152dbbd0c70b7027b9fff2e8fc98e1c080224db9dbcf2ae70a2ae86d87217fd54eae1bbb68699b32e9e084626557c5debc20951ffd905d0f3fc93f63366874da249040c7bd5bf4f837fd73c8b5b76653f9060be17493ca4ef4bbf27780d5ffc0018ab8558d4e9da4189e286940e947595a1bca7fda1384fadd3f90a8b25aab9f318600e5e3dd1429dffa86b397d78de3514b4c7a76a405f8000000000007fddc35daf2a35ee0044e837dc6bbc64264f7e4d92dff92c9c0164ca4102310cb10a4ff360a13f7d720707fe236fff93ab67b49a1f579db65cc24b3da64ea1a5ff7f98d13482c657ed5dd75057cb3644c108369dd27fe754f6b7c69cd95237cf41e18304cca8cbe900965ff6f462c06e72dcee211518e9dcbaa736d39aa49cb7fecfffebc5895e22cae4f0b5fcfd6f063a4ce01e55ff622f289fc8ee4f045f0b6a6cf6917d982217d0ec7ff317ae2280b1ee5190f466a8fc9933120457367adff589ea2287f5a4e20c45e9dfa143a513cddf5ed557ff9792dac4c2f51901bd5df6cd0e88b256fa92a7a9ff52cb4acea2315ec0b4e3aecd6876f35b51313c3a8000000000000000000000000000000000000000001ff50d672faf1bc6a29698f4ed480bf000000000000800686d253b3d0ae6fe42a20932f1774da9056d5859ff52cb4acea2315ec0b4e3aecd6876f35b51313c3a800ce851dd7f4e11ae6f0b99570366ccedfba8c9855ff589ea2287f5a4e20c45e9dfa143a513cddf5ed558013000143a76a1dd351b0f4a030290f9c5b31fe1adff622f289fc8ee4f045f0b6a6cf6917d982217d0ec8018ab0948396326adc830be1e7cfb33573416ff69dff6f462c06e72dcee211518e9dcbaa736d39aa49cb801dc90006c54984b65e0a86249a33db4c259b15e5dff7f98d13482c657ed5dd75057cb3644c108369dd280223ca250d5ca11ffbb17c82394439bd9b081b26d5ff92c9c0164ca4102310cb10a4ff360a13f7d720708025ec7b0522c06f574da55460ce79ff1a1c22ebd65ffa86b397d78de3514b4c7a76a405f8000000000008028c374a4899ac06f9f41e8b6c35b10b440d887f2dffc0018ab8558d4e9da4189e286940e947595a1bca802ab151e444979664cd161f7b9d9aa83a2143df6b1ffd905d0f3fc93f63366874da249040c7bd5bf4f83802bab0a8be0cd448119e1b2bead2442f38f48fd849fff2e8fc98e1c080224db9dbcf2ae70a2ae86d8721802bab0a8be0cd448119e1b2bead2442f38f48fd84a000d1703671e3f7fddb2462430d518f5d5179278df802ab151e444979664cd161f7b9d9aa83a2143df6b20026fa2f0c036c09cc9978b25db6fbf3842a40b07d8028c374a4899ac06f9f41e8b6c35b10b440d887f2e003ffe7547aa72b1625be761d796bf16b8a6a5e4368025ec7b0522c06f574da55460ce79ff1a1c22ebd66005794c6828721caeb4b385895bfa080000000000080223ca250d5ca11ffbb17c82394439bd9b081b26d6006d363fe9b35befdcef34ef5b00c9f5ec0828df90801dc90006c54984b65e0a86249a33db4c259b15e5e0080672ecb7d39a812a228afa834c9bb3ef7c9622e8018ab0948396326adc830be1e7cfb33573416ff69e0090b9d3f918d2311deeae716234558c92c655b6358013000143a76a1dd351b0f4a030290f9c5b31fe1ae009dd0d7603711b0fba0f49593096e8267dde82f14800ce851dd7f4e11ae6f0b99570366ccedfba8c985600a7615dd780a5b1df3ba16205ebc5aec3220a12ab800686d253b3d0ae6fe42a20932f1774da9056d585a00ad34b5315dcea13f4b1c513297890ca4aecec3c6800000000000000000000000000000000000000000200af298d050e4395d69670b12b7f41000000000000 (2*i.val + if b then 1 else 0)

def edges : Edges 42 := fun i =>
  if i.val < 21 then
    if i.val < 10 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            (0,21)
          else
            (1,22)
        else
          if i.val < 3 then
            (2,23)
          else
            if i.val < 4 then
              (3,24)
            else
              (4,25)
      else
        if i.val < 7 then
          if i.val < 6 then
            (5,26)
          else
            (6,27)
        else
          if i.val < 8 then
            (7,28)
          else
            if i.val < 9 then
              (8,29)
            else
              (9,30)
    else
      if i.val < 15 then
        if i.val < 12 then
          if i.val < 11 then
            (10,31)
          else
            (11,32)
        else
          if i.val < 13 then
            (12,33)
          else
            if i.val < 14 then
              (13,34)
            else
              (14,35)
      else
        if i.val < 18 then
          if i.val < 16 then
            (15,36)
          else
            if i.val < 17 then
              (16,37)
            else
              (17,38)
        else
          if i.val < 19 then
            (18,39)
          else
            if i.val < 20 then
              (19,40)
            else
              (20,41)
  else
    if i.val < 32 then
      if i.val < 26 then
        if i.val < 23 then
          if i.val < 22 then
            (1,21)
          else
            (2,22)
        else
          if i.val < 24 then
            (3,23)
          else
            if i.val < 25 then
              (4,24)
            else
              (5,25)
      else
        if i.val < 29 then
          if i.val < 27 then
            (6,26)
          else
            if i.val < 28 then
              (7,27)
            else
              (7,29)
        else
          if i.val < 30 then
            (8,30)
          else
            if i.val < 31 then
              (9,31)
            else
              (10,32)
    else
      if i.val < 37 then
        if i.val < 34 then
          if i.val < 33 then
            (11,33)
          else
            (12,34)
        else
          if i.val < 35 then
            (13,35)
          else
            if i.val < 36 then
              (15,35)
            else
              (16,36)
      else
        if i.val < 40 then
          if i.val < 38 then
            (17,37)
          else
            if i.val < 39 then
              (18,38)
            else
              (19,39)
        else
          if i.val < 41 then
            (20,40)
          else
            if i.val < 42 then
              (21,41)
            else
              (0,0)

def localRows : Rows 42 := fun i =>
  if i.val < 21 then
    if i.val < 10 then
      if i.val < 5 then
        if i.val < 2 then
          if i.val < 1 then
            [0]
          else
            [1, 21]
        else
          if i.val < 3 then
            [2, 22]
          else
            if i.val < 4 then
              [3, 23]
            else
              [4, 24]
      else
        if i.val < 7 then
          if i.val < 6 then
            [5, 25]
          else
            [6, 26]
        else
          if i.val < 8 then
            [7, 27, 28]
          else
            if i.val < 9 then
              [8, 29]
            else
              [9, 30]
    else
      if i.val < 15 then
        if i.val < 12 then
          if i.val < 11 then
            [10, 31]
          else
            [11, 32]
        else
          if i.val < 13 then
            [12, 33]
          else
            if i.val < 14 then
              [13, 34]
            else
              [14]
      else
        if i.val < 18 then
          if i.val < 16 then
            [15, 35]
          else
            if i.val < 17 then
              [16, 36]
            else
              [17, 37]
        else
          if i.val < 19 then
            [18, 38]
          else
            if i.val < 20 then
              [19, 39]
            else
              [20, 40]
  else
    if i.val < 32 then
      if i.val < 26 then
        if i.val < 23 then
          if i.val < 22 then
            [0, 21, 41]
          else
            [1, 22]
        else
          if i.val < 24 then
            [2, 23]
          else
            if i.val < 25 then
              [3, 24]
            else
              [4, 25]
      else
        if i.val < 29 then
          if i.val < 27 then
            [5, 26]
          else
            if i.val < 28 then
              [6, 27]
            else
              [7]
        else
          if i.val < 30 then
            [8, 28]
          else
            if i.val < 31 then
              [9, 29]
            else
              [10, 30]
    else
      if i.val < 37 then
        if i.val < 34 then
          if i.val < 33 then
            [11, 31]
          else
            [12, 32]
        else
          if i.val < 35 then
            [13, 33]
          else
            if i.val < 36 then
              [14, 34, 35]
            else
              [15, 36]
      else
        if i.val < 40 then
          if i.val < 38 then
            [16, 37]
          else
            if i.val < 39 then
              [17, 38]
            else
              [18, 39]
        else
          if i.val < 41 then
            [19, 40]
          else
            if i.val < 42 then
              [20, 41]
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

end Erdos1045.Stationary.Order42
