module

public import Diameter.ProjectionCholeskySlim
import Diameter.BuildAfterMatrixFrame12

@[expose] public section

namespace Erdos1045.SecantMatrix.Root12

def rows (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          0xc825ce3b1
        else
          if i < 2 then
            0x94cfa1553800000000
          else
            0xcc55b68eb818ab9d916a994fee1
      else
        if i < 4 then
          0x9eb1820c492a8d963d8001b6fef7c1bbdf5f
        else
          if i < 5 then
            0xac39a4e3c78da6d0b770f64c0ba7f9f90a3386ab64e88
          else
            0xc8f03cc1e98ddccebc79a31698c736b71286852e0fd617ea50caba
    else
      if i < 9 then
        if i < 7 then
          0x99f1afc10818a96faf8002a96a38022a0dec85ccc23207df26f99d84e3a91ad
        else
          if i < 8 then
            0xd11588d9e759103eed6a96b93a37c1b9b17e85641bdb67f281ce7284887fadf7e07e6d82
          else
            0xa1a52c8ea8b66316237bac15cde7f694a257864d62f197ecc60968865d2564b7d88e890586625530a
      else
        if i < 10 then
          0xbb504301969c54568b6eeef11f285f7357f2858c11cd07e6ec62de830f036417ee1d7d4e82f8f9d037c8e6498b
        else
          if i < 11 then
            0xba436e98b8c92f57ab79a324a79814bf3cb385c785dd58100ffa5c869c70317807464713882331e177eb217bdb73f0ad589
          else
            0xb0c3ca02462e82a8b170f7e24578723f997a84d8da42780516fd398274ca680811676e41810a69a1e7f79e079a82e8420c789f21a1d3
  else
    if i < 18 then
      if i < 15 then
        if i < 13 then
          0xd74b88b0f8b67a7e106eed1e80d8046fb7e184cd6743c8247b4ae684669099f83ab422c886568d3af848a8dd4b6a70dfa658000000008397884fa
        else
          if i < 14 then
            0x9dde58f4b8000000007bac4423985f8abfdf870c0d7ad7f4c7786784aaa9ff9825d2becb82aa9fe4c82b0be34f81048b0d26e6c93af178b1716ba800000000
          else
            0xba436e98b7a07540216eed1e80d807d41fbd852fc8b0280cf355d982e16eadb838b83cbc82c8ee36c7e0619d9875bab8161740926a4e80d3b2cba814de842573f0ad589
      else
        if i < 16 then
          0xb0c3ca0249d17d574f7bac442397498581f08601155d57f82be043868aba1b280e4ac9be8664ad4c98290ffd4375bab29d667e81fb3e7b60a759a9567232a082e8420c7760de5e2d
        else
          if i < 17 then
            0xa1a52c8ea78dc0668679a324a7980b38879984cd6743c7f1b5364282e16eadb807d41fbd81444c200760debbdf82e8456e084b824e777b6af724a7cfbd53007b6c745108277176fb86625530a
          else
            0xbb5043019963aba97570f7e2457736d0a855870c0d7ad7fb90481f868aba1b27f30caa27881702e0e7f82be04373f0a9f71814dee1d780de0296a84b824e777b6c7b14171bbd2d0882f8f9d0383719b675
    else
      if i < 21 then
        if i < 19 then
          0x99f1afc107a08ca80e7bac15cde7fae902c785c785dd57da2d413584669099f7d6f002bd82c8ee36c7eb211e2982e8456e090aefe42978a721a0a6e6c8ef2081048850c8299dd5ec82d8492cd820d9066384e3a91ad
        else
          if i < 20 then
            0xd11588d9e8a6efc1136eeef11f27499ce9dd84d8da4277eb40c34d84aaa9ff97db84b51a8664ad4c97c747c34473f0a9f7189f214421838d3884a6f5101bd76a70e262b848a8917a86555256983946156684887fadf81f81927e
          else
            0xac39a4e3c83e464e828002a96a3819139d22864d62f197ee9891bf869c703177d4f41cb186568d3af9817e04c275bab81617b47db1897b6af724a7b7576e8681048850c7f82be04380d4a939b815170a7d8296d71ad80606f5cd86ab64e88
      else
        if i < 22 then
          0xc8f03cc1e6722331446a96b93a37e7569051858c11cd08096b5da98274ca6807eff005a482aa9fe4c7c54bdd3875bab29d681f9e626880de0296a7b47db1896a70e262b9193710e0882c83e61807d41fbd867a637ea813bf9698852e0fd61815af3546
        else
          if i < 23 then
            0xcc55b68eb8c948ed7a70f64c0ba80d7e318e85ccc2320811e282b2865d2564b80861f866882331e1791936c50f6a70dfa656a98dcd6080d3b2cba8e442d2f87b6c745107c6b9ea9a82d8492cd7ec4069688296d71ad7f82be0438461847507e754626f6a994fee1
          else
            0x9eb1820c46d57269c379a31698c872592f4985641bdb67fdd5f214830f0364181339f698810a69a1e7f8b9b8ed81048b0d27b75722b57b60a759a8bf6d95b27b6c7b14183042ad008655525697d6622a14867a637ea7eae8f583863edbaac807d41fbd8001b6fef83e4420a1

def centers := grid 36 rows

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 32000 in
theorem factor : Cholesky.Slim.test 24 centers = true := by decide +kernel

theorem verified : VerifiedGrid 24 centers :=
  Cholesky.Slim.verified (by decide) factor

end Erdos1045.SecantMatrix.Root12
