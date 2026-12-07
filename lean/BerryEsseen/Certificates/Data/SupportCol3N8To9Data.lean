module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `8 ≤ n ≤ 9` on `[237/200, 7361/4000]` — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N8To9S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨351, 800⟩
    sWit := ⟨967, 1250⟩
    tWit := ⟨967, 1250⟩
    c := ⟨117, 40⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1287, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1287, 51200⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨2261, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2261, 51200⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨647, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 10240⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨4209, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4209, 51200⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3809, 25600⟩, tR := ⟨1621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1621, 10240⟩, tR := ⟨537, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨537, 3200⟩, tR := ⟨9079, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9079, 51200⟩, tR := ⟨4783, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4783, 25600⟩, tR := ⟨10053, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10053, 51200⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨11027, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11027, 51200⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨12001, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12001, 51200⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨519, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨519, 2048⟩, tR := ⟨6731, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6731, 25600⟩, tR := ⟨13949, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13949, 51200⟩, tR := ⟨3609, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3609, 12800⟩, tR := ⟨14923, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14923, 51200⟩, tR := ⟨1541, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1541, 5120⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨239, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨239, 700⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨269, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨269, 700⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨109, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 200⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨793, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨793, 1400⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨823, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨823, 1400⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨853, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨853, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S00G0 : SupportHGroupSpec :=
  { hLo := ⟨83857, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S00G0B0] }

def supCol3N8To9Strip00 : SupportStripSpec :=
  { rhoLo := ⟨237, 200⟩
    rhoHi := ⟨477, 400⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨469259203, 500000000⟩
    bRhoHiHi := ⟨938518407, 1000000000⟩
    bRhoLoHi := ⟨235203861, 250000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N8To9S00G0] }

def supCol3N8To9S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨22361, 50000⟩
    sWit := ⟨7677, 10000⟩
    tWit := ⟨7677, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1287, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1287, 51200⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨2261, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2261, 51200⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3809, 25600⟩, tR := ⟨537, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨537, 3200⟩, tR := ⟨4783, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4783, 25600⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨6731, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6731, 25600⟩, tR := ⟨13949, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13949, 51200⟩, tR := ⟨3609, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3609, 12800⟩, tR := ⟨14923, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14923, 51200⟩, tR := ⟨1541, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1541, 5120⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨239, 700⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨239, 700⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨269, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨269, 700⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨109, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 200⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨793, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨793, 1400⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨823, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨823, 1400⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨853, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨853, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S01G0 : SupportHGroupSpec :=
  { hLo := ⟨83333, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S01G0B0] }

def supCol3N8To9Strip01 : SupportStripSpec :=
  { rhoLo := ⟨477, 400⟩
    rhoHi := ⟨6, 5⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨936229149, 1000000000⟩
    bRhoHiHi := ⟨18724583, 20000000⟩
    bRhoLoHi := ⟨938518407, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N8To9S01G0] }

def supCol3N8To9S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨23049, 50000⟩
    sWit := ⟨4007, 5000⟩
    tWit := ⟨4007, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨2309, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2309, 51200⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨663, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 10240⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨4321, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4321, 51200⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨5327, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5327, 51200⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨6333, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6333, 51200⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨7339, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7339, 51200⟩, tR := ⟨3921, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3921, 25600⟩, tR := ⟨1669, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 10240⟩, tR := ⟨553, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨553, 3200⟩, tR := ⟨9351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9351, 51200⟩, tR := ⟨4927, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4927, 25600⟩, tR := ⟨10357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10357, 51200⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨11363, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11363, 51200⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨12369, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12369, 51200⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1609, 6400⟩, tR := ⟨535, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨535, 2048⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6939, 25600⟩, tR := ⟨14381, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14381, 51200⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3721, 12800⟩, tR := ⟨15387, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨15387, 51200⟩, tR := ⟨31277, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨31277, 102400⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1589, 5120⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨491, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨491, 1400⟩, tR := ⟨13, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 35⟩, tR := ⟨549, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨549, 1400⟩, tR := ⟨289, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨289, 700⟩, tR := ⟨607, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨607, 1400⟩, tR := ⟨159, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨159, 350⟩, tR := ⟨347, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨347, 700⟩, tR := ⟨723, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨723, 1400⟩, tR := ⟨59, 112⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 112⟩, tR := ⟨94, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨94, 175⟩, tR := ⟨219, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 400⟩, tR := ⟨781, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨781, 1400⟩, tR := ⟨1591, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1591, 2800⟩, tR := ⟨81, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 140⟩, tR := ⟨1649, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1649, 2800⟩, tR := ⟨839, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨839, 1400⟩, tR := ⟨1707, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1707, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨11103, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11103, 16384⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨11805, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11805, 16384⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨12507, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12507, 16384⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨13209, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13209, 16384⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨13911, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13911, 16384⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨14613, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14613, 16384⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨15315, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15315, 16384⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨16017, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16017, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S02G0 : SupportHGroupSpec :=
  { hLo := ⟨41237, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S02G0B0] }

def supCol3N8To9Strip02 : SupportStripSpec :=
  { rhoLo := ⟨6, 5⟩
    rhoHi := ⟨97, 80⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨233107737, 250000000⟩
    bRhoHiHi := ⟨932430949, 1000000000⟩
    bRhoLoHi := ⟨18724583, 20000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S02G0] }

def supCol3N8To9S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9487, 20000⟩
    sWit := ⟨3967, 5000⟩
    tWit := ⟨3967, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨2309, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2309, 51200⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨3921, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3921, 25600⟩, tR := ⟨553, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨553, 3200⟩, tR := ⟨4927, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4927, 25600⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1609, 6400⟩, tR := ⟨535, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨535, 2048⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6939, 25600⟩, tR := ⟨14381, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14381, 51200⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3721, 12800⟩, tR := ⟨15387, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨15387, 51200⟩, tR := ⟨31277, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨31277, 102400⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1589, 5120⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨491, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨491, 1400⟩, tR := ⟨13, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 35⟩, tR := ⟨549, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨549, 1400⟩, tR := ⟨289, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨289, 700⟩, tR := ⟨159, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨159, 350⟩, tR := ⟨347, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨347, 700⟩, tR := ⟨94, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨94, 175⟩, tR := ⟨781, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨781, 1400⟩, tR := ⟨1591, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1591, 2800⟩, tR := ⟨81, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 140⟩, tR := ⟨1649, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1649, 2800⟩, tR := ⟨839, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨839, 1400⟩, tR := ⟨1707, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1707, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S03G0 : SupportHGroupSpec :=
  { hLo := ⟨2551, 3125⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S03G0B0] }

def supCol3N8To9Strip03 : SupportStripSpec :=
  { rhoLo := ⟨97, 80⟩
    rhoHi := ⟨49, 40⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨464327097, 500000000⟩
    bRhoHiHi := ⟨185730839, 200000000⟩
    bRhoLoHi := ⟨932430949, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S03G0] }

def supCol3N8To9S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨24367, 50000⟩
    sWit := ⟨1571, 2000⟩
    tWit := ⟨1571, 2000⟩
    c := ⟨57, 20⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1287, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1287, 51200⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3809, 25600⟩, tR := ⟨537, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨537, 3200⟩, tR := ⟨4783, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4783, 25600⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨6731, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6731, 25600⟩, tR := ⟨3609, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3609, 12800⟩, tR := ⟨1541, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1541, 5120⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨793, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨793, 1400⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨823, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨823, 1400⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨5685, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5685, 8192⟩, tR := ⟨3021, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3021, 4096⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨1689, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1689, 2048⟩, tR := ⟨7113, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7113, 8192⟩, tR := ⟨3735, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3735, 4096⟩, tR := ⟨7827, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7827, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S04G0 : SupportHGroupSpec :=
  { hLo := ⟨10101, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S04G0B0] }

def supCol3N8To9Strip04 : SupportStripSpec :=
  { rhoLo := ⟨49, 40⟩
    rhoHi := ⟨99, 80⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨462449391, 500000000⟩
    bRhoHiHi := ⟨924898783, 1000000000⟩
    bRhoLoHi := ⟨185730839, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S04G0] }

def supCol3N8To9S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1, 2⟩
    sWit := ⟨3889, 5000⟩
    tWit := ⟨3889, 5000⟩
    c := ⟨113, 40⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨3921, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3921, 25600⟩, tR := ⟨553, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨553, 3200⟩, tR := ⟨4927, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4927, 25600⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨13, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 35⟩, tR := ⟨289, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨289, 700⟩, tR := ⟨159, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨159, 350⟩, tR := ⟨347, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨347, 700⟩, tR := ⟨94, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨94, 175⟩, tR := ⟨781, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨781, 1400⟩, tR := ⟨81, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 140⟩, tR := ⟨839, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨839, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8093, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8093, 12800⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S05G0 : SupportHGroupSpec :=
  { hLo := ⟨4, 5⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S05G0B0] }

def supCol3N8To9Strip05 : SupportStripSpec :=
  { rhoLo := ⟨99, 80⟩
    rhoHi := ⟨5, 4⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨921164609, 1000000000⟩
    bRhoHiHi := ⟨92116461, 100000000⟩
    bRhoLoHi := ⟨924898783, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S05G0] }

def supCol3N8To9S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨52441, 100000⟩
    sWit := ⟨61, 80⟩
    tWit := ⟨61, 80⟩
    c := ⟨113, 40⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1287, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1287, 51200⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3809, 25600⟩, tR := ⟨537, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨537, 3200⟩, tR := ⟨4783, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4783, 25600⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨6731, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6731, 25600⟩, tR := ⟨3609, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3609, 12800⟩, tR := ⟨1541, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1541, 5120⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨239, 700⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨239, 700⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨359, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨359, 700⟩, tR := ⟨187, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8093, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8093, 12800⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S06G0 : SupportHGroupSpec :=
  { hLo := ⟨78431, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S06G0B0] }

def supCol3N8To9Strip06 : SupportStripSpec :=
  { rhoLo := ⟨5, 4⟩
    rhoHi := ⟨51, 40⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨57109973, 62500000⟩
    bRhoHiHi := ⟨913759569, 1000000000⟩
    bRhoLoHi := ⟨92116461, 100000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S06G0] }

def supCol3N8To9S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨54773, 100000⟩
    sWit := ⟨1869, 2500⟩
    tWit := ⟨1869, 2500⟩
    c := ⟨113, 40⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3809, 25600⟩, tR := ⟨537, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨537, 3200⟩, tR := ⟨4783, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4783, 25600⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S07G0 : SupportHGroupSpec :=
  { hLo := ⟨76923, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S07G0B0] }

def supCol3N8To9Strip07 : SupportStripSpec :=
  { rhoLo := ⟨51, 40⟩
    rhoHi := ⟨13, 10⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨906438241, 1000000000⟩
    bRhoHiHi := ⟨453219121, 500000000⟩
    bRhoLoHi := ⟨913759569, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S07G0] }

def supCol3N8To9S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨57009, 100000⟩
    sWit := ⟨733, 1000⟩
    tWit := ⟨733, 1000⟩
    c := ⟨14, 5⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S08G0 : SupportHGroupSpec :=
  { hLo := ⟨75471, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S08G0B0] }

def supCol3N8To9Strip08 : SupportStripSpec :=
  { rhoLo := ⟨13, 10⟩
    rhoHi := ⟨53, 40⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨179839959, 200000000⟩
    bRhoHiHi := ⟨224799949, 250000000⟩
    bRhoLoHi := ⟨453219121, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S08G0] }

def supCol3N8To9S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨59161, 100000⟩
    sWit := ⟨7187, 10000⟩
    tWit := ⟨7187, 10000⟩
    c := ⟨14, 5⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨401, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨401, 512⟩, tR := ⟨423, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨423, 512⟩, tR := ⟨445, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨445, 512⟩, tR := ⟨467, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨467, 512⟩, tR := ⟨489, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨489, 512⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S09G0 : SupportHGroupSpec :=
  { hLo := ⟨37037, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S09G0B0] }

def supCol3N8To9Strip09 : SupportStripSpec :=
  { rhoLo := ⟨53, 40⟩
    rhoHi := ⟨27, 20⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨446021697, 500000000⟩
    bRhoHiHi := ⟨178408679, 200000000⟩
    bRhoLoHi := ⟨224799949, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S09G0] }

def supCol3N8To9S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30619, 50000⟩
    sWit := ⟨3523, 5000⟩
    tWit := ⟨3523, 5000⟩
    c := ⟨111, 40⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨5755, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5755, 8192⟩, tR := ⟨3051, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3051, 4096⟩, tR := ⟨6449, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6449, 8192⟩, tR := ⟨1699, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1699, 2048⟩, tR := ⟨7143, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7143, 8192⟩, tR := ⟨3745, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3745, 4096⟩, tR := ⟨7837, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7837, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S10G0 : SupportHGroupSpec :=
  { hLo := ⟨72727, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S10G0B0] }

def supCol3N8To9Strip10 : SupportStripSpec :=
  { rhoLo := ⟨27, 20⟩
    rhoHi := ⟨11, 8⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨884968203, 1000000000⟩
    bRhoHiHi := ⟨221242051, 250000000⟩
    bRhoLoHi := ⟨178408679, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S10G0] }

def supCol3N8To9S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31623, 50000⟩
    sWit := ⟨1727, 2500⟩
    tWit := ⟨1727, 2500⟩
    c := ⟨11, 4⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨500662377, 549755813888⟩)) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨389, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨389, 700⟩, tR := ⟨101, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨419, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨419, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨341, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨5797, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5797, 8192⟩, tR := ⟨3069, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3069, 4096⟩, tR := ⟨6479, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6479, 8192⟩, tR := ⟨1705, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1705, 2048⟩, tR := ⟨7161, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7161, 8192⟩, tR := ⟨3751, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3751, 4096⟩, tR := ⟨7843, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7843, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S11G0 : SupportHGroupSpec :=
  { hLo := ⟨17857, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S11G0B0] }

def supCol3N8To9Strip11 : SupportStripSpec :=
  { rhoLo := ⟨11, 8⟩
    rhoHi := ⟨7, 5⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨877973383, 1000000000⟩
    bRhoHiHi := ⟨109746673, 125000000⟩
    bRhoLoHi := ⟨221242051, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N8To9S11G0] }

def supCol3N8To9S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨65193, 100000⟩
    sWit := ⟨7027, 10000⟩
    tWit := ⟨7027, 10000⟩
    c := ⟨109, 40⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨998646639, 1099511627776⟩)) },
      { tL := ⟨553, 3200⟩, tR := ⟨543, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1394731455, 1099511627776⟩)) },
      { tL := ⟨543, 2560⟩, tR := ⟨1609, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨473331005, 274877906944⟩)) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨13, 35⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨13, 35⟩, tR := ⟨289, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨289, 700⟩, tR := ⟨159, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨159, 350⟩, tR := ⟨347, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨347, 700⟩, tR := ⟨94, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨94, 175⟩, tR := ⟨781, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨781, 1400⟩, tR := ⟨81, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 140⟩, tR := ⟨839, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨839, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨321, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨321, 512⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨3127, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3127, 4608⟩, tR := ⟨3311, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3311, 4608⟩, tR := ⟨1165, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1165, 1536⟩, tR := ⟨3679, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3679, 4608⟩, tR := ⟨3863, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3863, 4608⟩, tR := ⟨1349, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1349, 1536⟩, tR := ⟨4231, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4231, 4608⟩, tR := ⟨4415, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4415, 4608⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S12G0 : SupportHGroupSpec :=
  { hLo := ⟨2807, 4000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S12G0B0] }

def supCol3N8To9Strip12 : SupportStripSpec :=
  { rhoLo := ⟨7, 5⟩
    rhoHi := ⟨57, 40⟩
    R := ⟨16, 5⟩
    bRhoHiLo := ⟨435529049, 500000000⟩
    bRhoHiHi := ⟨871058099, 1000000000⟩
    bRhoLoHi := ⟨109746673, 125000000⟩
    sRhoLo := ⟨1577973, 500000⟩
    hGroups := [supCol3N8To9S12G0] }

def supCol3N8To9S13G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨67083, 100000⟩
    sWit := ⟨3451, 5000⟩
    tWit := ⟨3451, 5000⟩
    c := ⟨21, 8⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨862131215, 1099511627776⟩)) },
      { tL := ⟨553, 3200⟩, tR := ⟨543, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1196052203, 1099511627776⟩)) },
      { tL := ⟨543, 2560⟩, tR := ⟨1609, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨808508437, 549755813888⟩)) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2148763545, 1099511627776⟩)) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨2823634469, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨13, 35⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨13, 35⟩, tR := ⟨289, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨289, 700⟩, tR := ⟨159, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨159, 350⟩, tR := ⟨347, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨347, 700⟩, tR := ⟨94, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨94, 175⟩, tR := ⟨81, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨81, 140⟩, tR := ⟨839, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨839, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨5741, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5741, 8192⟩, tR := ⟨3045, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3045, 4096⟩, tR := ⟨6439, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6439, 8192⟩, tR := ⟨1697, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1697, 2048⟩, tR := ⟨7137, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7137, 8192⟩, tR := ⟨3743, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3743, 4096⟩, tR := ⟨7835, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S13G0 : SupportHGroupSpec :=
  { hLo := ⟨13793, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S13G0B0] }

def supCol3N8To9Strip13 : SupportStripSpec :=
  { rhoLo := ⟨57, 40⟩
    rhoHi := ⟨29, 20⟩
    R := ⟨16, 5⟩
    bRhoHiLo := ⟨864221507, 1000000000⟩
    bRhoHiHi := ⟨216055377, 250000000⟩
    bRhoLoHi := ⟨871058099, 1000000000⟩
    sRhoLo := ⟨791779, 250000⟩
    hGroups := [supCol3N8To9S13G0] }

def supCol3N8To9S14G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨70711, 100000⟩
    sWit := ⟨6657, 10000⟩
    tWit := ⟨6657, 10000⟩
    c := ⟨13, 5⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨838199349, 1099511627776⟩)) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1160921763, 1099511627776⟩)) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨786726239, 549755813888⟩)) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2103150173, 1099511627776⟩)) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨2787530031, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨5755, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5755, 8192⟩, tR := ⟨3051, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3051, 4096⟩, tR := ⟨6449, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6449, 8192⟩, tR := ⟨1699, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1699, 2048⟩, tR := ⟨7143, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7143, 8192⟩, tR := ⟨3745, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3745, 4096⟩, tR := ⟨7837, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7837, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S14G0 : SupportHGroupSpec :=
  { hLo := ⟨33333, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S14G0B0] }

def supCol3N8To9Strip14 : SupportStripSpec :=
  { rhoLo := ⟨29, 20⟩
    rhoHi := ⟨3, 2⟩
    R := ⟨16, 5⟩
    bRhoHiLo := ⟨850781059, 1000000000⟩
    bRhoHiHi := ⟨42539053, 50000000⟩
    bRhoLoHi := ⟨216055377, 250000000⟩
    sRhoLo := ⟨3178443, 1000000⟩
    hGroups := [supCol3N8To9S14G0] }

def supCol3N8To9S15G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨54773, 100000⟩
    sWit := ⟨8839, 10000⟩
    tWit := ⟨8839, 10000⟩
    c := ⟨13, 5⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨996371851, 1099511627776⟩)) },
      { tL := ⟨553, 3200⟩, tR := ⟨543, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1351203225, 1099511627776⟩)) },
      { tL := ⟨543, 2560⟩, tR := ⟨1609, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨907212979, 549755813888⟩)) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2417843663, 1099511627776⟩)) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨2907348655, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨8311, 22400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨8311, 22400⟩, tR := ⟨923, 2240⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨923, 2240⟩, tR := ⟨10149, 22400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨10149, 22400⟩, tR := ⟨2767, 5600⟩, smooth := some (.line, .exact) },
      { tL := ⟨2767, 5600⟩, tR := ⟨11987, 22400⟩, smooth := some (.line, .exact) },
      { tL := ⟨11987, 22400⟩, tR := ⟨6453, 11200⟩, smooth := some (.line, .exact) },
      { tL := ⟨6453, 11200⟩, tR := ⟨26731, 44800⟩, smooth := some (.line, .exact) },
      { tL := ⟨26731, 44800⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S15G0 : SupportHGroupSpec :=
  { hLo := ⟨5, 8⟩
    hHi := ⟨13, 16⟩
    subcells := [supCol3N8To9S15G0B0] }

def supCol3N8To9S15G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨58297, 200000⟩
    sWit := ⟨8083, 10000⟩
    tWit := ⟨8083, 10000⟩
    c := ⟨51, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨814075323, 549755813888⟩)) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2197838831, 1099511627776⟩)) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2934741079, 1099511627776⟩)) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨1437250377, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S15G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨58297, 200000⟩
    betaHi := ⟨174891, 400000⟩
    sWit := ⟨8607, 10000⟩
    tWit := ⟨8177, 10000⟩
    c := ⟨51, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨1123415001, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨12, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S15G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨174891, 400000⟩
    betaHi := ⟨58297, 100000⟩
    sWit := ⟨5713, 5000⟩
    tWit := ⟨3231, 5000⟩
    c := ⟨51, 20⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨2309, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2309, 51200⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨663, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 10240⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨4321, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4321, 51200⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨5327, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5327, 51200⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨6333, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6333, 51200⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨7339, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7339, 51200⟩, tR := ⟨3921, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3921, 25600⟩, tR := ⟨1669, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 10240⟩, tR := ⟨553, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨553, 3200⟩, tR := ⟨9351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9351, 51200⟩, tR := ⟨4927, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4927, 25600⟩, tR := ⟨10357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10357, 51200⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨11363, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11363, 51200⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨12369, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12369, 51200⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1609, 6400⟩, tR := ⟨535, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨535, 2048⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6939, 25600⟩, tR := ⟨14381, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14381, 51200⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3721, 12800⟩, tR := ⟨15387, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15387, 51200⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1589, 5120⟩, tR := ⟨16393, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16393, 51200⟩, tR := ⟨33, 100⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨491, 1400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨491, 1400⟩, tR := ⟨13, 35⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨13, 35⟩, tR := ⟨549, 1400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨549, 1400⟩, tR := ⟨289, 700⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨289, 700⟩, tR := ⟨607, 1400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨607, 1400⟩, tR := ⟨159, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨159, 350⟩, tR := ⟨19, 40⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 40⟩, tR := ⟨347, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 700⟩, tR := ⟨723, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨723, 1400⟩, tR := ⟨94, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨94, 175⟩, tR := ⟨781, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨781, 1400⟩, tR := ⟨81, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 140⟩, tR := ⟨839, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨839, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S15G1 : SupportHGroupSpec :=
  { hLo := ⟨13, 16⟩
    hHi := ⟨29, 32⟩
    subcells := [supCol3N8To9S15G1B0, supCol3N8To9S15G1B1, supCol3N8To9S15G1B2] }

def supCol3N8To9S15G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1691, 4000⟩
    sWit := ⟨6893, 10000⟩
    tWit := ⟨6893, 10000⟩
    c := ⟨51, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨1123415001, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S15G2 : SupportHGroupSpec :=
  { hLo := ⟨29, 32⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S15G2B0] }

def supCol3N8To9Strip15 : SupportStripSpec :=
  { rhoLo := ⟨3, 2⟩
    rhoHi := ⟨8, 5⟩
    R := ⟨17, 5⟩
    bRhoHiLo := ⟨644381, 781250⟩
    bRhoHiHi := ⟨824807681, 1000000000⟩
    bRhoLoHi := ⟨42539053, 50000000⟩
    sRhoLo := ⟨1600781, 500000⟩
    hGroups := [supCol3N8To9S15G0, supCol3N8To9S15G1, supCol3N8To9S15G2] }

def supCol3N8To9S16G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8087, 10000⟩
    sWit := ⟨1581, 2500⟩
    tWit := ⟨1581, 2500⟩
    c := ⟨49, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨3875696261, 1099511627776⟩)) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨34037, 89600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨34037, 89600⟩, tR := ⟨3761, 8960⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨3761, 8960⟩, tR := ⟨41183, 89600⟩, smooth := some (.line, .exact) },
      { tL := ⟨41183, 89600⟩, tR := ⟨11189, 22400⟩, smooth := some (.line, .exact) },
      { tL := ⟨11189, 22400⟩, tR := ⟨48329, 89600⟩, smooth := some (.line, .exact) },
      { tL := ⟨48329, 89600⟩, tR := ⟨25951, 44800⟩, smooth := some (.line, .exact) },
      { tL := ⟨25951, 44800⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨319, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨319, 512⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨6319, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6319, 9216⟩, tR := ⟨835, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨835, 1152⟩, tR := ⟨2347, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2347, 3072⟩, tR := ⟨3701, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3701, 4608⟩, tR := ⟨7763, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7763, 9216⟩, tR := ⟨677, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨677, 768⟩, tR := ⟨8485, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8485, 9216⟩, tR := ⟨4423, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4423, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S16G0 : SupportHGroupSpec :=
  { hLo := ⟨58823, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S16G0B0] }

def supCol3N8To9Strip16 : SupportStripSpec :=
  { rhoLo := ⟨8, 5⟩
    rhoHi := ⟨17, 10⟩
    R := ⟨18, 5⟩
    bRhoHiLo := ⟨4, 5⟩
    bRhoHiHi := ⟨4, 5⟩
    bRhoLoHi := ⟨824807681, 1000000000⟩
    sRhoLo := ⟨649923, 200000⟩
    hGroups := [supCol3N8To9S16G0] }

def supCol3N8To9S17G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨64817, 100000⟩
    sWit := ⟨1737, 2000⟩
    tWit := ⟨1737, 2000⟩
    c := ⟨12, 5⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨2941, 7680⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2941, 7680⟩, tR := ⟨8177, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8177, 19200⟩, tR := ⟨6001, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6001, 12800⟩, tR := ⟨4913, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4913, 9600⟩, tR := ⟨21301, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨21301, 38400⟩, tR := ⟨153, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨153, 256⟩, tR := ⟨307, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨307, 512⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S17G0 : SupportHGroupSpec :=
  { hLo := ⟨2717, 5000⟩
    hHi := ⟨7717, 10000⟩
    subcells := [supCol3N8To9S17G0B0] }

def supCol3N8To9S17G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨63599, 200000⟩
    sWit := ⟨7761, 10000⟩
    tWit := ⟨7761, 10000⟩
    c := ⟨93, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨1547, 3840⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1547, 3840⟩, tR := ⟨4279, 9600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4279, 9600⟩, tR := ⟨3127, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3127, 6400⟩, tR := ⟨2551, 4800⟩, smooth := some (.line, .exact) },
      { tL := ⟨2551, 4800⟩, tR := ⟨11027, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨11027, 19200⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨2117, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2117, 3072⟩, tR := ⟨559, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨559, 768⟩, tR := ⟨785, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨785, 1024⟩, tR := ⟨1237, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1237, 1536⟩, tR := ⟨2593, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2593, 3072⟩, tR := ⟨113, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨113, 128⟩, tR := ⟨2831, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2831, 3072⟩, tR := ⟨1475, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1475, 1536⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S17G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨63599, 200000⟩
    betaHi := ⟨63599, 100000⟩
    sWit := ⟨7761, 10000⟩
    tWit := ⟨7761, 10000⟩
    c := ⟨93, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨3307, 8960⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨3307, 8960⟩, tR := ⟨1739, 4480⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1739, 4480⟩, tR := ⟨3649, 8960⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨3649, 8960⟩, tR := ⟨191, 448⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 448⟩, tR := ⟨3991, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨3991, 8960⟩, tR := ⟨2081, 4480⟩, smooth := some (.line, .exact) },
      { tL := ⟨2081, 4480⟩, tR := ⟨619, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1280⟩, tR := ⟨563, 1120⟩, smooth := some (.line, .exact) },
      { tL := ⟨563, 1120⟩, tR := ⟨935, 1792⟩, smooth := some (.line, .exact) },
      { tL := ⟨935, 1792⟩, tR := ⟨2423, 4480⟩, smooth := some (.line, .exact) },
      { tL := ⟨2423, 4480⟩, tR := ⟨5017, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5017, 8960⟩, tR := ⟨1297, 2240⟩, smooth := some (.line, .exact) },
      { tL := ⟨1297, 2240⟩, tR := ⟨5359, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5359, 8960⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨649, 1024⟩, smooth := some (.line, .upper) },
      { tL := ⟨649, 1024⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨2117, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2117, 3072⟩, tR := ⟨559, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨559, 768⟩, tR := ⟨785, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨785, 1024⟩, tR := ⟨1237, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1237, 1536⟩, tR := ⟨1689, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1689, 2048⟩, tR := ⟨2593, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2593, 3072⟩, tR := ⟨5305, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5305, 6144⟩, tR := ⟨113, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨113, 128⟩, tR := ⟨5543, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5543, 6144⟩, tR := ⟨2831, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2831, 3072⟩, tR := ⟨1927, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1927, 2048⟩, tR := ⟨1475, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1475, 1536⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S17G1 : SupportHGroupSpec :=
  { hLo := ⟨7717, 10000⟩
    hHi := ⟨17717, 20000⟩
    subcells := [supCol3N8To9S17G1B0, supCol3N8To9S17G1B1] }

def supCol3N8To9S17G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨23199, 50000⟩
    sWit := ⟨404, 625⟩
    tWit := ⟨404, 625⟩
    c := ⟨47, 20⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨3807, 10240⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨3807, 10240⟩, tR := ⟨403, 1024⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨403, 1024⟩, tR := ⟨4253, 10240⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4253, 10240⟩, tR := ⟨1119, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1119, 2560⟩, tR := ⟨2461, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2461, 5120⟩, tR := ⟨671, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨671, 1280⟩, tR := ⟨2907, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2907, 5120⟩, tR := ⟨6037, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6037, 10240⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨6287, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6287, 9216⟩, tR := ⟨1663, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2304⟩, tR := ⟨2339, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2339, 3072⟩, tR := ⟨3691, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3691, 4608⟩, tR := ⟨7747, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7747, 9216⟩, tR := ⟨169, 192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 192⟩, tR := ⟨8477, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8477, 9216⟩, tR := ⟨4421, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4421, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N8To9S17G2 : SupportHGroupSpec :=
  { hLo := ⟨17717, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N8To9S17G2B0] }

def supCol3N8To9Strip17 : SupportStripSpec :=
  { rhoLo := ⟨17, 10⟩
    rhoHi := ⟨7361, 4000⟩
    R := ⟨19, 5⟩
    bRhoHiLo := ⟨767070903, 1000000000⟩
    bRhoHiHi := ⟨95883863, 125000000⟩
    bRhoLoHi := ⟨4, 5⟩
    sRhoLo := ⟨33, 10⟩
    hGroups := [supCol3N8To9S17G0, supCol3N8To9S17G1, supCol3N8To9S17G2] }

def supCol3N8To9Cover : SupportCoverSpec :=
  { ns := [8, 9]
    rhoStart := ⟨237, 200⟩
    rhoEnd := ⟨7361, 4000⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supCol3N8To9Strip00, supCol3N8To9Strip01, supCol3N8To9Strip02, supCol3N8To9Strip03, supCol3N8To9Strip04, supCol3N8To9Strip05, supCol3N8To9Strip06, supCol3N8To9Strip07, supCol3N8To9Strip08, supCol3N8To9Strip09, supCol3N8To9Strip10, supCol3N8To9Strip11, supCol3N8To9Strip12, supCol3N8To9Strip13, supCol3N8To9Strip14, supCol3N8To9Strip15, supCol3N8To9Strip16, supCol3N8To9Strip17] }

end BerryEsseen
