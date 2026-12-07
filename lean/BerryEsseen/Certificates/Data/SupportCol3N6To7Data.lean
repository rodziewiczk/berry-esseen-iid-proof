module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N6To7S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30491, 100000⟩
    sWit := ⟨9131, 10000⟩
    tWit := ⟨9131, 10000⟩
    c := ⟨119, 40⟩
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
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6566494913, 274877906944⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨5391, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5391, 7168⟩, tR := ⟨2843, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2843, 3584⟩, tR := ⟨5981, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5981, 7168⟩, tR := ⟨1569, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1569, 1792⟩, tR := ⟨6571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6571, 7168⟩, tR := ⟨3433, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3433, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G0 : SupportHGroupSpec :=
  { hLo := ⟨84321, 100000⟩
    hHi := ⟨184321, 200000⟩
    subcells := [supCol3N6To7S00G0B0] }

def supCol3N6To7S00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3409, 20000⟩
    sWit := ⟨2307, 2500⟩
    tWit := ⟨2307, 2500⟩
    c := ⟨119, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6566494913, 274877906944⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨689, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨689, 1024⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨385, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨385, 512⟩, tR := ⟨203, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨203, 256⟩, tR := ⟨427, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨427, 512⟩, tR := ⟨7, 8⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7, 8⟩, tR := ⟨469, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨469, 512⟩, tR := ⟨245, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨245, 256⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨3409, 20000⟩
    betaHi := ⟨10227, 40000⟩
    sWit := ⟨9869, 10000⟩
    tWit := ⟨921, 1000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨407, 700⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26363826195, 1099511627776⟩)), .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨10227, 40000⟩
    betaHi := ⟨23863, 80000⟩
    sWit := ⟨2377, 2000⟩
    tWit := ⟨809, 1000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨23863, 80000⟩
    betaHi := ⟨10227, 32000⟩
    sWit := ⟨6509, 5000⟩
    tWit := ⟨7543, 10000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨10227, 32000⟩
    betaHi := ⟨105679, 320000⟩
    sWit := ⟨681, 500⟩
    tWit := ⟨909, 1250⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨105679, 320000⟩
    betaHi := ⟨3409, 10000⟩
    sWit := ⟨13863, 10000⟩
    tWit := ⟨3579, 5000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨1497, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1497, 20480⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨1711, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1711, 20480⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨385, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨385, 4096⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨115, 512⟩, tR := ⟨4707, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4707, 20480⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨4921, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4921, 20480⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨1027, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1027, 4096⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨5349, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5349, 20480⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨5563, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5563, 20480⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨5777, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5777, 20480⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨5991, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5991, 20480⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨1241, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1241, 4096⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨6419, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6419, 20480⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨2203, 5600⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨2203, 5600⟩, tR := ⟨223, 560⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨223, 560⟩, tR := ⟨2257, 5600⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨2257, 5600⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨25663, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25663, 28672⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨26205, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26205, 28672⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3821, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3821, 4096⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨27289, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27289, 28672⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G1 : SupportHGroupSpec :=
  { hLo := ⟨184321, 200000⟩
    hHi := ⟨752963, 800000⟩
    subcells := [supCol3N6To7S00G1B0, supCol3N6To7S00G1B1, supCol3N6To7S00G1B2, supCol3N6To7S00G1B3, supCol3N6To7S00G1B4, supCol3N6To7S00G1B5] }

def supCol3N6To7S00G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨4223, 25000⟩
    sWit := ⟨4541, 5000⟩
    tWit := ⟨4541, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6566494913, 274877906944⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨5391, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5391, 7168⟩, tR := ⟨2843, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2843, 3584⟩, tR := ⟨5981, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5981, 7168⟩, tR := ⟨1569, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1569, 1792⟩, tR := ⟨6571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6571, 7168⟩, tR := ⟨3433, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3433, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨4223, 25000⟩
    betaHi := ⟨12669, 50000⟩
    sWit := ⟨1923, 2000⟩
    tWit := ⟨9123, 10000⟩
    c := ⟨59, 20⟩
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
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2698210015, 137438953472⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨693, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨12669, 50000⟩
    betaHi := ⟨29561, 100000⟩
    sWit := ⟨5777, 5000⟩
    tWit := ⟨2007, 2500⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨29561, 100000⟩
    betaHi := ⟨12669, 40000⟩
    sWit := ⟨12639, 10000⟩
    tWit := ⟨1873, 2500⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨12669, 40000⟩
    betaHi := ⟨257603, 800000⟩
    sWit := ⟨166, 125⟩
    tWit := ⟨3603, 5000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨419, 1120⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨419, 1120⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2B5 : SupportSubcellSpec :=
  { betaLo := ⟨257603, 800000⟩
    betaHi := ⟨130913, 400000⟩
    sWit := ⟨2679, 2000⟩
    tWit := ⟨143, 200⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨1497, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1497, 20480⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨1711, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1711, 20480⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨385, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨385, 4096⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨2139, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2139, 20480⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨813, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨813, 4096⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨4279, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4279, 20480⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨4493, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4493, 20480⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨4707, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4707, 20480⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨4921, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4921, 20480⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨1027, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1027, 4096⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨5349, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5349, 20480⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨5563, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5563, 20480⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨5777, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5777, 20480⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨5991, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5991, 20480⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨1241, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1241, 4096⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨6419, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6419, 20480⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨419, 1120⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨419, 1120⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨307, 800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨307, 800⟩, tR := ⟨173, 448⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨173, 448⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨223, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨223, 560⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨25121, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25121, 28672⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨25663, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25663, 28672⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨26205, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26205, 28672⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3821, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3821, 4096⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨27289, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27289, 28672⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨27831, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27831, 28672⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2B6 : SupportSubcellSpec :=
  { betaLo := ⟨130913, 400000⟩
    betaHi := ⟨4223, 12500⟩
    sWit := ⟨13447, 10000⟩
    tWit := ⟨3557, 5000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨1497, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1497, 20480⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨1711, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1711, 20480⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨385, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨385, 4096⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨813, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨813, 4096⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨4279, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4279, 20480⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨4493, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4493, 20480⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨4707, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4707, 20480⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨4921, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4921, 20480⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨1027, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1027, 4096⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨5349, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5349, 20480⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨5563, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5563, 20480⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨5777, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5777, 20480⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨5991, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5991, 20480⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨1241, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1241, 4096⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨6419, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6419, 20480⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨419, 1120⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨419, 1120⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨307, 800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨307, 800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨223, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨223, 560⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨25121, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25121, 28672⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨25663, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25663, 28672⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨26205, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26205, 28672⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3821, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3821, 4096⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨27289, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27289, 28672⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨27831, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27831, 28672⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G2 : SupportHGroupSpec :=
  { hLo := ⟨752963, 800000⟩
    hHi := ⟨304321, 320000⟩
    subcells := [supCol3N6To7S00G2B0, supCol3N6To7S00G2B1, supCol3N6To7S00G2B2, supCol3N6To7S00G2B3, supCol3N6To7S00G2B4, supCol3N6To7S00G2B5, supCol3N6To7S00G2B6] }

def supCol3N6To7S00G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30919, 100000⟩
    sWit := ⟨2139, 2500⟩
    tWit := ⟨2139, 2500⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G3 : SupportHGroupSpec :=
  { hLo := ⟨304321, 320000⟩
    hHi := ⟨384321, 400000⟩
    subcells := [supCol3N6To7S00G3B0] }

def supCol3N6To7S00G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6931, 25000⟩
    sWit := ⟨8133, 10000⟩
    tWit := ⟨8133, 10000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S00G4 : SupportHGroupSpec :=
  { hLo := ⟨384321, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S00G4B0] }

def supCol3N6To7Strip00 : SupportStripSpec :=
  { rhoLo := ⟨237, 200⟩
    rhoHi := ⟨759, 640⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨940527887, 1000000000⟩
    bRhoHiHi := ⟨58782993, 62500000⟩
    bRhoLoHi := ⟨235203861, 250000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N6To7S00G0, supCol3N6To7S00G1, supCol3N6To7S00G2, supCol3N6To7S00G3, supCol3N6To7S00G4] }

def supCol3N6To7S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30567, 100000⟩
    sWit := ⟨1141, 1250⟩
    tWit := ⟨1141, 1250⟩
    c := ⟨119, 40⟩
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
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6566494913, 274877906944⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨5391, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5391, 7168⟩, tR := ⟨2843, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2843, 3584⟩, tR := ⟨5981, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5981, 7168⟩, tR := ⟨1569, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1569, 1792⟩, tR := ⟨6571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6571, 7168⟩, tR := ⟨3433, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3433, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G0 : SupportHGroupSpec :=
  { hLo := ⟨42127, 50000⟩
    hHi := ⟨92127, 100000⟩
    subcells := [supCol3N6To7S01G0B0] }

def supCol3N6To7S01G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1367, 8000⟩
    sWit := ⟨369, 400⟩
    tWit := ⟨369, 400⟩
    c := ⟨119, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6566494913, 274877906944⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨689, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨689, 1024⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨385, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨385, 512⟩, tR := ⟨203, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨203, 256⟩, tR := ⟨427, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨427, 512⟩, tR := ⟨7, 8⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7, 8⟩, tR := ⟨469, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨469, 512⟩, tR := ⟨245, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨245, 256⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨1367, 8000⟩
    betaHi := ⟨4101, 16000⟩
    sWit := ⟨1233, 1250⟩
    tWit := ⟨1151, 1250⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨407, 700⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26612929259, 1099511627776⟩)), .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨4101, 16000⟩
    betaHi := ⟨9569, 32000⟩
    sWit := ⟨743, 625⟩
    tWit := ⟨4043, 5000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨9569, 32000⟩
    betaHi := ⟨4101, 12800⟩
    sWit := ⟨521, 400⟩
    tWit := ⟨7537, 10000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨4101, 12800⟩
    betaHi := ⟨1367, 4000⟩
    sWit := ⟨1687, 1250⟩
    tWit := ⟨3653, 5000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨1497, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1497, 20480⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨341, 1280⟩, tR := ⟨5563, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5563, 20480⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨5777, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5777, 20480⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨5991, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5991, 20480⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨1241, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1241, 4096⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨6419, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6419, 20480⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨307, 800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨307, 800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G1 : SupportHGroupSpec :=
  { hLo := ⟨92127, 100000⟩
    hHi := ⟨376381, 400000⟩
    subcells := [supCol3N6To7S01G1B0, supCol3N6To7S01G1B1, supCol3N6To7S01G1B2, supCol3N6To7S01G1B3, supCol3N6To7S01G1B4] }

def supCol3N6To7S01G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨16927, 100000⟩
    sWit := ⟨8931, 10000⟩
    tWit := ⟨8931, 10000⟩
    c := ⟨59, 20⟩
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
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2698210015, 137438953472⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨693, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨16927, 100000⟩
    betaHi := ⟨50781, 200000⟩
    sWit := ⟨4689, 5000⟩
    tWit := ⟨9023, 10000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨407, 700⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26612929259, 1099511627776⟩)), .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨50781, 200000⟩
    betaHi := ⟨118489, 400000⟩
    sWit := ⟨1409, 1250⟩
    tWit := ⟨397, 500⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨118489, 400000⟩
    betaHi := ⟨50781, 160000⟩
    sWit := ⟨12331, 10000⟩
    tWit := ⟨7409, 10000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨1497, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1497, 20480⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨1711, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1711, 20480⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨385, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨385, 4096⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨2139, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2139, 20480⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨3851, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3851, 20480⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨813, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨813, 4096⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨4279, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4279, 20480⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨4493, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4493, 20480⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨4707, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4707, 20480⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨4921, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4921, 20480⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨1027, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1027, 4096⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨5349, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5349, 20480⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨5563, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5563, 20480⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨5777, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5777, 20480⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨5991, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5991, 20480⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨1241, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1241, 4096⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨6419, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6419, 20480⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨223, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨223, 560⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨25121, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25121, 28672⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨25663, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25663, 28672⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨26205, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26205, 28672⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3821, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3821, 4096⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨27289, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27289, 28672⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨27831, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27831, 28672⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨50781, 160000⟩
    betaHi := ⟨16927, 50000⟩
    sWit := ⟨12767, 10000⟩
    tWit := ⟨1437, 2000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨427, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨427, 20480⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨641, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨641, 20480⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨171, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 4096⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨1069, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1069, 20480⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨1283, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1283, 20480⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨1497, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1497, 20480⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨1711, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1711, 20480⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨385, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨385, 4096⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨2407, 10240⟩, tR := ⟨4921, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4921, 20480⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨1027, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1027, 4096⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨5349, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5349, 20480⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨5563, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5563, 20480⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨5777, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5777, 20480⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨5991, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5991, 20480⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨1241, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1241, 4096⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨6419, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6419, 20480⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6847, 20480⟩, tR := ⟨13801, 40960⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13801, 40960⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1987, 5600⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1987, 5600⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨223, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨223, 560⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16079, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16079, 25600⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨729, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨729, 1024⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨10799, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10799, 14336⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨11341, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11341, 14336⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨11883, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11883, 14336⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1775, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1775, 2048⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨25663, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨25663, 28672⟩, tR := ⟨12967, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12967, 14336⟩, tR := ⟨26205, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26205, 28672⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3821, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3821, 4096⟩, tR := ⟨13509, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13509, 14336⟩, tR := ⟨27289, 28672⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27289, 28672⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨14051, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14051, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G2 : SupportHGroupSpec :=
  { hLo := ⟨376381, 400000⟩
    hHi := ⟨192127, 200000⟩
    subcells := [supCol3N6To7S01G2B0, supCol3N6To7S01G2B1, supCol3N6To7S01G2B2, supCol3N6To7S01G2B3, supCol3N6To7S01G2B4] }

def supCol3N6To7S01G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨13891, 50000⟩
    sWit := ⟨4063, 5000⟩
    tWit := ⟨4063, 5000⟩
    c := ⟨23, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S01G3 : SupportHGroupSpec :=
  { hLo := ⟨192127, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S01G3B0] }

def supCol3N6To7Strip01 : SupportStripSpec :=
  { rhoLo := ⟨759, 640⟩
    rhoHi := ⟨1899, 1600⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨940240453, 1000000000⟩
    bRhoHiHi := ⟨470120227, 500000000⟩
    bRhoLoHi := ⟨58782993, 62500000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N6To7S01G0, supCol3N6To7S01G1, supCol3N6To7S01G2, supCol3N6To7S01G3] }

def supCol3N6To7S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨21723, 50000⟩
    sWit := ⟨3883, 5000⟩
    tWit := ⟨3883, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2119, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2119, 102400⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨12, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨673, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨673, 1024⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨2641, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2641, 3584⟩, tR := ⟨2713, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2713, 3584⟩, tR := ⟨2785, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2785, 3584⟩, tR := ⟨2857, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2857, 3584⟩, tR := ⟨2929, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2929, 3584⟩, tR := ⟨3001, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3001, 3584⟩, tR := ⟨439, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨439, 512⟩, tR := ⟨3145, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3145, 3584⟩, tR := ⟨3217, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3217, 3584⟩, tR := ⟨3289, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3289, 3584⟩, tR := ⟨3361, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 3584⟩, tR := ⟨3433, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3433, 3584⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S02G0 : SupportHGroupSpec :=
  { hLo := ⟨84121, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S02G0B0] }

def supCol3N6To7Strip02 : SupportStripSpec :=
  { rhoLo := ⟨1899, 1600⟩
    rhoHi := ⟨951, 800⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨939665951, 1000000000⟩
    bRhoHiHi := ⟨29364561, 31250000⟩
    bRhoLoHi := ⟨470120227, 500000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N6To7S02G0] }

def supCol3N6To7S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1939, 6250⟩
    sWit := ⟨2277, 2500⟩
    tWit := ⟨2277, 2500⟩
    c := ⟨59, 20⟩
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
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2698210015, 137438953472⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨695, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨695, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G0 : SupportHGroupSpec :=
  { hLo := ⟨83857, 100000⟩
    hHi := ⟨183857, 200000⟩
    subcells := [supCol3N6To7S03G0B0] }

def supCol3N6To7S03G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨17343, 100000⟩
    sWit := ⟨9203, 10000⟩
    tWit := ⟨9203, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2698210015, 137438953472⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨17343, 100000⟩
    betaHi := ⟨52029, 200000⟩
    sWit := ⟨4919, 5000⟩
    tWit := ⟨9199, 10000⟩
    c := ⟨117, 40⟩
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
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨12041973723, 549755813888⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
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

def supCol3N6To7S03G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨52029, 200000⟩
    betaHi := ⟨121401, 400000⟩
    sWit := ⟨2381, 2000⟩
    tWit := ⟨8059, 10000⟩
    c := ⟨117, 40⟩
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
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨14, 25⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨9623423945, 549755813888⟩)), .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨121401, 400000⟩
    betaHi := ⟨52029, 160000⟩
    sWit := ⟨1307, 1000⟩
    tWit := ⟨3751, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨13, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨52029, 160000⟩
    betaHi := ⟨537633, 1600000⟩
    sWit := ⟨1369, 1000⟩
    tWit := ⟨3613, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨7, 20⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨7, 20⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨537633, 1600000⟩
    betaHi := ⟨17343, 50000⟩
    sWit := ⟨13941, 10000⟩
    tWit := ⟨711, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2119, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2119, 102400⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨33259, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨33259, 102400⟩, tR := ⟨16889, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16889, 51200⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨37, 100⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨37, 100⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨12, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨679, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨679, 1024⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨717, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨717, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨14039, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14039, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G1 : SupportHGroupSpec :=
  { hLo := ⟨183857, 200000⟩
    hHi := ⟨751571, 800000⟩
    subcells := [supCol3N6To7S03G1B0, supCol3N6To7S03G1B1, supCol3N6To7S03G1B2, supCol3N6To7S03G1B3, supCol3N6To7S03G1B4, supCol3N6To7S03G1B5] }

def supCol3N6To7S03G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6853, 40000⟩
    sWit := ⟨4527, 5000⟩
    tWit := ⟨4527, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2698210015, 137438953472⟩)), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨695, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨695, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨6853, 40000⟩
    betaHi := ⟨20559, 80000⟩
    sWit := ⟨9571, 10000⟩
    tWit := ⟨1823, 2000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨19, 35⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨407, 700⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨28132145343, 1099511627776⟩)), .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨20559, 80000⟩
    betaHi := ⟨47971, 160000⟩
    sWit := ⟨2887, 2500⟩
    tWit := ⟨8003, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨47971, 160000⟩
    betaHi := ⟨20559, 64000⟩
    sWit := ⟨6329, 5000⟩
    tWit := ⟨7459, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨20559, 64000⟩
    betaHi := ⟨6853, 20000⟩
    sWit := ⟨13117, 10000⟩
    tWit := ⟨723, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2119, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2119, 102400⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨3157, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3157, 102400⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨839, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨839, 20480⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨5233, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5233, 102400⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1637, 5120⟩, tR := ⟨33259, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨33259, 102400⟩, tR := ⟨16889, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16889, 51200⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨7, 20⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨7, 20⟩, tR := ⟨71, 200⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨71, 200⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨37, 100⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨37, 100⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨12, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨679, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨679, 1024⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨717, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨717, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨14039, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14039, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G2 : SupportHGroupSpec :=
  { hLo := ⟨751571, 800000⟩
    hHi := ⟨303857, 320000⟩
    subcells := [supCol3N6To7S03G2B0, supCol3N6To7S03G2B1, supCol3N6To7S03G2B2, supCol3N6To7S03G2B3, supCol3N6To7S03G2B4] }

def supCol3N6To7S03G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31361, 100000⟩
    sWit := ⟨8521, 10000⟩
    tWit := ⟨8521, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨13, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G3 : SupportHGroupSpec :=
  { hLo := ⟨303857, 320000⟩
    hHi := ⟨383857, 400000⟩
    subcells := [supCol3N6To7S03G3B0] }

def supCol3N6To7S03G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28123, 100000⟩
    sWit := ⟨4043, 5000⟩
    tWit := ⟨4043, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S03G4 : SupportHGroupSpec :=
  { hLo := ⟨383857, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S03G4B0] }

def supCol3N6To7Strip03 : SupportStripSpec :=
  { rhoLo := ⟨951, 800⟩
    rhoHi := ⟨477, 400⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨469259203, 500000000⟩
    bRhoHiHi := ⟨938518407, 1000000000⟩
    bRhoLoHi := ⟨29364561, 31250000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N6To7S03G0, supCol3N6To7S03G1, supCol3N6To7S03G2, supCol3N6To7S03G3, supCol3N6To7S03G4] }

def supCol3N6To7S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨44301, 100000⟩
    sWit := ⟨7707, 10000⟩
    tWit := ⟨7707, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2119, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2119, 102400⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨33259, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨33259, 102400⟩, tR := ⟨16889, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16889, 51200⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨12, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨14039, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14039, 14336⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S04G0 : SupportHGroupSpec :=
  { hLo := ⟨41797, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S04G0B0] }

def supCol3N6To7Strip04 : SupportStripSpec :=
  { rhoLo := ⟨477, 400⟩
    rhoHi := ⟨957, 800⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨937372807, 1000000000⟩
    bRhoHiHi := ⟨117171601, 125000000⟩
    bRhoLoHi := ⟨938518407, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N6To7S04G0] }

def supCol3N6To7S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨22361, 50000⟩
    sWit := ⟨7677, 10000⟩
    tWit := ⟨7677, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S05G0 : SupportHGroupSpec :=
  { hLo := ⟨83333, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S05G0B0] }

def supCol3N6To7Strip05 : SupportStripSpec :=
  { rhoLo := ⟨957, 800⟩
    rhoHi := ⟨6, 5⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨936229149, 1000000000⟩
    bRhoHiHi := ⟨18724583, 20000000⟩
    bRhoLoHi := ⟨117171601, 125000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N6To7S05G0] }

def supCol3N6To7S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9083, 20000⟩
    sWit := ⟨4027, 5000⟩
    tWit := ⟨4027, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2119, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2119, 102400⟩, tR := ⟨1319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1319, 51200⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨2357, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2357, 51200⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨679, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨679, 10240⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨4433, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4433, 51200⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨5471, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5471, 51200⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨6509, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6509, 51200⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨7547, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7547, 51200⟩, tR := ⟨4033, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4033, 25600⟩, tR := ⟨1717, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 10240⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨9623, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9623, 51200⟩, tR := ⟨5071, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5071, 25600⟩, tR := ⟨10661, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10661, 51200⟩, tR := ⟨559, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 2560⟩, tR := ⟨11699, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11699, 51200⟩, tR := ⟨6109, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6109, 25600⟩, tR := ⟨12737, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12737, 51200⟩, tR := ⟨1657, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1657, 6400⟩, tR := ⟨551, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 2048⟩, tR := ⟨7147, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7147, 25600⟩, tR := ⟨14813, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14813, 51200⟩, tR := ⟨3833, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3833, 12800⟩, tR := ⟨15851, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨15851, 51200⟩, tR := ⟨1637, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1637, 5120⟩, tR := ⟨33259, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨33259, 102400⟩, tR := ⟨16889, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16889, 51200⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 25⟩, tR := ⟨19, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19, 50⟩, tR := ⟨2, 5⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2, 5⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨12, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨51, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 100⟩, tR := ⟨13, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 25⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨57, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 100⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨61, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨61, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨319, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨319, 512⟩, tR := ⟨5, 8⟩, smooth := some (.line, .upper) },
      { tL := ⟨5, 8⟩, tR := ⟨321, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨321, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨12175, 18432⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12175, 18432⟩, tR := ⟨6271, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6271, 9216⟩, tR := ⟨4303, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4303, 6144⟩, tR := ⟨3319, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3319, 4608⟩, tR := ⟨13643, 18432⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13643, 18432⟩, tR := ⟨2335, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2335, 3072⟩, tR := ⟨14377, 18432⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14377, 18432⟩, tR := ⟨1843, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1843, 2304⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨7739, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7739, 9216⟩, tR := ⟨15845, 18432⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15845, 18432⟩, tR := ⟨1351, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1351, 1536⟩, tR := ⟨16579, 18432⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16579, 18432⟩, tR := ⟨8473, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8473, 9216⟩, tR := ⟨5771, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5771, 6144⟩, tR := ⟨1105, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1105, 1152⟩, tR := ⟨18047, 18432⟩, smooth := some (.curve, .upper) },
      { tL := ⟨18047, 18432⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S06G0 : SupportHGroupSpec :=
  { hLo := ⟨82901, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S06G0B0] }

def supCol3N6To7Strip06 : SupportStripSpec :=
  { rhoLo := ⟨6, 5⟩
    rhoHi := ⟨193, 160⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨467163681, 500000000⟩
    bRhoHiHi := ⟨934327363, 1000000000⟩
    bRhoLoHi := ⟨18724583, 20000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S06G0] }

def supCol3N6To7S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨23049, 50000⟩
    sWit := ⟨4007, 5000⟩
    tWit := ⟨4007, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6633, 20480⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6847, 20480⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S07G0 : SupportHGroupSpec :=
  { hLo := ⟨41237, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S07G0B0] }

def supCol3N6To7Strip07 : SupportStripSpec :=
  { rhoLo := ⟨193, 160⟩
    rhoHi := ⟨97, 80⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨233107737, 250000000⟩
    bRhoHiHi := ⟨932430949, 1000000000⟩
    bRhoLoHi := ⟨934327363, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S07G0] }

def supCol3N6To7S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨46771, 100000⟩
    sWit := ⟨3987, 5000⟩
    tWit := ⟨3987, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨11103, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11103, 16384⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨13209, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13209, 16384⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨13911, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13911, 16384⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨14613, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14613, 16384⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨15315, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15315, 16384⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S08G0 : SupportHGroupSpec :=
  { hLo := ⟨82051, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S08G0B0] }

def supCol3N6To7Strip08 : SupportStripSpec :=
  { rhoLo := ⟨97, 80⟩
    rhoHi := ⟨39, 32⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨930539897, 1000000000⟩
    bRhoHiHi := ⟨465269949, 500000000⟩
    bRhoLoHi := ⟨932430949, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S08G0] }

def supCol3N6To7S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9487, 20000⟩
    sWit := ⟨3967, 5000⟩
    tWit := ⟨3967, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S09G0 : SupportHGroupSpec :=
  { hLo := ⟨2551, 3125⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S09G0B0] }

def supCol3N6To7Strip09 : SupportStripSpec :=
  { rhoLo := ⟨39, 32⟩
    rhoHi := ⟨49, 40⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨464327097, 500000000⟩
    bRhoHiHi := ⟨185730839, 200000000⟩
    bRhoLoHi := ⟨465269949, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S09G0] }

def supCol3N6To7S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨24367, 50000⟩
    sWit := ⟨1571, 2000⟩
    tWit := ⟨1571, 2000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨6847, 20480⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6847, 20480⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨4115, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4115, 6144⟩, tR := ⟨2117, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2117, 3072⟩, tR := ⟨1451, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1451, 2048⟩, tR := ⟨559, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨559, 768⟩, tR := ⟨4591, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4591, 6144⟩, tR := ⟨785, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨785, 1024⟩, tR := ⟨4829, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4829, 6144⟩, tR := ⟨1237, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1237, 1536⟩, tR := ⟨1689, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1689, 2048⟩, tR := ⟨2593, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2593, 3072⟩, tR := ⟨5305, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5305, 6144⟩, tR := ⟨113, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨113, 128⟩, tR := ⟨5543, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5543, 6144⟩, tR := ⟨2831, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2831, 3072⟩, tR := ⟨1927, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1927, 2048⟩, tR := ⟨1475, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1475, 1536⟩, tR := ⟨6019, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6019, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S10G0 : SupportHGroupSpec :=
  { hLo := ⟨10101, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S10G0B0] }

def supCol3N6To7Strip10 : SupportStripSpec :=
  { rhoLo := ⟨49, 40⟩
    rhoHi := ⟨99, 80⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨462449391, 500000000⟩
    bRhoHiHi := ⟨924898783, 1000000000⟩
    bRhoLoHi := ⟨185730839, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S10G0] }

def supCol3N6To7S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1, 2⟩
    sWit := ⟨3889, 5000⟩
    tWit := ⟨3889, 5000⟩
    c := ⟨113, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S11G0 : SupportHGroupSpec :=
  { hLo := ⟨4, 5⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S11G0B0] }

def supCol3N6To7Strip11 : SupportStripSpec :=
  { rhoLo := ⟨99, 80⟩
    rhoHi := ⟨5, 4⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨921164609, 1000000000⟩
    bRhoHiHi := ⟨92116461, 100000000⟩
    bRhoLoHi := ⟨924898783, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S11G0] }

def supCol3N6To7S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨10247, 20000⟩
    sWit := ⟨7701, 10000⟩
    tWit := ⟨7701, 10000⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8093, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8093, 12800⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S12G0 : SupportHGroupSpec :=
  { hLo := ⟨79207, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S12G0B0] }

def supCol3N6To7Strip12 : SupportStripSpec :=
  { rhoLo := ⟨5, 4⟩
    rhoHi := ⟨101, 80⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨917451573, 1000000000⟩
    bRhoHiHi := ⟨458725787, 500000000⟩
    bRhoLoHi := ⟨92116461, 100000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S12G0] }

def supCol3N6To7S13G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨52441, 100000⟩
    sWit := ⟨61, 80⟩
    tWit := ⟨61, 80⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨6335, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6335, 9216⟩, tR := ⟨3347, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3347, 4608⟩, tR := ⟨2351, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2351, 3072⟩, tR := ⟨1853, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1853, 2304⟩, tR := ⟨7771, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7771, 9216⟩, tR := ⟨1355, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 1536⟩, tR := ⟨8489, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8489, 9216⟩, tR := ⟨553, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨553, 576⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S13G0 : SupportHGroupSpec :=
  { hLo := ⟨78431, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S13G0B0] }

def supCol3N6To7Strip13 : SupportStripSpec :=
  { rhoLo := ⟨101, 80⟩
    rhoHi := ⟨51, 40⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨57109973, 62500000⟩
    bRhoHiHi := ⟨913759569, 1000000000⟩
    bRhoLoHi := ⟨458725787, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S13G0] }

def supCol3N6To7S14G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨54773, 100000⟩
    sWit := ⟨1869, 2500⟩
    tWit := ⟨1869, 2500⟩
    c := ⟨113, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨6335, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6335, 9216⟩, tR := ⟨3347, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3347, 4608⟩, tR := ⟨2351, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2351, 3072⟩, tR := ⟨1853, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1853, 2304⟩, tR := ⟨7771, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7771, 9216⟩, tR := ⟨1355, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 1536⟩, tR := ⟨8489, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8489, 9216⟩, tR := ⟨553, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨553, 576⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S14G0 : SupportHGroupSpec :=
  { hLo := ⟨76923, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S14G0B0] }

def supCol3N6To7Strip14 : SupportStripSpec :=
  { rhoLo := ⟨51, 40⟩
    rhoHi := ⟨13, 10⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨906438241, 1000000000⟩
    bRhoHiHi := ⟨453219121, 500000000⟩
    bRhoLoHi := ⟨913759569, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S14G0] }

def supCol3N6To7S15G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨57009, 100000⟩
    sWit := ⟨733, 1000⟩
    tWit := ⟨733, 1000⟩
    c := ⟨14, 5⟩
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
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S15G0 : SupportHGroupSpec :=
  { hLo := ⟨75471, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S15G0B0] }

def supCol3N6To7Strip15 : SupportStripSpec :=
  { rhoLo := ⟨13, 10⟩
    rhoHi := ⟨53, 40⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨179839959, 200000000⟩
    bRhoHiHi := ⟨224799949, 250000000⟩
    bRhoLoHi := ⟨453219121, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S15G0] }

def supCol3N6To7S16G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨59161, 100000⟩
    sWit := ⟨7187, 10000⟩
    tWit := ⟨7187, 10000⟩
    c := ⟨14, 5⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S16G0 : SupportHGroupSpec :=
  { hLo := ⟨37037, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S16G0B0] }

def supCol3N6To7Strip16 : SupportStripSpec :=
  { rhoLo := ⟨53, 40⟩
    rhoHi := ⟨27, 20⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨446021697, 500000000⟩
    bRhoHiHi := ⟨178408679, 200000000⟩
    bRhoLoHi := ⟨224799949, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S16G0] }

def supCol3N6To7S17G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30619, 50000⟩
    sWit := ⟨3523, 5000⟩
    tWit := ⟨3523, 5000⟩
    c := ⟨111, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨325742991, 274877906944⟩)) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S17G0 : SupportHGroupSpec :=
  { hLo := ⟨72727, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S17G0B0] }

def supCol3N6To7Strip17 : SupportStripSpec :=
  { rhoLo := ⟨27, 20⟩
    rhoHi := ⟨11, 8⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨884968203, 1000000000⟩
    bRhoHiHi := ⟨221242051, 250000000⟩
    bRhoLoHi := ⟨178408679, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S17G0] }

def supCol3N6To7S18G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31623, 50000⟩
    sWit := ⟨1727, 2500⟩
    tWit := ⟨1727, 2500⟩
    c := ⟨11, 4⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1203417551, 1099511627776⟩)) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S18G0 : SupportHGroupSpec :=
  { hLo := ⟨17857, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S18G0B0] }

def supCol3N6To7Strip18 : SupportStripSpec :=
  { rhoLo := ⟨11, 8⟩
    rhoHi := ⟨7, 5⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨877973383, 1000000000⟩
    bRhoHiHi := ⟨109746673, 125000000⟩
    bRhoLoHi := ⟨221242051, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N6To7S18G0] }

def supCol3N6To7S19G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨65193, 100000⟩
    sWit := ⟨7027, 10000⟩
    tWit := ⟨7027, 10000⟩
    c := ⟨109, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨282554447, 274877906944⟩)) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨794119493, 549755813888⟩)) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨542992925, 274877906944⟩)) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨2918505497, 1099511627776⟩)) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S19G0 : SupportHGroupSpec :=
  { hLo := ⟨2807, 4000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S19G0B0] }

def supCol3N6To7Strip19 : SupportStripSpec :=
  { rhoLo := ⟨7, 5⟩
    rhoHi := ⟨57, 40⟩
    R := ⟨16, 5⟩
    bRhoHiLo := ⟨435529049, 500000000⟩
    bRhoHiHi := ⟨871058099, 1000000000⟩
    bRhoLoHi := ⟨109746673, 125000000⟩
    sRhoLo := ⟨1577973, 500000⟩
    hGroups := [supCol3N6To7S19G0] }

def supCol3N6To7S20G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨67083, 100000⟩
    sWit := ⟨3451, 5000⟩
    tWit := ⟨3451, 5000⟩
    c := ⟨21, 8⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨259108077, 274877906944⟩)) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1451643103, 1099511627776⟩)) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1985182201, 1099511627776⟩)) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2674139907, 1099511627776⟩)) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨6415, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6415, 9216⟩, tR := ⟨1691, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2304⟩, tR := ⟨2371, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2371, 3072⟩, tR := ⟨3731, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3731, 4608⟩, tR := ⟨7811, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7811, 9216⟩, tR := ⟨85, 96⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 96⟩, tR := ⟨8509, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8509, 9216⟩, tR := ⟨4429, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4429, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S20G0 : SupportHGroupSpec :=
  { hLo := ⟨13793, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S20G0B0] }

def supCol3N6To7Strip20 : SupportStripSpec :=
  { rhoLo := ⟨57, 40⟩
    rhoHi := ⟨29, 20⟩
    R := ⟨16, 5⟩
    bRhoHiLo := ⟨864221507, 1000000000⟩
    bRhoHiHi := ⟨216055377, 250000000⟩
    bRhoLoHi := ⟨871058099, 1000000000⟩
    sRhoLo := ⟨791779, 250000⟩
    hGroups := [supCol3N6To7S20G0] }

def supCol3N6To7S21G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨70711, 100000⟩
    sWit := ⟨6657, 10000⟩
    tWit := ⟨6657, 10000⟩
    c := ⟨13, 5⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨902677623, 549755813888⟩)) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨3267253839, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S21G0 : SupportHGroupSpec :=
  { hLo := ⟨33333, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S21G0B0] }

def supCol3N6To7Strip21 : SupportStripSpec :=
  { rhoLo := ⟨29, 20⟩
    rhoHi := ⟨3, 2⟩
    R := ⟨16, 5⟩
    bRhoHiLo := ⟨850781059, 1000000000⟩
    bRhoHiHi := ⟨42539053, 50000000⟩
    bRhoLoHi := ⟨216055377, 250000000⟩
    sRhoLo := ⟨3178443, 1000000⟩
    hGroups := [supCol3N6To7S21G0] }

def supCol3N6To7S22G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨37081, 50000⟩
    sWit := ⟨6677, 10000⟩
    tWit := ⟨6677, 10000⟩
    c := ⟨13, 5⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1035316949, 1099511627776⟩)) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1410248603, 1099511627776⟩)) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨239332585, 137438953472⟩)) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨1157661985, 549755813888⟩)) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨799762201, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨1547, 3840⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1547, 3840⟩, tR := ⟨4279, 9600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4279, 9600⟩, tR := ⟨3127, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3127, 6400⟩, tR := ⟨2551, 4800⟩, smooth := some (.line, .exact) },
      { tL := ⟨2551, 4800⟩, tR := ⟨7077, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7077, 12800⟩, tR := ⟨11027, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨11027, 19200⟩, tR := ⟨22877, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨22877, 38400⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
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

def supCol3N6To7S22G0 : SupportHGroupSpec :=
  { hLo := ⟨16129, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S22G0B0] }

def supCol3N6To7Strip22 : SupportStripSpec :=
  { rhoLo := ⟨3, 2⟩
    rhoHi := ⟨31, 20⟩
    R := ⟨17, 5⟩
    bRhoHiLo := ⟨418822671, 500000000⟩
    bRhoHiHi := ⟨837645343, 1000000000⟩
    bRhoLoHi := ⟨42539053, 50000000⟩
    sRhoLo := ⟨1600781, 500000⟩
    hGroups := [supCol3N6To7S22G0] }

def supCol3N6To7S23G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3873, 5000⟩
    sWit := ⟨3229, 5000⟩
    tWit := ⟨3229, 5000⟩
    c := ⟨51, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨672723039, 549755813888⟩)) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨927917155, 549755813888⟩)) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨631556417, 274877906944⟩)) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨3300617273, 1099511627776⟩)) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨674189863, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some (.line, .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨2101, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2101, 3072⟩, tR := ⟨1111, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1111, 1536⟩, tR := ⟨781, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨781, 1024⟩, tR := ⟨77, 96⟩, smooth := some (.curve, .upper) },
      { tL := ⟨77, 96⟩, tR := ⟨2585, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2585, 3072⟩, tR := ⟨451, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨451, 512⟩, tR := ⟨2827, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2827, 3072⟩, tR := ⟨737, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨737, 768⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S23G0 : SupportHGroupSpec :=
  { hLo := ⟨5, 8⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S23G0B0] }

def supCol3N6To7Strip23 : SupportStripSpec :=
  { rhoLo := ⟨31, 20⟩
    rhoHi := ⟨8, 5⟩
    R := ⟨17, 5⟩
    bRhoHiLo := ⟨644381, 781250⟩
    bRhoHiHi := ⟨824807681, 1000000000⟩
    bRhoLoHi := ⟨837645343, 1000000000⟩
    sRhoLo := ⟨322529, 100000⟩
    hGroups := [supCol3N6To7S23G0] }

def supCol3N6To7S24G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨59161, 100000⟩
    sWit := ⟨4409, 5000⟩
    tWit := ⟨4409, 5000⟩
    c := ⟨99, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2142435827, 1099511627776⟩)) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨3013874945, 1099511627776⟩)) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨4133240381, 1099511627776⟩)) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨4829446135, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨1051, 2560⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1051, 2560⟩, tR := ⟨2887, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2887, 6400⟩, tR := ⟨6293, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6293, 12800⟩, tR := ⟨1703, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1703, 3200⟩, tR := ⟨7331, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7331, 12800⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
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

def supCol3N6To7S24G0 : SupportHGroupSpec :=
  { hLo := ⟨58823, 100000⟩
    hHi := ⟨158823, 200000⟩
    subcells := [supCol3N6To7S24G0B0] }

def supCol3N6To7S24G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨60777, 200000⟩
    sWit := ⟨2163, 2500⟩
    tWit := ⟨2163, 2500⟩
    c := ⟨49, 20⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2281410419, 1099511627776⟩)) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨3219012901, 1099511627776⟩)) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1106424187, 274877906944⟩)) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨4765386437, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨6449, 15360⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨6449, 15360⟩, tR := ⟨17653, 38400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17653, 38400⟩, tR := ⟨12789, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12789, 25600⟩, tR := ⟨10357, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10357, 19200⟩, tR := ⟨44489, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨44489, 76800⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨319, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨319, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S24G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨60777, 200000⟩
    betaHi := ⟨182331, 400000⟩
    sWit := ⟨1181, 1250⟩
    tWit := ⟨8623, 10000⟩
    c := ⟨49, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1959362011, 549755813888⟩)) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨2107, 5120⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2107, 5120⟩, tR := ⟨5799, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨5799, 12800⟩, tR := ⟨12661, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12661, 25600⟩, tR := ⟨3431, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3431, 6400⟩, tR := ⟨14787, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14787, 25600⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S24G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨182331, 400000⟩
    betaHi := ⟨425439, 800000⟩
    sWit := ⟨13223, 10000⟩
    tWit := ⟨6599, 10000⟩
    c := ⟨49, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨2107, 5120⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2107, 5120⟩, tR := ⟨22133, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨22133, 51200⟩, tR := ⟨5799, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5799, 12800⟩, tR := ⟨24259, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨24259, 51200⟩, tR := ⟨12661, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12661, 25600⟩, tR := ⟨3431, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3431, 6400⟩, tR := ⟨28511, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28511, 51200⟩, tR := ⟨14787, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14787, 25600⟩, tR := ⟨30637, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30637, 51200⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S24G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨425439, 800000⟩
    betaHi := ⟨60777, 100000⟩
    sWit := ⟨3037, 2000⟩
    tWit := ⟨567, 1000⟩
    c := ⟨49, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨20007, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨20007, 51200⟩, tR := ⟨2107, 5120⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2107, 5120⟩, tR := ⟨22133, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨22133, 51200⟩, tR := ⟨5799, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5799, 12800⟩, tR := ⟨24259, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨24259, 51200⟩, tR := ⟨12661, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12661, 25600⟩, tR := ⟨5277, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5277, 10240⟩, tR := ⟨3431, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3431, 6400⟩, tR := ⟨28511, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28511, 51200⟩, tR := ⟨14787, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14787, 25600⟩, tR := ⟨30637, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30637, 51200⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S24G1 : SupportHGroupSpec :=
  { hLo := ⟨158823, 200000⟩
    hHi := ⟨676469, 800000⟩
    subcells := [supCol3N6To7S24G1B0, supCol3N6To7S24G1B1, supCol3N6To7S24G1B2, supCol3N6To7S24G1B3] }

def supCol3N6To7S24G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6673, 12500⟩
    sWit := ⟨7611, 10000⟩
    tWit := ⟨7611, 10000⟩
    c := ⟨49, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨20007, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨20007, 51200⟩, tR := ⟨2107, 5120⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2107, 5120⟩, tR := ⟨22133, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨22133, 51200⟩, tR := ⟨5799, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5799, 12800⟩, tR := ⟨24259, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨24259, 51200⟩, tR := ⟨12661, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12661, 25600⟩, tR := ⟨5277, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5277, 10240⟩, tR := ⟨3431, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3431, 6400⟩, tR := ⟨28511, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28511, 51200⟩, tR := ⟨14787, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14787, 25600⟩, tR := ⟨30637, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30637, 51200⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S24G2 : SupportHGroupSpec :=
  { hLo := ⟨676469, 800000⟩
    hHi := ⟨358823, 400000⟩
    subcells := [supCol3N6To7S24G2B0] }

def supCol3N6To7S24G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1381, 3125⟩
    sWit := ⟨1347, 2000⟩
    tWit := ⟨1347, 2000⟩
    c := ⟨49, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨2107, 5120⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2107, 5120⟩, tR := ⟨22133, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨22133, 51200⟩, tR := ⟨5799, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5799, 12800⟩, tR := ⟨12661, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12661, 25600⟩, tR := ⟨3431, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3431, 6400⟩, tR := ⟨14787, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14787, 25600⟩, tR := ⟨30637, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30637, 51200⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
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

def supCol3N6To7S24G3 : SupportHGroupSpec :=
  { hLo := ⟨358823, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S24G3B0] }

def supCol3N6To7Strip24 : SupportStripSpec :=
  { rhoLo := ⟨8, 5⟩
    rhoHi := ⟨17, 10⟩
    R := ⟨18, 5⟩
    bRhoHiLo := ⟨4, 5⟩
    bRhoHiHi := ⟨4, 5⟩
    bRhoLoHi := ⟨824807681, 1000000000⟩
    sRhoLo := ⟨649923, 200000⟩
    hGroups := [supCol3N6To7S24G0, supCol3N6To7S24G1, supCol3N6To7S24G2, supCol3N6To7S24G3] }

def supCol3N6To7S25G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨41257, 50000⟩
    sWit := ⟨6319, 10000⟩
    tWit := ⟨6319, 10000⟩
    c := ⟨19, 8⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨1069, 2560⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1069, 2560⟩, tR := ⟨2913, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2913, 6400⟩, tR := ⟨6307, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6307, 12800⟩, tR := ⟨1697, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1697, 3200⟩, tR := ⟨7269, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7269, 12800⟩, tR := ⟨155, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨155, 256⟩, tR := ⟨311, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨311, 512⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨6383, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6383, 9216⟩, tR := ⟨421, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨421, 576⟩, tR := ⟨2363, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2363, 3072⟩, tR := ⟨3721, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3721, 4608⟩, tR := ⟨7795, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 9216⟩, tR := ⟨679, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨679, 768⟩, tR := ⟨8501, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8501, 9216⟩, tR := ⟨4427, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4427, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S25G0 : SupportHGroupSpec :=
  { hLo := ⟨56493, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S25G0B0] }

def supCol3N6To7Strip25 : SupportStripSpec :=
  { rhoLo := ⟨17, 10⟩
    rhoHi := ⟨14161, 8000⟩
    R := ⟨19, 5⟩
    bRhoHiLo := ⟨24477209, 31250000⟩
    bRhoHiHi := ⟨783270689, 1000000000⟩
    bRhoLoHi := ⟨4, 5⟩
    sRhoLo := ⟨33, 10⟩
    hGroups := [supCol3N6To7S25G0] }

def supCol3N6To7S26G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨20987, 25000⟩
    sWit := ⟨6087, 10000⟩
    tWit := ⟨6087, 10000⟩
    c := ⟨47, 20⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨2143, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2143, 5120⟩, tR := ⟨5851, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5851, 12800⟩, tR := ⟨12689, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12689, 25600⟩, tR := ⟨3419, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3419, 6400⟩, tR := ⟨14663, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14663, 25600⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨6335, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6335, 9216⟩, tR := ⟨3347, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3347, 4608⟩, tR := ⟨2351, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2351, 3072⟩, tR := ⟨1853, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1853, 2304⟩, tR := ⟨7771, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7771, 9216⟩, tR := ⟨1355, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 1536⟩, tR := ⟨8489, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8489, 9216⟩, tR := ⟨553, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨553, 576⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N6To7S26G0 : SupportHGroupSpec :=
  { hLo := ⟨2717, 5000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N6To7S26G0B0] }

def supCol3N6To7Strip26 : SupportStripSpec :=
  { rhoLo := ⟨14161, 8000⟩
    rhoHi := ⟨7361, 4000⟩
    R := ⟨19, 5⟩
    bRhoHiLo := ⟨767070903, 1000000000⟩
    bRhoHiHi := ⟨95883863, 125000000⟩
    bRhoLoHi := ⟨783270689, 1000000000⟩
    sRhoLo := ⟨1668333, 500000⟩
    hGroups := [supCol3N6To7S26G0] }

def supCol3N6To7Cover : SupportCoverSpec :=
  { ns := [6, 7]
    rhoStart := ⟨237, 200⟩
    rhoEnd := ⟨7361, 4000⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supCol3N6To7Strip00, supCol3N6To7Strip01, supCol3N6To7Strip02, supCol3N6To7Strip03, supCol3N6To7Strip04, supCol3N6To7Strip05, supCol3N6To7Strip06, supCol3N6To7Strip07, supCol3N6To7Strip08, supCol3N6To7Strip09, supCol3N6To7Strip10, supCol3N6To7Strip11, supCol3N6To7Strip12, supCol3N6To7Strip13, supCol3N6To7Strip14, supCol3N6To7Strip15, supCol3N6To7Strip16, supCol3N6To7Strip17, supCol3N6To7Strip18, supCol3N6To7Strip19, supCol3N6To7Strip20, supCol3N6To7Strip21, supCol3N6To7Strip22, supCol3N6To7Strip23, supCol3N6To7Strip24, supCol3N6To7Strip25, supCol3N6To7Strip26] }

end BerryEsseen
