module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `n = 4` on `[979013/533000, 27/10]` (`target = 256/625`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN4S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨86603, 100000⟩
    sWit := ⟨1589, 2500⟩
    tWit := ⟨1589, 2500⟩
    c := ⟨17, 8⟩
    tau := ⟨9, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨299, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨299, 10240⟩, tR := ⟨219, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨219, 5120⟩, tR := ⟨577, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨577, 10240⟩, tR := ⟨179, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨179, 2560⟩, tR := ⟨497, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨497, 5120⟩, tR := ⟨159, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨159, 1280⟩, tR := ⟨155, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨155, 1024⟩, tR := ⟨457, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨457, 2560⟩, tR := ⟨1053, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1053, 5120⟩, tR := ⟨149, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨149, 640⟩, tR := ⟨1331, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1331, 5120⟩, tR := ⟨147, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 512⟩, tR := ⟨3079, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3079, 10240⟩, tR := ⟨1609, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1609, 5120⟩, tR := ⟨437, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨437, 1280⟩, tR := ⟨1887, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1887, 5120⟩, tR := ⟨1013, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1013, 2560⟩, tR := ⟨433, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨433, 1024⟩, tR := ⟨9, 20⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 20⟩, tR := ⟨1229, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1229, 2560⟩, tR := ⟨653, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨653, 1280⟩, tR := ⟨1383, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1383, 2560⟩, tR := ⟨73, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨73, 128⟩, tR := ⟨293, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨293, 512⟩, tR := ⟨147, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨147, 256⟩, tR := ⟨7643, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7643, 12800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨339, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨341, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨7161, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7161, 10240⟩, tR := ⟨3751, 5120⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3751, 5120⟩, tR := ⟨7843, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7843, 10240⟩, tR := ⟨1023, 1280⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1023, 1280⟩, tR := ⟨1705, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1705, 2048⟩, tR := ⟨4433, 5120⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4433, 5120⟩, tR := ⟨9207, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9207, 10240⟩, tR := ⟨2387, 2560⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2387, 2560⟩, tR := ⟨9889, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9889, 10240⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN4S00G0 : SupportHGroupSpec :=
  { hLo := ⟨1, 2⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN4S00G0B0] }

def supTailN4Strip00 : SupportStripSpec :=
  { rhoLo := ⟨979013, 533000⟩
    rhoHi := ⟨2, 1⟩
    R := ⟨9, 2⟩
    bRhoHiLo := ⟨732050807, 1000000000⟩
    bRhoHiHi := ⟨91506351, 125000000⟩
    bRhoLoHi := ⟨38392819, 50000000⟩
    sRhoLo := ⟨337251, 100000⟩
    hGroups := [supTailN4S00G0] }

def supTailN4S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨89581, 100000⟩
    sWit := ⟨6183, 10000⟩
    tWit := ⟨6183, 10000⟩
    c := ⟨77, 40⟩
    tau := ⟨12, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1143, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨932778903, 1099511627776⟩)) },
      { tL := ⟨1143, 25600⟩, tR := ⟨943, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨943, 12800⟩, tR := ⟨2629, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2629, 25600⟩, tR := ⟨843, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨843, 6400⟩, tR := ⟨823, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 5120⟩, tR := ⟨2429, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2429, 12800⟩, tR := ⟨5601, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5601, 25600⟩, tR := ⟨793, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨793, 3200⟩, tR := ⟨7087, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7087, 25600⟩, tR := ⟨783, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 2560⟩, tR := ⟨8573, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨8573, 25600⟩, tR := ⟨2329, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨2329, 6400⟩, tR := ⟨10059, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨10059, 25600⟩, tR := ⟨5401, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨5401, 12800⟩, tR := ⟨2309, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨2309, 5120⟩, tR := ⟨12, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨12, 25⟩, tR := ⟨9769, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨9769, 19200⟩, tR := ⟨5161, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨5161, 9600⟩, tR := ⟨145, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨145, 256⟩, tR := ⟨291, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨291, 512⟩, tR := ⟨73, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨73, 128⟩, tR := ⟨3809, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3809, 6400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨1443, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1443, 2048⟩, tR := ⟨755, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨755, 1024⟩, tR := ⟨1577, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1577, 2048⟩, tR := ⟨411, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨411, 512⟩, tR := ⟨1711, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1711, 2048⟩, tR := ⟨889, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨889, 1024⟩, tR := ⟨1845, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1845, 2048⟩, tR := ⟨239, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨239, 256⟩, tR := ⟨1979, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1979, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN4S01G0 : SupportHGroupSpec :=
  { hLo := ⟨11111, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN4S01G0B0] }

def supTailN4Strip01 : SupportStripSpec :=
  { rhoLo := ⟨2, 1⟩
    rhoHi := ⟨9, 4⟩
    R := ⟨5, 1⟩
    bRhoHiLo := ⟨170526009, 250000000⟩
    bRhoHiHi := ⟨682104037, 1000000000⟩
    bRhoLoHi := ⟨91506351, 125000000⟩
    sRhoLo := ⟨3464101, 1000000⟩
    hGroups := [supTailN4S01G0] }

def supTailN4S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨92889, 100000⟩
    sWit := ⟨6039, 10000⟩
    tWit := ⟨6039, 10000⟩
    c := ⟨13, 8⟩
    tau := ⟨53, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1223, 25600⟩, tR := ⟨1023, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1023, 12800⟩, tR := ⟨2869, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2869, 25600⟩, tR := ⟨923, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨923, 6400⟩, tR := ⟨903, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 5120⟩, tR := ⟨2669, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2669, 12800⟩, tR := ⟨873, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨873, 3200⟩, tR := ⟨7807, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7807, 25600⟩, tR := ⟨863, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨863, 2560⟩, tR := ⟨2569, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2569, 6400⟩, tR := ⟨5961, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨5961, 12800⟩, tR := ⟨53, 100⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨53, 100⟩, tR := ⟨287, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨287, 512⟩, tR := ⟨9, 16⟩, smooth := some (.line, .exact) },
      { tL := ⟨9, 16⟩, tR := ⟨289, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨289, 512⟩, tR := ⟨15161, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15161, 25600⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16611, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16611, 25600⟩, tR := ⟨347, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨87, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨349, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨8003, 11264⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8003, 11264⟩, tR := ⟨1041, 1408⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1041, 1408⟩, tR := ⟨8653, 11264⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8653, 11264⟩, tR := ⟨4489, 5632⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4489, 5632⟩, tR := ⟨9303, 11264⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9303, 11264⟩, tR := ⟨2407, 2816⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2407, 2816⟩, tR := ⟨9953, 11264⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9953, 11264⟩, tR := ⟨5139, 5632⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5139, 5632⟩, tR := ⟨10603, 11264⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10603, 11264⟩, tR := ⟨683, 704⟩, smooth := some (.curve, .upper) },
      { tL := ⟨683, 704⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN4S02G0 : SupportHGroupSpec :=
  { hLo := ⟨37037, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN4S02G0B0] }

def supTailN4Strip02 : SupportStripSpec :=
  { rhoLo := ⟨9, 4⟩
    rhoHi := ⟨27, 10⟩
    R := ⟨6, 1⟩
    bRhoHiLo := ⟨605121479, 1000000000⟩
    bRhoHiHi := ⟨15128037, 25000000⟩
    bRhoLoHi := ⟨682104037, 1000000000⟩
    sRhoLo := ⟨56472, 15625⟩
    hGroups := [supTailN4S02G0] }

def supTailN4Cover : SupportCoverSpec :=
  { ns := [4]
    rhoStart := ⟨979013, 533000⟩
    rhoEnd := ⟨27, 10⟩
    eps := ⟨1, 1024⟩
    target := ⟨256, 625⟩
    strips := [supTailN4Strip00, supTailN4Strip01, supTailN4Strip02] }

end BerryEsseen
