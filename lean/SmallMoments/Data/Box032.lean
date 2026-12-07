module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box032
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨15000,20000,14000,17000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1 : Staircase := (.node (.node (.node .empty ⟨(-32), (-69649), (some ⟨194400, (-259200), (-267300), 296530⟩)⟩ .empty) ⟨(-13), (-69648), (some ⟨133065241, (-177420321), (-182964706), 230975073⟩)⟩ .empty) ⟨46, 570352, (some ⟨142644380, (-190832507), (-196456023), 248138857⟩)⟩ (.node .empty ⟨263, 730352, (some ⟨23599, (-31465), (-32448), 0⟩)⟩ .empty))
private theorem g1_ok : g1.pass checker1 = true := by decide +kernel
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2 : Staircase := (.node (.node (.node .empty ⟨(-45), (-139297), (some ⟨155520, (-207360), (-213840), 229030⟩)⟩ .empty) ⟨(-31), (-139296), (some ⟨2490807, (-3321076), (-3424860), 4283348⟩)⟩ (.node .empty ⟨(-26), (-139295), (some ⟨106452026, (-141936035), (-146371536), 184771576⟩)⟩ .empty)) ⟨31, 372704, (some ⟨29174756, (-39411674), (-40371289), 51036314⟩)⟩ (.node (.node .empty ⟨34, 532704, (some ⟨449884354, (-600357805), (-618846987), 781434923⟩)⟩ .empty) ⟨188, 660704, (some ⟨23599, (-31465), (-32448), 0⟩)⟩ .empty))
private theorem g2_ok : g2.pass checker2 = true := by decide +kernel
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3 : Staircase := (.node (.node (.node .empty ⟨(-58), (-208945), (some ⟨124416, (-165888), (-171072), 175030⟩)⟩ .empty) ⟨(-39), (-208943), (some ⟨85161421, (-113548563), (-117096954), 147808720⟩)⟩ .empty) ⟨17, 200657, (some ⟨15057348, (-20486025), (-20908637), 26441557⟩)⟩ (.node (.node .empty ⟨20, 360655, (some ⟨91292045, (-122132327), (-125731362), 158793497⟩)⟩ .empty) ⟨66, 539856, (some ⟨703199, (-1142399), (-1069299), 1350529⟩)⟩ .empty))
private theorem g3_ok : g3.pass checker3 = true := by decide +kernel
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4 : Staircase := (.node (.node (.node .empty ⟨(-61), (-278591), (some ⟨509606, (-679476), (-700709), 843764⟩)⟩ .empty) ⟨(-9), 49091, (some ⟨857627, (-1471184), (-1343078), 1721034⟩)⟩ .empty) ⟨4, 136064, (some ⟨12046155, (-16389221), (-16727304), 21145562⟩)⟩ (.node .empty ⟨42, 423412, (some ⟨208683, (-524004), (-409819), 526127⟩)⟩ .empty))
private theorem g4_ok : g4.pass checker4 = true := by decide +kernel
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box032
