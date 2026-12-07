module

public import BerryEsseen.Certificates.FiveToNineCellDefs

/-! # Whole-Cell Count Certificate Chunks for `n = 6` (Slice 012) -/

@[expose] public section

namespace BerryEsseen

private theorem n6f012_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6f012_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6f012_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n6Chunk01440Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 128⟩⟩

def n6Chunk01440Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩
    (.split 0 ⟨2290997, 5991360⟩
      (.split 2 ⟨25, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65417, 65536⟩, ⟨0, 1⟩), ⟨114294, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨5600879, 17974080⟩, ⟨5600879, 8987040⟩, ⟨297507, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65435, 65536⟩, ⟨0, 1⟩), ⟨115100, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 23965440⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 23965440⟩, ⟨2290997, 5991360⟩, ⟨5600879, 17974080⟩, ⟨5600879, 8987040⟩, ⟨298432, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65442, 65536⟩, ⟨0, 1⟩), ⟨113581, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨3700363, 23965440⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨3700363, 23965440⟩, ⟨3700363, 5991360⟩, ⟨293732, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 9586176⟩ .pruneRho .pruneDef) (.splitA1 ⟨3700363, 9586176⟩ .pruneDef (.splitA0 ⟨8717075, 28758528⟩ .pruneDef (.splitA1 ⟨48104719, 95861760⟩ .pruneDef (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .keep))))), ⟨6624977, 19172352⟩, ⟨348683, 898704⟩, ⟨48104719, 95861760⟩, ⟨3700363, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30383, 65536⟩), (⟨0, 65536⟩, ⟨15674, 65536⟩), (⟨0, 65536⟩, ⟨30265, 65536⟩), ⟨113581, 100000⟩, (some ⟨(.splitA0 ⟨42190643, 115034112⟩ .pruneDef (.splitA1 ⟨107310527, 191723520⟩ .pruneDef (.splitA0 ⟨28940689, 76689408⟩ (.splitA1 ⟨225722143, 383447040⟩ .pruneDef (.splitA0 ⟨171203353, 460136448⟩ .pruneDef .keep)) (.splitA1 ⟨225722143, 383447040⟩ .pruneDef (.splitA0 ⟨176084915, 460136448⟩ .keep .keep))))), ⟨171203353, 460136448⟩, ⟨348683, 898704⟩, ⟨225722143, 383447040⟩, ⟨3700363, 5991360⟩, ⟨293732, 100000⟩⟩), (some ⟨(.splitA0 ⟨349729049, 920272896⟩ .pruneDef (.splitA1 ⟨92509075, 153378816⟩ .pruneDef (.splitA0 ⟨706780441, 1840545792⟩ .pruneDef (.splitA1 ⟨936191839, 1533788160⟩ .pruneDef (.splitA0 ⟨1420883225, 3681091584⟩ .pruneDef (.splitA1 ⟨1883484767, 3067576320⟩ .pruneDef .keep)))))), ⟨1420883225, 3681091584⟩, ⟨348683, 898704⟩, ⟨1883484767, 3067576320⟩, ⟨3700363, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30383, 65536⟩), (⟨0, 65536⟩, ⟨15674, 65536⟩), (⟨0, 65536⟩, ⟨30265, 65536⟩), ⟨113581, 100000⟩, (some ⟨(.splitA0 ⟨2849088793, 7362183168⟩ (.splitA1 ⟨3778070623, 6135152640⟩ .pruneDef (.splitA0 ⟨5690855243, 14724366336⟩ (.splitA1 ⟨1513448467, 2454061056⟩ .pruneDef (.splitA0 ⟨11374388143, 29448732672⟩ .pruneDef .keep)) (.splitA1 ⟨1513448467, 2454061056⟩ .pruneDef (.splitA0 ⟨11389032829, 29448732672⟩ .keep .keep)))) (.splitA1 ⟨3778070623, 6135152640⟩ .pruneDef (.splitA0 ⟨5705499929, 14724366336⟩ (.splitA1 ⟨1513448467, 2454061056⟩ .pruneDef (.splitA0 ⟨11403677515, 29448732672⟩ .keep .keep)) (.splitA1 ⟨1513448467, 2454061056⟩ (.splitA0 ⟨11418322201, 29448732672⟩ .keep .keep) (.splitA0 ⟨11418322201, 29448732672⟩ .keep .keep))))), ⟨11374388143, 29448732672⟩, ⟨348683, 898704⟩, ⟨3778070623, 6135152640⟩, ⟨3700363, 5991360⟩, ⟨293732, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65419, 65536⟩, ⟨0, 1⟩), ⟨114286, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 23965440⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 23965440⟩, ⟨2290997, 5991360⟩, ⟨5600879, 17974080⟩, ⟨5600879, 8987040⟩, ⟨296989, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65424, 65536⟩, ⟨0, 1⟩), ⟨113598, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨3700363, 23965440⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨3700363, 23965440⟩, ⟨3700363, 5991360⟩, ⟨296880, 100000⟩⟩), none⟩] ((.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨3700363, 9586176⟩ .pruneRho .pruneDef) .pruneDef))))

theorem n6Chunk01440_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01440Box n6Chunk01440Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01441Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨7, 128⟩, ⟨17, 256⟩⟩

def n6Chunk01441Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨31, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65827, 65536⟩, ⟨0, 1⟩), (⟨65245, 65536⟩, ⟨0, 1⟩), (⟨65449, 65536⟩, ⟨0, 1⟩), ⟨117483, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨6671653, 23965440⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 23965440⟩, ⟨6671653, 17974080⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨303101, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65827, 65536⟩, ⟨0, 1⟩), (⟨65245, 65536⟩, ⟨0, 1⟩), (⟨65460, 65536⟩, ⟨0, 1⟩), ⟨118295, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨6671653, 23965440⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨46701571, 143792640⟩ .pruneRho .keep))))), ⟨46701571, 143792640⟩, ⟨6671653, 17974080⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨304122, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65827, 65536⟩, ⟨0, 1⟩), (⟨65245, 65536⟩, ⟨0, 1⟩), (⟨65455, 65536⟩, ⟨0, 1⟩), ⟨117424, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨6671653, 23965440⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 23965440⟩, ⟨6671653, 17974080⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨300915, 100000⟩⟩), (some ⟨(.splitA0 ⟨46701571, 143792640⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneRho (.splitA0 ⟨6671653, 19172352⟩ .pruneDef (.splitA1 ⟨475129, 798848⟩ .pruneDef (.splitA0 ⟨206821243, 575170560⟩ .pruneDef (.splitA1 ⟨14728999, 23965440⟩ .pruneDef (.splitA0 ⟨46701571, 127815680⟩ .pruneDef .keep))))))), ⟨46701571, 127815680⟩, ⟨6671653, 17974080⟩, ⟨14728999, 23965440⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65480, 65536⟩, ⟨83, 65536⟩), (⟨0, 65536⟩, ⟨15675, 65536⟩), (⟨65455, 65536⟩, ⟨0, 65536⟩), ⟨117424, 100000⟩, (some ⟨(.splitA0 ⟨847299931, 2300682240⟩ .pruneDef (.splitA1 ⟨9977709, 15976960⟩ .pruneDef (.splitA0 ⟨113418101, 306757632⟩ .pruneDef (.splitA1 ⟨60341383, 95861760⟩ .pruneDef .keep)))), ⟨113418101, 306757632⟩, ⟨6671653, 17974080⟩, ⟨60341383, 95861760⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨31, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65456, 65536⟩, ⟨0, 1⟩), ⟨116680, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 17974080⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨302686, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65467, 65536⟩, ⟨0, 1⟩), ⟨117484, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 11982720⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨303677, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65461, 65536⟩, ⟨0, 1⟩), ⟨116636, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 17974080⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨300493, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01441_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01441Box n6Chunk01441Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01442Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨17, 256⟩, ⟨5, 64⟩⟩

def n6Chunk01442Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩
    (.pruneTangent [])
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨37, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65477, 65536⟩, ⟨0, 1⟩), ⟨118270, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .pruneRho .keep))))), ⟨23703127, 71896320⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨304689, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65481, 65536⟩, ⟨0, 1⟩), ⟨118205, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .pruneRho .keep))))), ⟨23703127, 71896320⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨302453, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01442_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01442Box n6Chunk01442Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01443Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩

def n6Chunk01443Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩
    (.split 0 ⟨6671653, 17974080⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65827, 65536⟩, ⟨0, 1⟩), (⟨65245, 65536⟩, ⟨0, 1⟩), (⟨65437, 65536⟩, ⟨0, 1⟩), ⟨117349, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨6671653, 23965440⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 23965440⟩, ⟨6671653, 17974080⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨299365, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65443, 65536⟩, ⟨0, 1⟩), ⟨116586, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 14379264⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨299008, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨6671653, 17974080⟩
      (.pruneTangent [])
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65829, 65536⟩, ⟨0, 1⟩), (⟨65243, 65536⟩, ⟨0, 1⟩), (⟨65466, 65536⟩, ⟨0, 1⟩), ⟨118086, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨11302427, 35948160⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .pruneRho .keep))))), ⟨23703127, 71896320⟩, ⟨3386161, 8987040⟩, ⟨11302427, 23965440⟩, ⟨11302427, 17974080⟩, ⟨300919, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01443_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01443Box n6Chunk01443Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01444Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨7, 128⟩, ⟨17, 256⟩⟩

def n6Chunk01444Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩
    (.split 1 ⟨23, 1024⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65475, 65536⟩, ⟨0, 1⟩), ⟨115884, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 23965440⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 15976960⟩ .pruneRho .keep)))) (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 15976960⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨298711, 100000⟩⟩), (some ⟨(.splitA0 ⟨25200967, 95861760⟩ .pruneDef (.splitA1 ⟨39206153, 71896320⟩ .pruneDef (.splitA0 ⟨20618973, 63907840⟩ .pruneDef (.splitA1 ⟨5600879, 9586176⟩ .pruneDef (.splitA0 ⟨135168823, 383447040⟩ .pruneDef (.splitA1 ⟨173627249, 287585280⟩ .pruneDef (.splitA0 ⟨93930877, 255631360⟩ .pruneDef .keep))))))), ⟨93930877, 255631360⟩, ⟨2290997, 5991360⟩, ⟨173627249, 287585280⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65478, 65536⟩, ⟨85, 65536⟩), (⟨0, 65536⟩, ⟨15674, 65536⟩), (⟨65475, 65536⟩, ⟨0, 65536⟩), ⟨115884, 100000⟩, (some ⟨(.splitA0 ⟨575040247, 1533788160⟩ (.splitA1 ⟨39206153, 63907840⟩ .pruneDef (.splitA0 ⟨1138625509, 3067576320⟩ .pruneDef (.splitA1 ⟨711311633, 1150341120⟩ .pruneDef (.splitA0 ⟨762902001, 2045050880⟩ .pruneDef .keep)))) (.splitA1 ⟨39206153, 63907840⟩ .pruneDef (.splitA0 ⟨387178493, 1022525440⟩ (.splitA1 ⟨711311633, 1150341120⟩ .pruneDef (.splitA0 ⟨2311615973, 6135152640⟩ .keep .keep)) (.splitA1 ⟨711311633, 1150341120⟩ .pruneDef (.splitA0 ⟨2334525943, 6135152640⟩ .keep .keep))))), ⟨762902001, 2045050880⟩, ⟨2290997, 5991360⟩, ⟨711311633, 1150341120⟩, ⟨5600879, 8987040⟩, ⟨298711, 100000⟩⟩), (some ⟨(.splitA0 ⟨4634686931, 12270305280⟩ .pruneDef (.splitA1 ⟨95214943, 153378816⟩ .pruneDef (.splitA0 ⟨3108882929, 8180203520⟩ .pruneDef (.splitA1 ⟨2862049169, 4601364480⟩ .pruneDef (.splitA0 ⟨18710572499, 49081221120⟩ .pruneDef (.splitA1 ⟨1909899739, 3067576320⟩ (.splitA0 ⟨12492806641, 32720814080⟩ .pruneDef .keep) .keep)))))), ⟨18710572499, 49081221120⟩, ⟨2290997, 5991360⟩, ⟨2862049169, 4601364480⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30367, 65536⟩), (⟨0, 65536⟩, ⟨15674, 65536⟩), (⟨0, 65536⟩, ⟨30280, 65536⟩), ⟨115884, 100000⟩, (some ⟨(.splitA0 ⟨12492806641, 32720814080⟩ (.splitA1 ⟨1909899739, 3067576320⟩ .pruneDef (.splitA0 ⟨74899564921, 196324884480⟩ (.splitA1 ⟨11464999313, 18405457920⟩ .pruneDef (.splitA0 ⟨49913951639, 130883256320⟩ .keep .keep)) (.splitA1 ⟨11464999313, 18405457920⟩ (.splitA0 ⟨149856404767, 392649768960⟩ .pruneDef .keep) (.splitA0 ⟨149856404767, 392649768960⟩ .keep .keep)))) (.splitA1 ⟨1909899739, 3067576320⟩ (.splitA0 ⟨75014114771, 196324884480⟩ .pruneDef (.splitA1 ⟨2290759511, 3681091584⟩ .pruneDef (.splitA0 ⟨50028501489, 130883256320⟩ .pruneDef .keep))) (.splitA0 ⟨75014114771, 196324884480⟩ (.splitA1 ⟨11464999313, 18405457920⟩ (.splitA0 ⟨149970954617, 392649768960⟩ .keep .keep) (.splitA0 ⟨149970954617, 392649768960⟩ .keep .keep)) (.splitA1 ⟨11464999313, 18405457920⟩ (.splitA0 ⟨50028501489, 130883256320⟩ .keep .keep) (.splitA0 ⟨50028501489, 130883256320⟩ .keep .keep))))), ⟨18710572499, 49081221120⟩, ⟨2290997, 5991360⟩, ⟨2290759511, 3681091584⟩, ⟨5600879, 8987040⟩, ⟨298711, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65467, 65536⟩, ⟨0, 1⟩), ⟨115871, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 23965440⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 15976960⟩ .pruneRho .keep)))) (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 15976960⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨300166, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨23, 1024⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65481, 65536⟩, ⟨0, 1⟩), ⟨115135, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨3700363, 11982720⟩, ⟨3700363, 5991360⟩, ⟨298459, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ .pruneDef (.splitA1 ⟨3700363, 7988480⟩ .pruneDef (.splitA0 ⟨4532879, 14379264⟩ .pruneDef (.splitA1 ⟨25902541, 47930880⟩ .pruneDef (.splitA0 ⟨10111807, 28758528⟩ .pruneDef (.splitA1 ⟨3700363, 6390784⟩ .pruneDef (.splitA0 ⟨21269663, 57517056⟩ .pruneDef .keep))))))), ⟨21269663, 57517056⟩, ⟨348683, 898704⟩, ⟨3700363, 6390784⟩, ⟨3700363, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30370, 65536⟩), (⟨0, 65536⟩, ⟨15674, 65536⟩), (⟨0, 65536⟩, ⟨30283, 65536⟩), ⟨115135, 100000⟩, (some ⟨(.splitA0 ⟨43585375, 115034112⟩ .pruneDef (.splitA1 ⟨114711253, 191723520⟩ .pruneDef (.splitA0 ⟨88216799, 230068224⟩ .pruneDef (.splitA1 ⟨77707623, 127815680⟩ .pruneDef .keep)))), ⟨88216799, 230068224⟩, ⟨348683, 898704⟩, ⟨77707623, 127815680⟩, ⟨3700363, 5991360⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65473, 65536⟩, ⟨0, 1⟩), ⟨115126, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨3700363, 11982720⟩, ⟨3700363, 5991360⟩, ⟨299932, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01444_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01444Box n6Chunk01444Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01445Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨17, 256⟩, ⟨5, 64⟩⟩

def n6Chunk01445Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨37, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65484, 65536⟩, ⟨0, 1⟩), ⟨117493, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 7988480⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨304311, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65493, 65536⟩, ⟨0, 1⟩), ⟨118297, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .pruneRho .keep))))), ⟨16036979, 47930880⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨305316, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65487, 65536⟩, ⟨0, 1⟩), ⟨117434, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 7988480⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨302066, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨23, 1024⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65500, 65536⟩, ⟨0, 1⟩), ⟨116730, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1797408⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨300376, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1198272⟩ .pruneDef (.splitA1 ⟨25902541, 47930880⟩ .pruneDef (.splitA0 ⟨2440781, 7189632⟩ .pruneDef (.splitA1 ⟨3700363, 6390784⟩ .pruneDef (.splitA0 ⟨1743415, 4793088⟩ .pruneDef (.splitA1 ⟨114711253, 191723520⟩ .pruneDef (.splitA0 ⟨10809173, 28758528⟩ .pruneDef .keep))))))), ⟨10809173, 28758528⟩, ⟨348683, 898704⟩, ⟨114711253, 191723520⟩, ⟨3700363, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30367, 65536⟩), (⟨0, 65536⟩, ⟨15674, 65536⟩), (⟨0, 65536⟩, ⟨30292, 65536⟩), ⟨116730, 100000⟩, (some ⟨(.splitA0 ⟨2440781, 6390784⟩ .pruneDef (.splitA1 ⟨77707623, 127815680⟩ .pruneDef (.splitA0 ⟨44282741, 115034112⟩ .pruneDef (.splitA1 ⟨469946101, 766894080⟩ .pruneDef .keep)))), ⟨44282741, 115034112⟩, ⟨348683, 898704⟩, ⟨469946101, 766894080⟩, ⟨3700363, 5991360⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65493, 65536⟩, ⟨0, 1⟩), ⟨116717, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1797408⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨301772, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01445_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01445Box n6Chunk01445Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01446Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩

def n6Chunk01446Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65449, 65536⟩, ⟨0, 1⟩), ⟨115836, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 11982720⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨298743, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65454, 65536⟩, ⟨0, 1⟩), ⟨115139, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep)))) (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 2396544⟩, ⟨348683, 898704⟩, ⟨3700363, 11982720⟩, ⟨3700363, 5991360⟩, ⟨298569, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65832, 65536⟩, ⟨0, 1⟩), (⟨65240, 65536⟩, ⟨0, 1⟩), (⟨65472, 65536⟩, ⟨0, 1⟩), ⟨117368, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨2290997, 7988480⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 7988480⟩, ⟨2290997, 5991360⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨300596, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65478, 65536⟩, ⟨0, 1⟩), ⟨116686, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨300362, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01446_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01446Box n6Chunk01446Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01447Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01447Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01447_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01447Box n6Chunk01447Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01448Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01448Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩
    (.split 2 ⟨23, 256⟩
      (.split 0 ⟨2290997, 5991360⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneTangent []))
    (.split 2 ⟨23, 256⟩
      (.split 0 ⟨2290997, 5991360⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneTangent []))

theorem n6Chunk01448_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01448Box n6Chunk01448Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01449Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk01449Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01449_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01449Box n6Chunk01449Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01450Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01450Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01450_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01450Box n6Chunk01450Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01451Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01451Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneTangent [])
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk01451_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01451Box n6Chunk01451Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01452Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01452Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneTangent [])
      (.split 2 ⟨43, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65515, 65536⟩, ⟨0, 1⟩), ⟨118427, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨304727, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk01452_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01452Box n6Chunk01452Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01453Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk01453Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01453_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01453Box n6Chunk01453Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01454Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01454Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01454_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01454Box n6Chunk01454Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01455Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01455Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneTangent [])
      (.split 1 ⟨23, 1024⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65516, 65536⟩, ⟨0, 1⟩), ⟨118322, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨302384, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65510, 65536⟩, ⟨0, 1⟩), ⟨118284, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨303706, 100000⟩⟩), none⟩] (.pruneDef))))
    (.pruneTangent [])

theorem n6Chunk01455_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01455Box n6Chunk01455Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01456Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk01456Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩
    (.split 0 ⟨2290997, 5991360⟩
      (.pruneTangent [])
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65835, 65536⟩, ⟨0, 1⟩), (⟨65237, 65536⟩, ⟨0, 1⟩), (⟨65497, 65536⟩, ⟨0, 1⟩), ⟨118187, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨3700363, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨3700363, 7988480⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨3700363, 7988480⟩, ⟨3700363, 5991360⟩, ⟨302249, 100000⟩⟩), none⟩] (.pruneDef)))
    (.pruneTangent [])

theorem n6Chunk01456_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01456Box n6Chunk01456Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01457Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk01457Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01457_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01457Box n6Chunk01457Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01458Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨6671653, 17974080⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk01458Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65680, 65536⟩, ⟨0, 1⟩), (⟨65670, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110478, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep))) (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))) (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 71896320⟩, ⟨6671653, 17974080⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨191135, 100000⟩⟩), (some ⟨(.splitA0 ⟨6671653, 28758528⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨46701571, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨86731489, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨193477937, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65711, 65536⟩, ⟨0, 65536⟩), (⟨65710, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111830, 100000⟩, (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ .keep (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨393627527, 2300682240⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ .keep (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ .keep .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨273537773, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ .keep .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65710, 65536⟩, ⟨0, 65536⟩) ⟨111830, 100000⟩ 2749226829436014492099000563460066508407035814389147589265347742599853912097272844260154049237561503902285360453325163759924044393470313654728110805807321824366487034678310531801503616243649510981488060307476353813061436494291246762357075043848419236338434203706303343585662816353968676232340708251759181825622395627509665416441044423400871483416458782451964155885927779791658037572480000126368995655165911110520053397056623342220067069188153217308333448825523484238347525522673757393175458634690779833424506784428539333618250518491973077319633585920177355718211971651935375917615868579335403784125301133611894420902456780189233269614820641480292565875824)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65683, 65536⟩, ⟨0, 1⟩), (⟨65662, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110561, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep))) (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))) (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 71896320⟩, ⟨6671653, 17974080⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨192529, 100000⟩⟩), (some ⟨(.splitA0 ⟨6671653, 28758528⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨46701571, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨86731489, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨193477937, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65709, 65536⟩, ⟨0, 65536⟩), (⟨65708, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112072, 100000⟩, (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep) (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep) (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep))) (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨513717281, 2300682240⟩ .keep .keep) (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨198301, 100000⟩⟩), (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨273537773, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65724, 65536⟩, ⟨0, 65536⟩), (⟨65724, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112655, 100000⟩, (some ⟨(.splitA0 ⟨847299931, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep) (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .keep) (.splitA0 ⟨593777117, 3681091584⟩ .keep .keep))) (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep) (.splitA0 ⟨2128257307, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2114914001, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨3809513863, 18405457920⟩ .keep .keep) (.splitA0 ⟨3809513863, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨4650142141, 18405457920⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨199290, 100000⟩⟩), (some ⟨(.splitA0 ⟨847299931, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨2128257307, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2114914001, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨3809513863, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ .keep .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65724, 65536⟩, ⟨0, 65536⟩) ⟨112655, 100000⟩ 18629485632062264144629059032756490663198009009103597468106774635040119830978834563983739030433279788530162213983784291986700758246553130531890518006817114010003465887653756526912181801499825498353737754282255831602577571154771531218110716425413280404517128175344576999776507152373594259826734988307848148768853881698368561870433209822643962897146567693421695754570593643190888717842079319962373862953471549064468184780417937297508647227105613175089850525959975370782473310472779238449909041584538347018958441542281716432946419635744904584557052033792317368847965710847270673110774518883694893868996117876006103213907978887976403696752)

theorem n6Chunk01458_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01458Box n6Chunk01458Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01459Box : CellBox5To9 :=
  ⟨⟨6671653, 17974080⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk01459Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65679, 65536⟩, ⟨0, 1⟩), (⟨65668, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109742, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 71896320⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨11302427, 17974080⟩, ⟨161510, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨37247771, 287585280⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep (.splitA0 ⟨3386161, 38344704⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨16930805, 57517056⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨64337059, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 71896320⟩, ⟨64337059, 191723520⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65694, 65536⟩, ⟨0, 65536⟩), (⟨65693, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110569, 100000⟩, (some ⟨(.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨30475449, 255631360⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨382636193, 4601364480⟩ .pruneRho .keep) (.splitA0 ⟨382636193, 4601364480⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨714479971, 4601364480⟩ .keep .keep) (.splitA0 ⟨714479971, 4601364480⟩ .keep .keep))) (.splitA0 ⟨30475449, 255631360⟩ (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨382636193, 4601364480⟩ .pruneRho .keep) (.splitA0 ⟨382636193, 4601364480⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨714479971, 4601364480⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨606122819, 2300682240⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨348774583, 1533788160⟩ .keep .keep) (.splitA0 ⟨348774583, 1533788160⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨1378167527, 4601364480⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨606122819, 2300682240⟩ .pruneDef .pruneDef))), ⟨382636193, 4601364480⟩, ⟨64337059, 191723520⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨186862, 100000⟩⟩), (some ⟨(.splitA0 ⟨1926725609, 9202728960⟩ (.splitA1 ⟨11302427, 143792640⟩ .keep (.splitA0 ⟨179466533, 1227030528⟩ (.splitA1 ⟨11302427, 95861760⟩ .keep (.splitA0 ⟨4222542767, 36810915840⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨6545449213, 36810915840⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨5014904441, 18405457920⟩ (.splitA1 ⟨11302427, 287585280⟩ .keep (.splitA0 ⟨985372851, 4090101760⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨2238252421, 7362183168⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨382636193, 4601364480⟩, ⟨2238252421, 7362183168⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65710, 65536⟩, ⟨0, 65536⟩), (⟨65710, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111174, 100000⟩, (some ⟨(.splitA0 ⟨4750783883, 24540610560⟩ (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨20374530737, 147243663360⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨10872962971, 98162442240⟩ .keep .keep) (.splitA0 ⟨10872962971, 98162442240⟩ .keep .keep)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨9775846807, 58897465344⟩ .keep .keep) (.splitA0 ⟨9775846807, 58897465344⟩ .keep .keep))) (.splitA0 ⟨20374530737, 147243663360⟩ (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨10872962971, 98162442240⟩ .keep .keep) (.splitA0 ⟨10872962971, 98162442240⟩ .keep .keep)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨9775846807, 58897465344⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨36634875859, 147243663360⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨65139579157, 294487326720⟩ .keep .keep) (.splitA0 ⟨65139579157, 294487326720⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨9044436031, 32720814080⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨36634875859, 147243663360⟩ .pruneDef .pruneDef))), ⟨382636193, 4601364480⟩, ⟨2238252421, 7362183168⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨189368, 100000⟩⟩), (some ⟨(.splitA0 ⟨4750783883, 24540610560⟩ (.splitA1 ⟨11302427, 191723520⟩ .keep (.splitA0 ⟨20374530737, 147243663360⟩ .keep (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨9775846807, 58897465344⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨36634875859, 147243663360⟩ (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨65139579157, 294487326720⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ .keep .pruneDef)) (.splitA0 ⟨36634875859, 147243663360⟩ .pruneDef .pruneDef))), ⟨382636193, 4601364480⟩, ⟨2238252421, 7362183168⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65710, 65536⟩, ⟨0, 65536⟩) ⟨111174, 100000⟩ 12026496750553649199542475842542384021856745278928423572277799086511318638877445699225988015361843974020309105274047703023046761182427974875527869634273562704613250641900160989333270886318380039033409597701566752662147474585368775148520451738361625305163077500248910953706918897247187033366605677093757133588021423833215453725345341386254968021650231134043840059620544484891939559419281500371057078142265004036804530665917675279702234445853542014954727828354449741681804276552842880214641706155891892141704568817087055727145064544718273188922665097784770909366511292347747577640842943570057376905413278378989869426362015281939884610952568559788419400236813854033641591036459716236136968107050578296766711548549810545085323081777613688745616071744252376176)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65681, 65536⟩, ⟨0, 1⟩), (⟨65660, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109828, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 71896320⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨11302427, 17974080⟩, ⟨162961, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨37247771, 287585280⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 38344704⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 38344704⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨16930805, 57517056⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨64337059, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨64337059, 191723520⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65692, 65536⟩, ⟨0, 65536⟩), (⟨65691, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110829, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨57564737, 383447040⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨30475449, 255631360⟩ .keep .keep) (.splitA0 ⟨30475449, 255631360⟩ .keep .keep)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨138832601, 766894080⟩ .keep .keep) (.splitA0 ⟨138832601, 766894080⟩ .keep .keep))) (.splitA0 ⟨57564737, 383447040⟩ (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨30475449, 255631360⟩ .keep .keep) (.splitA0 ⟨30475449, 255631360⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨138832601, 766894080⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨104970991, 383447040⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨37247771, 153378816⟩ .keep .keep) (.splitA0 ⟨37247771, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨77881703, 255631360⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨64337059, 191723520⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨193074, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 191723520⟩ .keep (.splitA0 ⟨57564737, 383447040⟩ (.splitA1 ⟨11302427, 127815680⟩ .keep (.splitA0 ⟨30475449, 255631360⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨138832601, 766894080⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨104970991, 383447040⟩ (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨37247771, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨77881703, 255631360⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨77881703, 255631360⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65708, 65536⟩, ⟨0, 65536⟩), (⟨65709, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111424, 100000⟩, (some ⟨(.splitA0 ⟨301368329, 1533788160⟩ (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨145604923, 1022525440⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨707707649, 6135152640⟩ .keep .keep) (.splitA0 ⟨707707649, 6135152640⟩ .keep .keep)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1039551427, 6135152640⟩ .keep .keep) (.splitA0 ⟨1039551427, 6135152640⟩ .keep .keep))) (.splitA0 ⟨145604923, 1022525440⟩ (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨707707649, 6135152640⟩ .keep .keep) (.splitA0 ⟨707707649, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨1039551427, 6135152640⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨768658547, 3067576320⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨91426347, 409010176⟩ .keep .keep) (.splitA0 ⟨91426347, 409010176⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1703238983, 6135152640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨1703238983, 6135152640⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨194221, 100000⟩⟩), (some ⟨(.splitA0 ⟨748341581, 4090101760⟩ (.splitA1 ⟨11302427, 191723520⟩ .keep (.splitA0 ⟨3328596263, 24540610560⟩ (.splitA1 ⟨11302427, 127815680⟩ .keep (.splitA0 ⟨1831913101, 16360407040⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨7818645749, 49081221120⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨5651502709, 24540610560⟩ (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨2028310439, 9816244224⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ .keep .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨1703238983, 6135152640⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65724, 65536⟩, ⟨0, 65536⟩) ⟨111957, 100000⟩ 2749226829436014492099000563460066508407035814389147589265347742599853912097272844260154049237561503902285360453325163759924044393470343913819022375205196878160856572160372568951221587051822916369422674379791849953478201553443342345720623594723531630722344371718346739945264999699080939419131687461644481008585544948151114690586468335747154470842325581648885792430710614066542355277298107830293380672588269369465446130015743543767655017865880091847553694367224664540057880723469538138965949523878799837857416714670663246150201268118853062102227185446627828075368994542182790851846617516873971307566905873468661422441335799778322884044424116047647004785776)

theorem n6Chunk01459_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01459Box n6Chunk01459Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01460Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk01460Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65838, 65536⟩, ⟨0, 1⟩), (⟨65801, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109950, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨203830, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨3386161, 35948160⟩, ⟨77881703, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65943, 65536⟩, ⟨0, 65536⟩), (⟨65939, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112526, 100000⟩, (some ⟨(.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨159149567, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨3386161, 29122560⟩ .keep .keep) (.splitA0 ⟨3386161, 29122560⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep) (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep))) (.splitA0 ⟨159149567, 1150341120⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨3386161, 29122560⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨260734397, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨470676379, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨572261209, 2300682240⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3386161, 35948160⟩, ⟨77881703, 287585280⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨212232, 100000⟩⟩), (some ⟨(.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨159149567, 1150341120⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨3386161, 29122560⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨159149567, 1150341120⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨3386161, 29122560⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨369091549, 2300682240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨260734397, 1150341120⟩ (.splitA1 ⟨475129, 23965440⟩ .keep (.splitA0 ⟨470676379, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨572261209, 2300682240⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨260734397, 1150341120⟩ .pruneDef .pruneDef))), ⟨3386161, 35948160⟩, ⟨572261209, 2300682240⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65973, 65536⟩, ⟨0, 65536⟩), (⟨65976, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113102, 100000⟩, (some ⟨(.splitA0 ⟨788975513, 4601364480⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨1222404121, 9202728960⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨2089261337, 18405457920⟩ .pruneRho .keep) (.splitA0 ⟨2089261337, 18405457920⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨2800355147, 18405457920⟩ .keep .keep) (.splitA0 ⟨2800355147, 18405457920⟩ .keep .keep))) (.splitA0 ⟨1222404121, 9202728960⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2089261337, 18405457920⟩ .pruneRho .keep) (.splitA0 ⟨2089261337, 18405457920⟩ .pruneRho .pruneDef)) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2800355147, 18405457920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨1933497931, 9202728960⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨3511448957, 18405457920⟩ .keep .keep) (.splitA0 ⟨3511448957, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨4222542767, 18405457920⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨1933497931, 9202728960⟩ .pruneDef .pruneDef))), ⟨2089261337, 18405457920⟩, ⟨572261209, 2300682240⟩, ⟨0, 1⟩, ⟨475129, 7988480⟩, ⟨222309, 100000⟩⟩), (some ⟨(.splitA0 ⟨6667351009, 36810915840⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨10845873683, 73621831680⟩ (.splitA1 ⟨1425387, 31953920⟩ .keep (.splitA0 ⟨19202919031, 147243663360⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 31953920⟩ (.splitA0 ⟨24180575701, 147243663360⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨15823530353, 73621831680⟩ (.splitA1 ⟨475129, 31953920⟩ .keep (.splitA0 ⟨369091549, 1863843840⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 31953920⟩ (.splitA0 ⟨34135889041, 147243663360⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨15823530353, 73621831680⟩ .pruneDef .pruneDef))), ⟨2089261337, 18405457920⟩, ⟨34135889041, 147243663360⟩, ⟨0, 1⟩, ⟨475129, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66000, 65536⟩, ⟨0, 65536⟩) ⟨113587, 100000⟩ 25357141861591050302223112212349453658965646661544713127836243809956758253604954612006195336838823235563952088545150720666466311682378065023958507827832350121831650303049637064109157732741216700455730056936689743595935317272349806912806765843368423284422099909934810452791337635837436019838516243770064710228436754078947522993244039414363063642888392885598645536701627708675160818227815427931483824411100711562532948871339995284274074284732765616297827365068393310028898479584566093614223173130216356845749011080256731932722049176294168197610514461792634618032165842092945313005486375842549649656818815543460466407253077416867315182568456962253421804757083706773328891837552

theorem n6Chunk01460_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01460Box n6Chunk01460Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01461Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk01461Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65688, 65536⟩, ⟨0, 1⟩), (⟨65645, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110653, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep))) (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))) (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 71896320⟩, ⟨6671653, 17974080⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨193520, 100000⟩⟩), (some ⟨(.splitA0 ⟨6671653, 28758528⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨46701571, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨86731489, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨193477937, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65706, 65536⟩, ⟨0, 65536⟩), (⟨65704, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112304, 100000⟩, (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep) (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep) (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep))) (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨393627527, 2300682240⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨513717281, 2300682240⟩ .keep .keep) (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨199565, 100000⟩⟩), (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨273537773, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65720, 65536⟩, ⟨0, 65536⟩), (⟨65721, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112950, 100000⟩, (some ⟨(.splitA0 ⟨847299931, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep) (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .keep) (.splitA0 ⟨593777117, 3681091584⟩ .keep .keep))) (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep) (.splitA0 ⟨2128257307, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2114914001, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨3809513863, 18405457920⟩ .keep .keep) (.splitA0 ⟨3809513863, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨4650142141, 18405457920⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨200586, 100000⟩⟩), (some ⟨(.splitA0 ⟨847299931, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨2128257307, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2114914001, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨3809513863, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ .keep .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65720, 65536⟩, ⟨0, 65536⟩) ⟨112950, 100000⟩ 18629485632062264144629059032756490663198009009103597468106774635040119830978834563983739030433279788530162213983784291986700758246553335578594930916938944129955557771281316221797207433001389712931420229141214643926020441513068259034552807172068513723778766148235949354059575398136894401018839721295859279095340447667419925899399466097233090522958737102377578031431425645643389591097193499543634300719812813052175810824631979680884173453810392740420724583751387482488720887897680916023657694289690881461063656873318999421757960973001122713650300303629468897883785428267447504736562269511243490230749484635218363757222008806555747449968)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65686, 65536⟩, ⟨0, 1⟩), (⟨65644, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110017, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 71896320⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨11302427, 17974080⟩, ⟨164069, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨37247771, 287585280⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 38344704⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 38344704⟩ .pruneRho .pruneDef)) (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨16930805, 57517056⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨64337059, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨64337059, 191723520⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65689, 65536⟩, ⟨0, 65536⟩), (⟨65688, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111008, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨57564737, 383447040⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨30475449, 255631360⟩ .keep .keep) (.splitA0 ⟨30475449, 255631360⟩ .keep .keep)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨138832601, 766894080⟩ .keep .keep) (.splitA0 ⟨138832601, 766894080⟩ .keep .keep))) (.splitA0 ⟨57564737, 383447040⟩ (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨30475449, 255631360⟩ .keep .keep) (.splitA0 ⟨30475449, 255631360⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨138832601, 766894080⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨104970991, 383447040⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨37247771, 153378816⟩ .keep .keep) (.splitA0 ⟨37247771, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨77881703, 255631360⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨64337059, 191723520⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨194350, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 143792640⟩ .keep (.splitA0 ⟨57564737, 383447040⟩ (.splitA1 ⟨11302427, 95861760⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨104970991, 383447040⟩ (.splitA1 ⟨11302427, 287585280⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨77881703, 255631360⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨77881703, 255631360⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65704, 65536⟩, ⟨0, 65536⟩), (⟨65706, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111677, 100000⟩, (some ⟨(.splitA0 ⟨301368329, 1533788160⟩ (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨145604923, 1022525440⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨707707649, 6135152640⟩ .keep .keep) (.splitA0 ⟨707707649, 6135152640⟩ .keep .keep)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1039551427, 6135152640⟩ .keep .keep) (.splitA0 ⟨1039551427, 6135152640⟩ .keep .keep))) (.splitA0 ⟨145604923, 1022525440⟩ (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨707707649, 6135152640⟩ .keep .keep) (.splitA0 ⟨707707649, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨1039551427, 6135152640⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨768658547, 3067576320⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨91426347, 409010176⟩ .keep .keep) (.splitA0 ⟨91426347, 409010176⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1703238983, 6135152640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨1703238983, 6135152640⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨195530, 100000⟩⟩), (some ⟨(.splitA0 ⟨748341581, 4090101760⟩ (.splitA1 ⟨11302427, 191723520⟩ .keep (.splitA0 ⟨3328596263, 24540610560⟩ (.splitA1 ⟨11302427, 127815680⟩ .keep (.splitA0 ⟨1831913101, 16360407040⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨7818645749, 49081221120⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨5651502709, 24540610560⟩ (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨2028310439, 9816244224⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ .keep .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨1703238983, 6135152640⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65720, 65536⟩, ⟨0, 65536⟩) ⟨112270, 100000⟩ 25357141861591050302223112212349453658965646661544713127836243809956758253604954612006195336838823235563952088545150720666466311682378065023958507827832350121831650303049637063508434965906518844478864005048762883594562289851698165430833952249295125744707287113311786138191049367505543343083855306139226408613563517536020187770505421078726829839876877253635580850579445009857193347168946535637408268309476063369665431762157422202301761000255284148929054147821295003975797869657754393592453754590259324714581306691723091077331293314009897133624467636439127915186935376565799020516918856030932270009129632982134305817348592932370517798693877798342934416089742561154128750148720)

theorem n6Chunk01461_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01461Box n6Chunk01461Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01462Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk01462Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65847, 65536⟩, ⟨0, 1⟩), (⟨65773, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110190, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨206422, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨3386161, 35948160⟩, ⟨77881703, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65939, 65536⟩, ⟨0, 65536⟩), (⟨65932, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113022, 100000⟩, (some ⟨(.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨159149567, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨3386161, 29122560⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 29122560⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep) (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep))) (.splitA0 ⟨159149567, 1150341120⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨3386161, 29122560⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨260734397, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨470676379, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨572261209, 2300682240⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 29122560⟩, ⟨572261209, 2300682240⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨225814, 100000⟩⟩), (some ⟨(.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨687390683, 4601364480⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨1222404121, 9202728960⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨2292430997, 18405457920⟩ .pruneRho .keep) (.splitA0 ⟨2292430997, 18405457920⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨2597185487, 18405457920⟩ .keep .keep) (.splitA0 ⟨2597185487, 18405457920⟩ .keep .keep))) (.splitA0 ⟨1222404121, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2292430997, 18405457920⟩ .pruneRho .keep) (.splitA0 ⟨2292430997, 18405457920⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2597185487, 18405457920⟩ .keep .keep) (.splitA0 ⟨2597185487, 18405457920⟩ .keep .keep)))) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨1527158611, 9202728960⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨2901939977, 18405457920⟩ .keep .keep) (.splitA0 ⟨2901939977, 18405457920⟩ .keep .keep)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨3206694467, 18405457920⟩ .keep .keep) (.splitA0 ⟨3206694467, 18405457920⟩ .keep .keep))) (.splitA0 ⟨1527158611, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2901939977, 18405457920⟩ .keep .keep) (.splitA0 ⟨2901939977, 18405457920⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨3206694467, 18405457920⟩ .pruneDef .pruneDef) .pruneDef)))) (.splitA0 ⟨687390683, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨1222404121, 9202728960⟩ (.splitA1 ⟨475129, 9586176⟩ (.splitA0 ⟨2292430997, 18405457920⟩ .pruneRho .keep) .pruneDef) .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨992145173, 4601364480⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨1831913101, 9202728960⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨3511448957, 18405457920⟩ .keep .keep) (.splitA0 ⟨3511448957, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨3816203447, 18405457920⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨2136667591, 9202728960⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨2292430997, 18405457920⟩, ⟨3816203447, 18405457920⟩, ⟨0, 1⟩, ⟨475129, 9586176⟩, ⟨234327, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66038, 65536⟩, ⟨0, 65536⟩), (⟨66050, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114939, 100000⟩, (some ⟨(.splitA0 ⟨1527158611, 9202728960⟩ (.splitA1 ⟨475129, 19172352⟩ (.splitA0 ⟨5346748219, 36810915840⟩ (.splitA1 ⟨475129, 38344704⟩ (.splitA0 ⟨9931610213, 73621831680⟩ .keep .keep) (.splitA0 ⟨9931610213, 73621831680⟩ .keep .keep)) (.splitA1 ⟨475129, 38344704⟩ (.splitA0 ⟨11455382663, 73621831680⟩ .keep .keep) (.splitA0 ⟨11455382663, 73621831680⟩ .keep .keep))) (.splitA0 ⟨5346748219, 36810915840⟩ (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨9931610213, 73621831680⟩ .keep .keep) (.splitA0 ⟨9931610213, 73621831680⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨11455382663, 73621831680⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨475129, 19172352⟩ (.splitA0 ⟨6870520669, 36810915840⟩ (.splitA1 ⟨475129, 38344704⟩ (.splitA0 ⟨12979155113, 73621831680⟩ .keep .keep) (.splitA0 ⟨12979155113, 73621831680⟩ .keep .keep)) (.splitA1 ⟨475129, 38344704⟩ (.splitA0 ⟨14502927563, 73621831680⟩ .keep .keep) (.splitA0 ⟨14502927563, 73621831680⟩ .pruneDef .pruneDef))) (.splitA0 ⟨6870520669, 36810915840⟩ .pruneDef .pruneDef))), ⟨2292430997, 18405457920⟩, ⟨3816203447, 18405457920⟩, ⟨0, 1⟩, ⟨475129, 9586176⟩, ⟨233606, 100000⟩⟩), (some ⟨(.splitA0 ⟨1527158611, 9202728960⟩ (.splitA1 ⟨475129, 19172352⟩ .keep (.splitA0 ⟨5346748219, 36810915840⟩ (.splitA1 ⟨475129, 12781568⟩ .keep (.splitA0 ⟨9931610213, 73621831680⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨11455382663, 73621831680⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 19172352⟩ (.splitA0 ⟨6870520669, 36810915840⟩ (.splitA1 ⟨475129, 38344704⟩ .keep (.splitA0 ⟨12979155113, 73621831680⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 38344704⟩ (.splitA0 ⟨14502927563, 73621831680⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2292430997, 18405457920⟩, ⟨14502927563, 73621831680⟩, ⟨0, 1⟩, ⟨475129, 12781568⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66059, 65536⟩, ⟨0, 65536⟩) ⟨115328, 100000⟩ 362286167834431555773893384858633492023725603735934199095024496470613558220040382973132056904871840798356234276962029147501253103309777086927270349368387620491161963382006112052005835509719884250488545983342453858538736718707091490021133280953936432455626097706226855166159881453483579949084068286547414496432046673501956892446992163288140931518970665069032343709619956751485681473786338009117887246518754980647071104878118776829795305755833318186179579657192494663409000048098018885273597693903175314906244877394115354401573275778846291796729422868105892331913612107808208

theorem n6Chunk01462_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01462Box n6Chunk01462Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01463Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨2290997, 5991360⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk01463Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65677, 65536⟩, ⟨0, 1⟩), (⟨65667, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109099, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep))) (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))) (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨160514, 100000⟩⟩), (some ⟨(.splitA0 ⟨6872991, 31953920⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨25200967, 191723520⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep (.splitA0 ⟨2290997, 25563136⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨11454985, 38344704⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨43528943, 127815680⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65692, 65536⟩, ⟨0, 65536⟩), (⟨65692, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109858, 100000⟩, (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep) (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep) (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep))) (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep) (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨235972691, 1022525440⟩ .keep .keep) (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨410088463, 1533788160⟩ .pruneDef .pruneDef))), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨164809, 100000⟩⟩), (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ .keep (.splitA0 ⟨61856919, 511262720⟩ .keep (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ .keep (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65712, 65536⟩, ⟨0, 65536⟩), (⟨65711, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110548, 100000⟩, (some ⟨(.splitA0 ⟨359686529, 2045050880⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨130586829, 1636040704⟩ .keep .keep) (.splitA0 ⟨130586829, 1636040704⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .keep) (.splitA0 ⟨3530426377, 24540610560⟩ .keep .keep))) (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨130586829, 1636040704⟩ .keep .keep) (.splitA0 ⟨130586829, 1636040704⟩ .keep .keep)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨588786229, 2454061056⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨5102050319, 24540610560⟩ .keep .keep) (.splitA0 ⟨5102050319, 24540610560⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨2224558087, 8180203520⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨588786229, 2454061056⟩ .pruneDef .pruneDef))), ⟨2290997, 47930880⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨166775, 100000⟩⟩), (some ⟨(.splitA0 ⟨359686529, 2045050880⟩ (.splitA1 ⟨5600879, 71896320⟩ .keep (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 47930880⟩ .keep (.splitA0 ⟨130586829, 1636040704⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨588786229, 2454061056⟩ (.splitA1 ⟨5600879, 143792640⟩ .keep (.splitA0 ⟨5102050319, 24540610560⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ .keep .pruneDef)) (.splitA0 ⟨588786229, 2454061056⟩ .pruneDef .pruneDef))), ⟨2290997, 47930880⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65712, 65536⟩, ⟨0, 65536⟩) ⟨110548, 100000⟩ 16369619120181483991425860402532908472821705464092700984765083012044633868950852650165229556267313166308575082446555894213028424279137875987366692706000797737551895685783814499759584471384787480921450892264153757314336572505436489126358187873373960351957138162306312448269073222920303901165242662460588304044993343092020117877847879998172480273162536063559585335419183298921559486058183167114436539515060159491366821145001382782115169501141549488770372414874229285088064541828344436658860409806758089926116384157256391352827783768902153073132842167242376941784483925712012302792130819534783825151824501793640755919438883290536084966777270370539345921936390933537502551113465755366914264943870554362222090795695987928435949091946807896660244735220469283744585779029451284871082785584331177161840)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65679, 65536⟩, ⟨0, 1⟩), (⟨65659, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109185, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep))) (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))) (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨161963, 100000⟩⟩), (some ⟨(.splitA0 ⟨6872991, 31953920⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨25200967, 191723520⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep (.splitA0 ⟨2290997, 25563136⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨11454985, 38344704⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨43528943, 127815680⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65691, 65536⟩, ⟨0, 65536⟩), (⟨65690, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110128, 100000⟩, (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep) (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep) (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep))) (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep) (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨235972691, 1022525440⟩ .keep .keep) (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨166525, 100000⟩⟩), (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ .keep (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 47930880⟩ .keep (.splitA0 ⟨258882661, 3067576320⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ .keep (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65710, 65536⟩, ⟨0, 65536⟩), (⟨65709, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110808, 100000⟩, (some ⟨(.splitA0 ⟨359686529, 2045050880⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .keep) (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .keep) (.splitA0 ⟨3530426377, 24540610560⟩ .keep .keep))) (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .keep) (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨588786229, 2454061056⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨5102050319, 24540610560⟩ .keep .keep) (.splitA0 ⟨5102050319, 24540610560⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨2224558087, 8180203520⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨588786229, 2454061056⟩ .pruneDef .pruneDef))), ⟨130586829, 1636040704⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨186640, 100000⟩⟩), (some ⟨(.splitA0 ⟨9418288667, 49081221120⟩ (.splitA1 ⟨5600879, 95861760⟩ .keep (.splitA0 ⟨13335893537, 98162442240⟩ .keep (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨10724156957, 65441628160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨8112420377, 32720814080⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨8634767693, 39264976896⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨54175206059, 196324884480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨130586829, 1636040704⟩, ⟨54175206059, 196324884480⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65726, 65536⟩, ⟨0, 65536⟩) ⟨111458, 100000⟩ 34514353004048857540407887756372856286091691077958860242781920992859474571208165697627781141119245854758302693074527574000280970150761300867120962119341480984567212172058165235057879868404512353658755846678554559528530848507890477706787003725649971631701694147662667254504574003427366089815659762575211129863098837300904726722074518210761233862271173874786999575524895204366148337244720249539231207941692231510051811877376743732032363556524540274443297052160752709979272492051926522994961265394413981572089384447325677902667381628761075209992796339196160312881249762894553644745980650091096521537059670325580734748513798637735696078838168383317461291038425996529003399314302487098577291011869619633325559990547568)

theorem n6Chunk01463_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01463Box n6Chunk01463Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01464Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk01464Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65675, 65536⟩, ⟨0, 1⟩), (⟨65665, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108463, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨159697, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨6624977, 19172352⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65691, 65536⟩, ⟨0, 65536⟩), (⟨65691, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109240, 100000⟩, (some ⟨(.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨3138147, 25563136⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨39401179, 460136448⟩ .keep .keep) (.splitA0 ⟨39401179, 460136448⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨73572113, 460136448⟩ .keep .keep) (.splitA0 ⟨73572113, 460136448⟩ .keep .keep))) (.splitA0 ⟨3138147, 25563136⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨39401179, 460136448⟩ .keep .keep) (.splitA0 ⟨39401179, 460136448⟩ .keep .keep)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨73572113, 460136448⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨62414257, 230068224⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨35914349, 153378816⟩ .keep .keep) (.splitA0 ⟨35914349, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨141913981, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨141913981, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨163913, 100000⟩⟩), (some ⟨(.splitA0 ⟨54743231, 306757632⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨208861117, 1840545792⟩ .keep (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨537320503, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨448057655, 1840545792⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨776517041, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨141913981, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65711, 65536⟩, ⟨0, 65536⟩), (⟨65710, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109946, 100000⟩, (some ⟨(.splitA0 ⟨54743231, 306757632⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨208861117, 1840545792⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨33124885, 409010176⟩ .keep .keep) (.splitA0 ⟨33124885, 409010176⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨537320503, 3681091584⟩ .keep .keep) (.splitA0 ⟨537320503, 3681091584⟩ .keep .keep))) (.splitA0 ⟨208861117, 1840545792⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 409010176⟩ .keep .keep) (.splitA0 ⟨33124885, 409010176⟩ .keep .keep)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨537320503, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨448057655, 1840545792⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨776517041, 3681091584⟩ .keep .keep) (.splitA0 ⟨776517041, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨338571193, 1227030528⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨141913981, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨165841, 100000⟩⟩), (some ⟨(.splitA0 ⟨54743231, 306757632⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨208861117, 1840545792⟩ (.splitA1 ⟨3700363, 31953920⟩ .keep (.splitA0 ⟨33124885, 409010176⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨537320503, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨448057655, 1840545792⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨776517041, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨141913981, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65711, 65536⟩, ⟨0, 65536⟩) ⟨109946, 100000⟩ 6932803364398834626386107851387402309412272767520257928623060897249043741082775290794974427051508579631818764872927030986356646907274287543327479337516904872709427375497639284850202043240983918435806664096306902064379629233375974355844477698399949515057085884673825140919568667820633758182951801568610378095765977003874508915385398779288951692018173079692989274754270951435840306057276179512259309129476679274247164687694500924881018290267388452651061823898767755853784434625270666287532205389919096372925487938944865722942714238214013988674774990550292899898828792599249280792600820565137656067547393305293276710567860809494091920416612962435043432984512752863291839022344135560096039279286199380627783752579738034329057522260731856419772176745770190541991389067629393008)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65678, 65536⟩, ⟨0, 1⟩), (⟨65657, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108551, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨161143, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨6624977, 19172352⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65689, 65536⟩, ⟨0, 65536⟩), (⟨65689, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109517, 100000⟩, (some ⟨(.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨3138147, 25563136⟩ .keep (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨73572113, 460136448⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨62414257, 230068224⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨35914349, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨141913981, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨141913981, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨54743231, 306757632⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨208861117, 1840545792⟩ (.splitA1 ⟨3700363, 31953920⟩ .keep (.splitA0 ⟨33124885, 409010176⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨537320503, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨448057655, 1840545792⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨776517041, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨141913981, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65709, 65536⟩, ⟨0, 65536⟩) ⟨110213, 100000⟩ 6932803364398834626386107851387402309412272767520257928623060897249043741082775290794974427051508579631818764872927030986356646907274287543327479337516904872709427375497639284850202043240983918435806664096306902064379629233375984358613278440629120023710226062615969242182890817875154233698966182794494748361244334898773609115327173745416496911028041906051754339383060680992190377209407529116813546862917338021656308986132309401521191247924674977564676381735098891356168307919883825880394181575182814917678623250838188416584914459361395018812436286587379321765442859841600813190014620396853442313238365664212382514213694375030347226114614036904969940880768609408580516738266962195901755727946379321957728406240129520162882781315211432171152319096964097301872581893611156592)

theorem n6Chunk01464_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01464Box n6Chunk01464Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01465Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk01465Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65831, 65536⟩, ⟨0, 1⟩), (⟨65794, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108770, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨203316, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨8019709, 28758528⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨348683, 3594816⟩, ⟨8019709, 28758528⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65938, 65536⟩, ⟨0, 65536⟩), (⟨65935, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111237, 100000⟩, (some ⟨(.splitA0 ⟨10809173, 57517056⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨16388101, 115034112⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨348683, 2912256⟩ .keep .keep) (.splitA0 ⟨348683, 2912256⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨38006447, 230068224⟩ .keep .keep) (.splitA0 ⟨38006447, 230068224⟩ .keep .pruneDef))) (.splitA0 ⟨16388101, 115034112⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨348683, 2912256⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨26848591, 115034112⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨48466937, 230068224⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨58927427, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 3594816⟩, ⟨58927427, 230068224⟩, ⟨0, 1⟩, ⟨5600879, 71896320⟩, ⟨211479, 100000⟩⟩), (some ⟨(.splitA0 ⟨81243139, 460136448⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨125874563, 920272896⟩ .keep (.splitA1 ⟨5600879, 287585280⟩ .keep (.splitA0 ⟨288360841, 1840545792⟩ .keep (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨613333397, 3681091584⟩ .pruneDef .pruneDef))))) (.splitA0 ⟨125874563, 920272896⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨215137411, 1840545792⟩ .keep (.splitA1 ⟨5600879, 115034112⟩ .keep (.splitA0 ⟨466886537, 3681091584⟩ .pruneDef .pruneDef))) (.splitA0 ⟨215137411, 1840545792⟩ (.splitA1 ⟨39206153, 575170560⟩ (.splitA0 ⟨393663107, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨288360841, 1840545792⟩ (.splitA1 ⟨5600879, 115034112⟩ (.splitA0 ⟨540109967, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨199097993, 920272896⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨361584271, 1840545792⟩ .keep (.splitA1 ⟨5600879, 575170560⟩ .keep (.splitA0 ⟨759780257, 3681091584⟩ .pruneDef .pruneDef))) (.splitA0 ⟨361584271, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨686556827, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨434807701, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨833003687, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 3594816⟩, ⟨199097993, 920272896⟩, ⟨0, 1⟩, ⟨5600879, 95861760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66038, 65536⟩, ⟨0, 65536⟩), (⟨66041, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113008, 100000⟩, (some ⟨(.splitA0 ⟨288360841, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨466886537, 3681091584⟩ (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨823937929, 7362183168⟩ .keep .keep) (.splitA0 ⟨823937929, 7362183168⟩ .keep .keep)) (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨1043608219, 7362183168⟩ .keep .keep) (.splitA0 ⟨1043608219, 7362183168⟩ .keep .keep))) (.splitA0 ⟨466886537, 3681091584⟩ (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨823937929, 7362183168⟩ .keep .keep) (.splitA0 ⟨823937929, 7362183168⟩ .keep .keep)) (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨1043608219, 7362183168⟩ .keep .keep) (.splitA0 ⟨1043608219, 7362183168⟩ .keep .pruneDef)))) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨686556827, 3681091584⟩ (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨1263278509, 7362183168⟩ .keep .keep) (.splitA0 ⟨1263278509, 7362183168⟩ .keep .keep)) (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨1482948799, 7362183168⟩ .keep .keep) (.splitA0 ⟨1482948799, 7362183168⟩ .pruneDef .pruneDef))) (.splitA0 ⟨686556827, 3681091584⟩ (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨1263278509, 7362183168⟩ .keep .pruneDef) .pruneDef) .pruneDef))), ⟨348683, 3594816⟩, ⟨199097993, 920272896⟩, ⟨0, 1⟩, ⟨5600879, 95861760⟩, ⟨214301, 100000⟩⟩), (some ⟨(.splitA0 ⟨288360841, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨466886537, 3681091584⟩ .keep (.splitA1 ⟨5600879, 127815680⟩ .keep (.splitA0 ⟨1043608219, 7362183168⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨686556827, 3681091584⟩ .keep (.splitA1 ⟨5600879, 383447040⟩ .keep .pruneDef)) (.splitA0 ⟨686556827, 3681091584⟩ .pruneDef .pruneDef))), ⟨348683, 3594816⟩, ⟨199097993, 920272896⟩, ⟨0, 1⟩, ⟨5600879, 95861760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66038, 65536⟩, ⟨0, 65536⟩) ⟨113008, 100000⟩ 1584821366349440643888944513271840853685352916346544570489765238122297390850309663250387208552426452222747005534071517823209111480805380491916763001065315914901710844629781545910902267001249083515299437704501197326796484653869504898500880390703544654865064653205521956113308420311427785772954766983924498868234729999539331046321115170528465430451772703314799910962678813639452626021325735604902431939567474349462465959553930351334243095633128249449444957650366158619216316340733629827734264564017629593720903043301061927621522118245256501554749581919931389811481798461249160305813312809375730846385406783929115863782507456000160495568298159554271159943228637201394648841328

theorem n6Chunk01465_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01465Box n6Chunk01465Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01466Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨2290997, 5991360⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk01466Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65685, 65536⟩, ⟨0, 1⟩), (⟨65642, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109289, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep))) (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))) (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨163067, 100000⟩⟩), (some ⟨(.splitA0 ⟨6872991, 31953920⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨25200967, 191723520⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep (.splitA0 ⟨2290997, 25563136⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨11454985, 38344704⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨43528943, 127815680⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65687, 65536⟩, ⟨0, 65536⟩), (⟨65686, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110402, 100000⟩, (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep) (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep) (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep))) (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep) (.splitA0 ⟨258882661, 3067576320⟩ .keep .keep)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨235972691, 1022525440⟩ .keep .keep) (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨410088463, 1533788160⟩ .pruneDef .pruneDef))), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨167906, 100000⟩⟩), (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ .keep (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 47930880⟩ .keep (.splitA0 ⟨258882661, 3067576320⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ .keep (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65707, 65536⟩, ⟨0, 65536⟩), (⟨65705, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111064, 100000⟩, (some ⟨(.splitA0 ⟨359686529, 2045050880⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .keep) (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .keep) (.splitA0 ⟨3530426377, 24540610560⟩ .keep .keep))) (.splitA0 ⟨1372307203, 12270305280⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .keep) (.splitA0 ⟨130586829, 1636040704⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨3530426377, 24540610560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨588786229, 2454061056⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨5102050319, 24540610560⟩ .keep .keep) (.splitA0 ⟨5102050319, 24540610560⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨2224558087, 8180203520⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨588786229, 2454061056⟩ .pruneDef .pruneDef))), ⟨130586829, 1636040704⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨187935, 100000⟩⟩), (some ⟨(.splitA0 ⟨9418288667, 49081221120⟩ (.splitA1 ⟨5600879, 95861760⟩ .keep (.splitA0 ⟨13335893537, 98162442240⟩ .keep (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨10724156957, 65441628160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨8112420377, 32720814080⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨8634767693, 39264976896⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨54175206059, 196324884480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨130586829, 1636040704⟩, ⟨54175206059, 196324884480⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65723, 65536⟩, ⟨0, 65536⟩) ⟨111707, 100000⟩ 3742053650892136755979297855998807194809076766919186891140660624576123120637646736651408254717339599841597338881271849000956822621548271973862188810428563192337484070395241952369237024188016233780514276019427692872668747481160239868745814983285198537402254267857049834517960906076895303979947999339516482951191753308782260130729148115275969852953157220550353064676865252927854576783222072997528137703419074422797442095736886892619603648563498975756694134965785017276030900082449561271615767407796707527104641114890486756551646400769309845336326968729059389561414460400700437519540067007067718776464164320103236404534605129525519772168091075418296007978004379536060373243293684130876725394764912

theorem n6Chunk01466_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01466Box n6Chunk01466Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01467Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk01467Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65680, 65536⟩, ⟨0, 1⟩), (⟨65649, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108737, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨162590, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65710, 65536⟩, ⟨0, 65536⟩), (⟨65709, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110552, 100000⟩, (some ⟨(.splitA0 ⟨10111807, 57517056⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨18480199, 230068224⟩ .keep .keep) (.splitA0 ⟨18480199, 230068224⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .keep) (.splitA0 ⟨33124885, 230068224⟩ .keep .keep))) (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨18480199, 230068224⟩ .keep .keep) (.splitA0 ⟨18480199, 230068224⟩ .keep .keep)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨47769571, 230068224⟩ .keep .keep) (.splitA0 ⟨47769571, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨62414257, 230068224⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨348683, 1456128⟩ .pruneDef .pruneDef))), ⟨348683, 7189632⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨169567, 100000⟩⟩), (some ⟨(.splitA0 ⟨10111807, 57517056⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 31953920⟩ .keep (.splitA0 ⟨18480199, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨47769571, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨62414257, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨62414257, 230068224⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65730, 65536⟩, ⟨0, 65536⟩), (⟨65728, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111172, 100000⟩, (some ⟨(.splitA0 ⟨73572113, 460136448⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨95887825, 920272896⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨140519249, 1840545792⟩ .keep .keep) (.splitA0 ⟨140519249, 1840545792⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨243032051, 1840545792⟩ .keep .keep) (.splitA0 ⟨243032051, 1840545792⟩ .keep .keep))) (.splitA0 ⟨95887825, 920272896⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨140519249, 1840545792⟩ .keep .keep) (.splitA0 ⟨140519249, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨243032051, 1840545792⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨198400627, 920272896⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨345544853, 1840545792⟩ .keep .keep) (.splitA0 ⟨345544853, 1840545792⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨448057655, 1840545792⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨62414257, 230068224⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨171352, 100000⟩⟩), (some ⟨(.splitA0 ⟨73572113, 460136448⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨95887825, 920272896⟩ (.splitA1 ⟨3700363, 31953920⟩ .keep (.splitA0 ⟨140519249, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨243032051, 1840545792⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨198400627, 920272896⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨345544853, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨62414257, 230068224⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65730, 65536⟩, ⟨0, 65536⟩) ⟨111172, 100000⟩ 99051335396840040243059032079490053355334557271659035655610327382643586928144353953149200534526653263921687845879469863950569467550335735637157789417409573123839173393905506599024568307957500945638157404026367025596880030026498116667805189539198274705403220707228854003405515654674830081206746458295695340765498803614447307884584117615095773185861815169586581711735460038658029376518489825766992399970125918863474913210300758530455155510985459889341365587809287970111207603482768835282397984584035074144984654495584368345385039648844956323033920549734678806395998859104364166391789509093970688206965369697104163109375841863249603697359220555531753429447096472302255436912)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65683, 65536⟩, ⟨0, 1⟩), (⟨65641, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108823, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨164039, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65709, 65536⟩, ⟨0, 65536⟩), (⟨65707, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110813, 100000⟩, (some ⟨(.splitA0 ⟨10111807, 57517056⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨18480199, 230068224⟩ .keep .keep) (.splitA0 ⟨18480199, 230068224⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .keep) (.splitA0 ⟨33124885, 230068224⟩ .keep .keep))) (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨18480199, 230068224⟩ .keep .keep) (.splitA0 ⟨18480199, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨47769571, 230068224⟩ .keep .keep) (.splitA0 ⟨47769571, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨62414257, 230068224⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨348683, 1456128⟩ .pruneDef .pruneDef))), ⟨348683, 7189632⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨171321, 100000⟩⟩), (some ⟨(.splitA0 ⟨10111807, 57517056⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 31953920⟩ .keep (.splitA0 ⟨18480199, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep (.splitA0 ⟨47769571, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨62414257, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨62414257, 230068224⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65729, 65536⟩, ⟨0, 65536⟩), (⟨65726, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111424, 100000⟩, (some ⟨(.splitA0 ⟨73572113, 460136448⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨95887825, 920272896⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨140519249, 1840545792⟩ .pruneRho .keep) (.splitA0 ⟨140519249, 1840545792⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨243032051, 1840545792⟩ .keep .keep) (.splitA0 ⟨243032051, 1840545792⟩ .keep .keep))) (.splitA0 ⟨95887825, 920272896⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨140519249, 1840545792⟩ .pruneRho .keep) (.splitA0 ⟨140519249, 1840545792⟩ .pruneRho .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨243032051, 1840545792⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨198400627, 920272896⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨345544853, 1840545792⟩ .keep .keep) (.splitA0 ⟨345544853, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨448057655, 1840545792⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨140519249, 1840545792⟩, ⟨62414257, 230068224⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨188334, 100000⟩⟩), (some ⟨(.splitA0 ⟨639833305, 3681091584⟩ (.splitA1 ⟨3700363, 63907840⟩ .keep (.splitA0 ⟨920871803, 7362183168⟩ (.splitA1 ⟨11101089, 127815680⟩ .keep (.splitA0 ⟨1482948799, 14724366336⟩ .keep .pruneDef)) (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨2200538413, 14724366336⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨1638461417, 7362183168⟩ (.splitA1 ⟨3700363, 127815680⟩ .keep (.splitA0 ⟨2918128027, 14724366336⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨3635717641, 14724366336⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨140519249, 1840545792⟩, ⟨3635717641, 14724366336⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65744, 65536⟩, ⟨0, 65536⟩) ⟨112034, 100000⟩ 671197956405276975610107559438492799904061478122350485660485288720667459008123252993201672177139039038643886829424918462437737979133128436945179171923679924500674659256545572572835236997977247217111750678602409894940952444516654527874336733062993902928333774731865858147435530909607009460698887899207921038030471897088775443715873302878511689073661415135963968442380025390242530589372307254721184714403097207086010242701359606129643101054691760081493618404984836823606406227922794172584655781507996107335987347812770056311863262572949472680496108651481026179418012820568608449163177737208887430279196392517132546637696108988180115316319349179040494704)

theorem n6Chunk01467_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01467Box n6Chunk01467Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01468Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk01468Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65840, 65536⟩, ⟨0, 1⟩), (⟨65766, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108919, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨205891, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨8019709, 28758528⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨348683, 3594816⟩, ⟨8019709, 28758528⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65934, 65536⟩, ⟨0, 65536⟩), (⟨65928, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111701, 100000⟩, (some ⟨(.splitA0 ⟨10809173, 57517056⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨16388101, 115034112⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨348683, 2912256⟩ .keep .keep) (.splitA0 ⟨348683, 2912256⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨38006447, 230068224⟩ .keep .keep) (.splitA0 ⟨38006447, 230068224⟩ .keep .pruneDef))) (.splitA0 ⟨16388101, 115034112⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨348683, 2912256⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨26848591, 115034112⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨48466937, 230068224⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨58927427, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 3594816⟩, ⟨58927427, 230068224⟩, ⟨0, 1⟩, ⟨5600879, 71896320⟩, ⟨214575, 100000⟩⟩), (some ⟨(.splitA0 ⟨81243139, 460136448⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨125874563, 920272896⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨215137411, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨393663107, 3681091584⟩ .pruneRho .keep) (.splitA0 ⟨393663107, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨466886537, 3681091584⟩ .keep .keep) (.splitA0 ⟨466886537, 3681091584⟩ .keep .keep))) (.splitA0 ⟨215137411, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨393663107, 3681091584⟩ .keep .keep) (.splitA0 ⟨393663107, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨466886537, 3681091584⟩ .keep .keep) (.splitA0 ⟨466886537, 3681091584⟩ .keep .keep)))) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨288360841, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨540109967, 3681091584⟩ .keep .keep) (.splitA0 ⟨540109967, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨613333397, 3681091584⟩ .keep .keep) (.splitA0 ⟨613333397, 3681091584⟩ .keep .keep))) (.splitA0 ⟨288360841, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨540109967, 3681091584⟩ .keep .keep) (.splitA0 ⟨540109967, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨613333397, 3681091584⟩ .keep .pruneDef) .pruneDef)))) (.splitA0 ⟨125874563, 920272896⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨215137411, 1840545792⟩ (.splitA1 ⟨5600879, 115034112⟩ (.splitA0 ⟨393663107, 3681091584⟩ .keep .keep) (.splitA0 ⟨393663107, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 115034112⟩ (.splitA0 ⟨466886537, 3681091584⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨215137411, 1840545792⟩ (.splitA1 ⟨39206153, 575170560⟩ (.splitA0 ⟨393663107, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨288360841, 1840545792⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨199097993, 920272896⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨361584271, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨686556827, 3681091584⟩ .keep .keep) (.splitA0 ⟨686556827, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨759780257, 3681091584⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨361584271, 1840545792⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨434807701, 1840545792⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 3594816⟩, ⟨759780257, 3681091584⟩, ⟨0, 1⟩, ⟨5600879, 95861760⟩, ⟨224020, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66050, 65536⟩, ⟨0, 65536⟩), (⟨66060, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113819, 100000⟩, (some ⟨(.splitA0 ⟨1116831649, 7362183168⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨1830934433, 14724366336⟩ (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨3259140001, 29448732672⟩ .keep .keep) (.splitA0 ⟨3259140001, 29448732672⟩ .keep .keep)) (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨4064597731, 29448732672⟩ .keep .keep) (.splitA0 ⟨4064597731, 29448732672⟩ .keep .keep))) (.splitA0 ⟨1830934433, 14724366336⟩ (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨3259140001, 29448732672⟩ .keep .keep) (.splitA0 ⟨3259140001, 29448732672⟩ .keep .keep)) (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨4064597731, 29448732672⟩ .keep .keep) (.splitA0 ⟨4064597731, 29448732672⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨2636392163, 14724366336⟩ (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨4870055461, 29448732672⟩ .keep .keep) (.splitA0 ⟨4870055461, 29448732672⟩ .keep .keep)) (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨5675513191, 29448732672⟩ .keep .keep) (.splitA0 ⟨5675513191, 29448732672⟩ .pruneDef .pruneDef))) (.splitA0 ⟨2636392163, 14724366336⟩ (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨4870055461, 29448732672⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))), ⟨348683, 3594816⟩, ⟨759780257, 3681091584⟩, ⟨0, 1⟩, ⟨5600879, 95861760⟩, ⟨218056, 100000⟩⟩), (some ⟨(.splitA0 ⟨1116831649, 7362183168⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨1830934433, 14724366336⟩ (.splitA1 ⟨5600879, 127815680⟩ .keep (.splitA0 ⟨3259140001, 29448732672⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨4064597731, 29448732672⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨2636392163, 14724366336⟩ (.splitA1 ⟨5600879, 383447040⟩ .keep (.splitA0 ⟨4870055461, 29448732672⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨5675513191, 29448732672⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨2636392163, 14724366336⟩ .pruneDef .pruneDef))), ⟨348683, 3594816⟩, ⟨5675513191, 29448732672⟩, ⟨0, 1⟩, ⟨5600879, 95861760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66082, 65536⟩, ⟨0, 65536⟩) ⟨114312, 100000⟩ 1164342852003891509039316189547280666449875563068974841756673414690007489436177160248983689402079986783135138373986518248266992447452998136300448996767646826637181326499980341280232844714415484768261534012241067515677416873397156141243295485486591457932595852670681469607678950470418234587562290142779617001906705494045128113230127187226914427961201699432565211629345072540967546416542038649162489447093935952640845814861659044230081285831788797843642639421372188277857364108721884028628752773653169815489535561160710119745071916666487910221350128001759265010341475211525446100941316084154650986213477303592683122838827520579900111984

theorem n6Chunk01468_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01468Box n6Chunk01468Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01469Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk01469Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65850, 65536⟩, ⟨0, 1⟩), (⟨65793, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110220, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 23965440⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨235077, 100000⟩⟩), (some ⟨(.splitA0 ⟨37247771, 143792640⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨57564737, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨44020093, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨10158483, 31953920⟩ .pruneDef .pruneDef) .pruneDef)), ⟨3386161, 23965440⟩, ⟨44020093, 191723520⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66017, 65536⟩, ⟨0, 65536⟩), (⟨66008, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114704, 100000⟩, (some ⟨(.splitA0 ⟨23703127, 127815680⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨125287957, 766894080⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨77881703, 511262720⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨3386161, 19415040⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨159149567, 766894080⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨301368329, 1533788160⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨3386161, 23965440⟩, ⟨301368329, 1533788160⟩, ⟨0, 1⟩, ⟨475129, 11982720⟩, ⟨246300, 100000⟩⟩), (some ⟨(.splitA0 ⟨172694211, 1022525440⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨951511241, 6135152640⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨606122819, 4090101760⟩ (.splitA1 ⟨475129, 95861760⟩ (.splitA0 ⟨3552082889, 24540610560⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 95861760⟩ (.splitA0 ⟨3721390939, 24540610560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1987676507, 12270305280⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) .pruneDef), ⟨3552082889, 24540610560⟩, ⟨606122819, 4090101760⟩, ⟨0, 1⟩, ⟨475129, 95861760⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨7188819803, 49081221120⟩ .pruneRho .pruneDef)))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65843, 65536⟩, ⟨0, 1⟩), (⟨65786, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109060, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨214010, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ .pruneDef .pruneDef) .pruneDef)), ⟨348683, 3594816⟩, ⟨1743415, 7189632⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66002, 65536⟩, ⟨0, 65536⟩), (⟨65994, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113250, 100000⟩, (some ⟨(.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨6624977, 57517056⟩ .pruneRho .keep) (.splitA0 ⟨6624977, 57517056⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨8717075, 57517056⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨10809173, 57517056⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨12901271, 57517056⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨6624977, 57517056⟩, ⟨5927611, 28758528⟩, ⟨0, 1⟩, ⟨5600879, 143792640⟩, ⟨232488, 100000⟩⟩), (some ⟨(.splitA0 ⟨18480199, 115034112⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨31730153, 230068224⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨58230061, 460136448⟩ .pruneRho .keep) (.splitA0 ⟨58230061, 460136448⟩ .pruneRho (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨121690367, 920272896⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨68690551, 460136448⟩ (.splitA1 ⟨5600879, 1150341120⟩ .keep (.splitA0 ⟨132150857, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 1150341120⟩ (.splitA0 ⟨142611347, 920272896⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨68690551, 460136448⟩ .pruneDef .pruneDef))) (.splitA0 ⟨31730153, 230068224⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨58230061, 460136448⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨42190643, 230068224⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨79151041, 460136448⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨58230061, 460136448⟩, ⟨142611347, 920272896⟩, ⟨0, 1⟩, ⟨5600879, 383447040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15888, 65536⟩), (⟨0, 65536⟩, ⟨15888, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨116912, 100000⟩, (some ⟨(.splitA0 ⟨259071469, 1840545792⟩ (.splitA1 ⟨5600879, 766894080⟩ (.splitA0 ⟨491991713, 3681091584⟩ (.splitA1 ⟨5600879, 1533788160⟩ (.splitA0 ⟨957832201, 7362183168⟩ .keep .keep) (.splitA0 ⟨957832201, 7362183168⟩ .keep .keep)) (.splitA1 ⟨5600879, 1533788160⟩ (.splitA0 ⟨1010134651, 7362183168⟩ .keep .keep) (.splitA0 ⟨1010134651, 7362183168⟩ .keep .keep))) (.splitA0 ⟨491991713, 3681091584⟩ (.splitA1 ⟨5600879, 511262720⟩ (.splitA0 ⟨957832201, 7362183168⟩ .keep .keep) (.splitA0 ⟨957832201, 7362183168⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 511262720⟩ (.splitA0 ⟨1010134651, 7362183168⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 766894080⟩ (.splitA0 ⟨544294163, 3681091584⟩ (.splitA1 ⟨5600879, 1533788160⟩ (.splitA0 ⟨1062437101, 7362183168⟩ .keep .keep) (.splitA0 ⟨1062437101, 7362183168⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 1533788160⟩ (.splitA0 ⟨1114739551, 7362183168⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨544294163, 3681091584⟩ .pruneDef .pruneDef))), ⟨58230061, 460136448⟩, ⟨1114739551, 7362183168⟩, ⟨0, 1⟩, ⟨5600879, 511262720⟩, ⟨242232, 100000⟩⟩), none⟩] ((.splitA0 ⟨2046420527, 14724366336⟩ (.splitA1 ⟨5600879, 1022525440⟩ (.splitA0 ⟨3909782479, 29448732672⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)))

theorem n6Chunk01469_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01469Box n6Chunk01469Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01470Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk01470Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65694, 65536⟩, ⟨0, 1⟩), (⟨65629, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110903, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep))) (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))) (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 71896320⟩, ⟨6671653, 17974080⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨196310, 100000⟩⟩), (some ⟨(.splitA0 ⟨6671653, 28758528⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨46701571, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨86731489, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨193477937, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65703, 65536⟩, ⟨0, 65536⟩), (⟨65701, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112840, 100000⟩, (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep) (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep) (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep))) (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨273537773, 2300682240⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨513717281, 2300682240⟩ .keep .keep) (.splitA0 ⟨513717281, 2300682240⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨202984, 100000⟩⟩), (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 7988480⟩ .keep (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨273537773, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨513717281, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65716, 65536⟩, ⟨0, 65536⟩), (⟨65719, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113473, 100000⟩, (some ⟨(.splitA0 ⟨847299931, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .pruneRho .keep) (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .keep) (.splitA0 ⟨593777117, 3681091584⟩ .keep .keep))) (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .keep .keep) (.splitA0 ⟨2128257307, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2114914001, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨3809513863, 18405457920⟩ .keep .keep) (.splitA0 ⟨3809513863, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨4650142141, 18405457920⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨216952, 100000⟩⟩), (some ⟨(.splitA0 ⟨847299931, 4601364480⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2128257307, 18405457920⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 15976960⟩ .keep (.splitA0 ⟨2128257307, 18405457920⟩ .pruneDef .pruneDef)) (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨593777117, 3681091584⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨2114914001, 9202728960⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨3809513863, 18405457920⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨4650142141, 18405457920⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨4650142141, 18405457920⟩, ⟨0, 1⟩, ⟨1425387, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65729, 65536⟩, ⟨0, 65536⟩) ⟨114040, 100000⟩ 126238304966058734390555697441678534624425147104465355068094894528754931718158966000966768891118781835094319929263165175491309602511874029636955132279161316640751171036930845212326858161054897398804037780148688951659249026208311724669753048533053920531179421341742121632564948566113676430352264451311217722743383255916757578390668337255243726091352469871920979530558927249353988652171862876709889925216144574137380297050977937630065550504707827460117704906156947037739958394082934941345039294667546713551971185573030441575231239079996617389794604256520231945916761221298076153683066595011214804972494350289255365744)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65692, 65536⟩, ⟨0, 1⟩), (⟨65628, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110183, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 71896320⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨11302427, 17974080⟩, ⟨195841, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨37247771, 287585280⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 38344704⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨16930805, 57517056⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨64337059, 191723520⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨16930805, 57517056⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65708, 65536⟩, ⟨0, 65536⟩), (⟨65706, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112356, 100000⟩, (some ⟨(.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨11302427, 143792640⟩ .keep (.splitA0 ⟨64337059, 460136448⟩ (.splitA1 ⟨11302427, 95861760⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨37247771, 153378816⟩ (.splitA1 ⟨11302427, 287585280⟩ .keep (.splitA0 ⟨199783499, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 287585280⟩ .keep .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨16930805, 57517056⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨11302427, 191723520⟩ .keep (.splitA0 ⟨64337059, 460136448⟩ (.splitA1 ⟨11302427, 127815680⟩ .keep (.splitA0 ⟨104970991, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨16930805, 102252544⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨37247771, 153378816⟩ (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨199783499, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨247189753, 920272896⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨247189753, 920272896⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65722, 65536⟩, ⟨0, 65536⟩) ⟨113010, 100000⟩ 171826676839750905756187535216389704123272662442487141939239029046678368047683551099797528513695642365040409178577723329664408976624298047917069876027800975343406479070213474384210733306120095982317765320362807759747045058909538378303186641819146632921259546039330348549644151092150334544609229099993125228511486052839112336620891987609459572821285928294052648928417266692837128084569691760551662046291772165034980940911189888331667801139815774952711340113520186002618958339261264823288547613685468519260801287816627922354183737346829584708606972301925018492746725189886404784012716627145422987504199555535316172797584354956915119551427217137825440693360)

theorem n6Chunk01470_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01470Box n6Chunk01470Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01471Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk01471Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65857, 65536⟩, ⟨0, 1⟩), (⟨65745, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110427, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨209020, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨37247771, 287585280⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨37247771, 287585280⟩, ⟨77881703, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65933, 65536⟩, ⟨0, 65536⟩), (⟨65926, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113502, 100000⟩, (some ⟨(.splitA0 ⟨57564737, 287585280⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨16930805, 115034112⟩ .keep .keep) (.splitA0 ⟨16930805, 115034112⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨104970991, 575170560⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨125287957, 575170560⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨145604923, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨37247771, 287585280⟩, ⟨145604923, 575170560⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨236531, 100000⟩⟩), (some ⟨(.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨369091549, 2300682240⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨667073717, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1263038053, 9202728960⟩ .pruneRho .keep) (.splitA0 ⟨1263038053, 9202728960⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨667073717, 4601364480⟩ (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨1263038053, 9202728960⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨281051363, 1840545792⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨809292479, 4601364480⟩ .keep (.splitA1 ⟨475129, 47930880⟩ .keep .pruneDef)) (.splitA0 ⟨809292479, 4601364480⟩ .pruneDef .pruneDef))) (.splitA0 ⟨369091549, 2300682240⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨511310311, 2300682240⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨951511241, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1831913101, 9202728960⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨37247771, 287585280⟩, ⟨44020093, 230068224⟩, ⟨0, 1⟩, ⟨475129, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66058, 65536⟩, ⟨0, 65536⟩), (⟨66094, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨116112, 100000⟩, (some ⟨(.splitA0 ⟨369091549, 2300682240⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨667073717, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1263038053, 9202728960⟩ .pruneRho .keep) (.splitA0 ⟨1263038053, 9202728960⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨281051363, 1840545792⟩ .keep .keep) (.splitA0 ⟨281051363, 1840545792⟩ .keep .keep))) (.splitA0 ⟨667073717, 4601364480⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨1263038053, 9202728960⟩ .keep .keep) (.splitA0 ⟨1263038053, 9202728960⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨281051363, 1840545792⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨809292479, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1547475577, 9202728960⟩ .keep .keep) (.splitA0 ⟨1547475577, 9202728960⟩ .keep .keep)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1689694339, 9202728960⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨809292479, 4601364480⟩ .pruneDef .pruneDef))), ⟨37247771, 287585280⟩, ⟨44020093, 230068224⟩, ⟨0, 1⟩, ⟨475129, 11982720⟩, ⟨243915, 100000⟩⟩), (some ⟨(.splitA0 ⟨369091549, 2300682240⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨667073717, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨1263038053, 9202728960⟩ .pruneRho .keep) (.splitA0 ⟨1263038053, 9202728960⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 47930880⟩ .keep (.splitA0 ⟨281051363, 1840545792⟩ .keep .pruneDef))) (.splitA0 ⟨667073717, 4601364480⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨1263038053, 9202728960⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨809292479, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨475129, 47930880⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨37247771, 287585280⟩, ⟨809292479, 4601364480⟩, ⟨0, 1⟩, ⟨475129, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66094, 65536⟩, ⟨0, 65536⟩) ⟨116737, 100000⟩ 628466320364062032029726549800032068777339921572144490329586341394988552772467199413979812733280881593109095161660762391030787098640789459363445928202963927775246993182600398124414558118649621090699047226160251070016973357890274830131539894699969061226159827152476643918130540545038582018621969860062383306437790994696247881095798280610880137490055246515026261082033808839008827840283284567188503930823194190963538591058513267776665241010130983528614096761959274873467747775535337679316003862866572904198193282530098051840409188950230789568733062811712976

theorem n6Chunk01471_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01471Box n6Chunk01471Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01472Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk01472Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65700, 65536⟩, ⟨0, 1⟩), (⟨65614, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111149, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep))) (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))) (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 71896320⟩, ⟨6671653, 17974080⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨199103, 100000⟩⟩), (some ⟨(.splitA0 ⟨6671653, 28758528⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨46701571, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨86731489, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨193477937, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨6671653, 71896320⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65698, 65536⟩, ⟨0, 65536⟩), (⟨65698, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113359, 100000⟩, (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨273537773, 2300682240⟩ .pruneRho .keep) (.splitA0 ⟨273537773, 2300682240⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep) (.splitA0 ⟨393627527, 2300682240⟩ .keep .keep))) (.splitA0 ⟨33358265, 230068224⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨273537773, 2300682240⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨286881079, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨513717281, 2300682240⟩ .keep .keep) (.splitA0 ⟨513717281, 2300682240⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨126761407, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨273537773, 2300682240⟩, ⟨126761407, 460136448⟩, ⟨0, 1⟩, ⟨475129, 3994240⟩, ⟨221246, 100000⟩⟩), (some ⟨(.splitA0 ⟨113418101, 575170560⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨727210177, 4601364480⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨475129, 31953920⟩ .pruneRho (.splitA0 ⟨473687363, 3681091584⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨1425387, 31953920⟩ (.splitA0 ⟨473687363, 3681091584⟩ .pruneRho .keep) .keep) (.splitA1 ⟨1425387, 31953920⟩ .keep (.splitA0 ⟨2728706077, 18405457920⟩ .keep .pruneDef)))) (.splitA1 ⟨475129, 15976960⟩ .keep (.splitA0 ⟨326910997, 1840545792⟩ (.splitA1 ⟨1425387, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA0 ⟨727210177, 4601364480⟩ (.splitA1 ⟨1425387, 15976960⟩ (.splitA0 ⟨1274285723, 9202728960⟩ (.splitA1 ⟨475129, 6390784⟩ (.splitA0 ⟨473687363, 3681091584⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨1087479439, 4601364480⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨1994824247, 9202728960⟩ (.splitA1 ⟨475129, 31953920⟩ .keep (.splitA0 ⟨3809513863, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 31953920⟩ (.splitA0 ⟨833956625, 3681091584⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨2355093509, 9202728960⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨273537773, 2300682240⟩, ⟨833956625, 3681091584⟩, ⟨0, 1⟩, ⟨475129, 6390784⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65740, 65536⟩, ⟨0, 65536⟩), (⟨65760, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨115246, 100000⟩, (some ⟨(.splitA0 ⟨6358085309, 36810915840⟩ (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨10734689677, 73621831680⟩ (.splitA1 ⟨475129, 25563136⟩ (.splitA0 ⟨19487898413, 147243663360⟩ .pruneRho .keep) (.splitA0 ⟨19487898413, 147243663360⟩ .keep .keep)) (.splitA1 ⟨475129, 25563136⟩ (.splitA0 ⟨4690172059, 29448732672⟩ .keep .keep) (.splitA0 ⟨4690172059, 29448732672⟩ .keep .keep))) (.splitA0 ⟨10734689677, 73621831680⟩ (.splitA1 ⟨1425387, 25563136⟩ (.splitA0 ⟨19487898413, 147243663360⟩ .keep .keep) (.splitA0 ⟨19487898413, 147243663360⟩ .keep .pruneDef)) (.splitA1 ⟨1425387, 25563136⟩ (.splitA0 ⟨4690172059, 29448732672⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨14697651559, 73621831680⟩ (.splitA1 ⟨475129, 25563136⟩ (.splitA0 ⟨27413822177, 147243663360⟩ .keep .keep) (.splitA0 ⟨27413822177, 147243663360⟩ .keep .keep)) (.splitA1 ⟨475129, 25563136⟩ (.splitA0 ⟨31376784059, 147243663360⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨14697651559, 73621831680⟩ .pruneDef .pruneDef))), ⟨273537773, 2300682240⟩, ⟨833956625, 3681091584⟩, ⟨0, 1⟩, ⟨475129, 6390784⟩, ⟨232498, 100000⟩⟩), (some ⟨(.splitA0 ⟨6358085309, 36810915840⟩ (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨10734689677, 73621831680⟩ (.splitA1 ⟨475129, 25563136⟩ (.splitA0 ⟨19487898413, 147243663360⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨10734689677, 73621831680⟩ (.splitA1 ⟨1425387, 25563136⟩ .keep (.splitA0 ⟨19487898413, 147243663360⟩ .pruneDef .pruneDef)) (.splitA1 ⟨1425387, 25563136⟩ (.splitA0 ⟨4690172059, 29448732672⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 12781568⟩ (.splitA0 ⟨14697651559, 73621831680⟩ (.splitA1 ⟨475129, 25563136⟩ .keep (.splitA0 ⟨27413822177, 147243663360⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 25563136⟩ (.splitA0 ⟨31376784059, 147243663360⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨273537773, 2300682240⟩, ⟨31376784059, 147243663360⟩, ⟨0, 1⟩, ⟨1425387, 25563136⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65748, 65536⟩, ⟨0, 65536⟩) ⟨115686, 100000⟩ 5796578685350904892382294157742708566688520393110012952209865521684306999453349425148973282765241330744088412701195290968583610635361950872967548335453294869962998853052101314285486027662938169910401015571352283251134922691879985632694053436893503380699449415791356485379385026415848955780543552827146715068844161006758510427328752539175656903046849405163257789714524866570221000763595198111904078723510540225179854132917323030716485405655046121272827439934786748283786448397207008944526813461896023708714108712837305474745993688910324013073867353457166470027161971648724080)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65698, 65536⟩, ⟨0, 1⟩), (⟨65612, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110438, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ (.splitA1 ⟨11302427, 23965440⟩ .pruneRho (.splitA0 ⟨3386161, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 71896320⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨11302427, 17974080⟩, ⟨198626, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 15976960⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨37247771, 287585280⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 38344704⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨16930805, 57517056⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨64337059, 191723520⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨16930805, 57517056⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65704, 65536⟩, ⟨0, 65536⟩), (⟨65703, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112893, 100000⟩, (some ⟨(.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨64337059, 460136448⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨104970991, 920272896⟩ .pruneRho .keep) (.splitA0 ⟨104970991, 920272896⟩ .keep .keep)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨16930805, 102252544⟩ .keep .keep) (.splitA0 ⟨16930805, 102252544⟩ .keep .keep))) (.splitA0 ⟨64337059, 460136448⟩ (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨104970991, 920272896⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨37247771, 153378816⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨199783499, 920272896⟩ .keep .keep) (.splitA0 ⟨199783499, 920272896⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨247189753, 920272896⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨247189753, 920272896⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨217462, 100000⟩⟩), (some ⟨(.splitA0 ⟨328457617, 1840545792⟩ (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨490993345, 3681091584⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨816064801, 7362183168⟩ .pruneRho .keep) (.splitA0 ⟨816064801, 7362183168⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨490993345, 3681091584⟩ (.splitA1 ⟨11302427, 127815680⟩ .keep (.splitA0 ⟨816064801, 7362183168⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨382636193, 2454061056⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨91426347, 409010176⟩ (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨1479752357, 7362183168⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1811596135, 7362183168⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 38344704⟩, ⟨1811596135, 7362183168⟩, ⟨0, 1⟩, ⟨11302427, 127815680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65728, 65536⟩, ⟨0, 65536⟩), (⟨65744, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114114, 100000⟩, (some ⟨(.splitA0 ⟨2461739047, 14724366336⟩ (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨3762024871, 29448732672⟩ (.splitA1 ⟨11302427, 511262720⟩ (.splitA0 ⟨6362596519, 58897465344⟩ .pruneRho .keep) (.splitA0 ⟨6362596519, 58897465344⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 511262720⟩ (.splitA0 ⟨965055885, 6544162816⟩ .keep .keep) (.splitA0 ⟨965055885, 6544162816⟩ .keep .keep))) (.splitA0 ⟨3762024871, 29448732672⟩ (.splitA1 ⟨33907281, 511262720⟩ (.splitA0 ⟨6362596519, 58897465344⟩ .pruneRho .keep) (.splitA0 ⟨6362596519, 58897465344⟩ .pruneRho .keep)) (.splitA1 ⟨33907281, 511262720⟩ (.splitA0 ⟨965055885, 6544162816⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨2028310439, 9816244224⟩ (.splitA1 ⟨11302427, 511262720⟩ (.splitA0 ⟨11008409411, 58897465344⟩ .keep .keep) (.splitA0 ⟨11008409411, 58897465344⟩ .keep .keep)) (.splitA1 ⟨11302427, 511262720⟩ (.splitA0 ⟨13331315857, 58897465344⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨2028310439, 9816244224⟩ .pruneDef .pruneDef))), ⟨6362596519, 58897465344⟩, ⟨1811596135, 7362183168⟩, ⟨0, 1⟩, ⟨11302427, 127815680⟩, ⟨216245, 100000⟩⟩), (some ⟨(.splitA0 ⟨6951788533, 39264976896⟩ (.splitA1 ⟨11302427, 255631360⟩ .keep (.splitA0 ⟨33580558637, 235589861376⟩ (.splitA1 ⟨33907281, 511262720⟩ .keep (.splitA0 ⟨6558993857, 52353302528⟩ .pruneDef .pruneDef)) (.splitA1 ⟨33907281, 511262720⟩ (.splitA0 ⟨75291289835, 471179722752⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨49840903759, 235589861376⟩ (.splitA1 ⟨11302427, 511262720⟩ .keep (.splitA0 ⟨91551634957, 471179722752⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 511262720⟩ (.splitA0 ⟨35937326693, 157059907584⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6362596519, 58897465344⟩, ⟨35937326693, 157059907584⟩, ⟨0, 1⟩, ⟨33907281, 511262720⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65738, 65536⟩, ⟨0, 65536⟩) ⟨114604, 100000⟩ 92745258965614478278116706523883337067016326289760207235357848346948911991253590802383572524243861291905414602656430864116653291670366046029977629033501400239000569302228394072965858248993222901113406441664728595723009891101911209457569709430425597361517663486637588037973549612004405157933071211029082383279308566068378174959438021896747532408043383244211612849469245121938928489829198652307577126907846809822659222660158929512288113973965159730749591652863422054248575491372521666045110675741786890737488798530406447785010878723640160530656177759541381479015261110674488432)

theorem n6Chunk01472_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01472Box n6Chunk01472Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01473Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk01473Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65867, 65536⟩, ⟨0, 1⟩), (⟨65718, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110662, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨211623, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨37247771, 287585280⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨37247771, 287585280⟩, ⟨77881703, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65926, 65536⟩, ⟨0, 65536⟩), (⟨65922, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114030, 100000⟩, (some ⟨(.splitA0 ⟨57564737, 287585280⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨16930805, 115034112⟩ .pruneRho .keep) (.splitA0 ⟨16930805, 115034112⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨104970991, 575170560⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨125287957, 575170560⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨145604923, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨37247771, 287585280⟩, ⟨3386161, 14379264⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨247818, 100000⟩⟩), (some ⟨(.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨179466533, 1150341120⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨328457617, 2300682240⟩ .pruneRho (.splitA1 ⟨475129, 47930880⟩ .pruneRho (.splitA0 ⟨687390683, 4601364480⟩ .pruneRho .keep))) (.splitA0 ⟨328457617, 2300682240⟩ .pruneRho .pruneDef)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨77881703, 460136448⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨748341581, 4601364480⟩ .pruneRho .keep) (.splitA0 ⟨748341581, 4601364480⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨809292479, 4601364480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨240417431, 1150341120⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨450359413, 2300682240⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨687390683, 4601364480⟩, ⟨809292479, 4601364480⟩, ⟨0, 1⟩, ⟨475129, 23965440⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨748341581, 4601364480⟩ (.splitA1 ⟨475129, 47930880⟩ .pruneRho (.splitA0 ⟨179466533, 1150341120⟩ (.splitA1 ⟨475129, 31953920⟩ .pruneRho .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨77881703, 460136448⟩ (.splitA1 ⟨475129, 95861760⟩ .pruneOut .pruneDef) (.splitA1 ⟨475129, 95861760⟩ .pruneOut .pruneDef)) .pruneDef)))

theorem n6Chunk01473_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01473Box n6Chunk01473Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01474Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk01474Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65690, 65536⟩, ⟨0, 1⟩), (⟨65627, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109553, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep))) (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))) (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨165965, 100000⟩⟩), (some ⟨(.splitA0 ⟨6872991, 31953920⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨25200967, 191723520⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep (.splitA0 ⟨2290997, 25563136⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨11454985, 38344704⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨43528943, 127815680⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 47930880⟩, ⟨43528943, 127815680⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65683, 65536⟩, ⟨0, 65536⟩), (⟨65683, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110927, 100000⟩, (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨258882661, 3067576320⟩ .pruneRho .keep) (.splitA0 ⟨258882661, 3067576320⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep) (.splitA0 ⟨483400367, 3067576320⟩ .keep .keep))) (.splitA0 ⟨61856919, 511262720⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨258882661, 3067576320⟩ .pruneRho .keep) (.splitA0 ⟨258882661, 3067576320⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨483400367, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨410088463, 1533788160⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨235972691, 1022525440⟩ .keep .keep) (.splitA0 ⟨235972691, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨932435779, 3067576320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨258882661, 3067576320⟩, ⟨932435779, 3067576320⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨192802, 100000⟩⟩), (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ .keep (.splitA0 ⟨854541881, 6135152640⟩ (.splitA1 ⟨5600879, 47930880⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨1528094999, 6135152640⟩ (.splitA1 ⟨5600879, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨3392966557, 12270305280⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨258882661, 3067576320⟩, ⟨3392966557, 12270305280⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65718, 65536⟩, ⟨0, 65536⟩), (⟨65722, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112199, 100000⟩, (some ⟨(.splitA0 ⟨4428497201, 24540610560⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨6499558489, 49081221120⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨2128336213, 19632488448⟩ .keep .keep) (.splitA0 ⟨2128336213, 19632488448⟩ .keep .keep)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨15356552891, 98162442240⟩ .keep .keep) (.splitA0 ⟨15356552891, 98162442240⟩ .keep .keep))) (.splitA0 ⟨6499558489, 49081221120⟩ (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨2128336213, 19632488448⟩ .keep .keep) (.splitA0 ⟨2128336213, 19632488448⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨15356552891, 98162442240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨2242886063, 9816244224⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨20071424717, 98162442240⟩ .keep .keep) (.splitA0 ⟨20071424717, 98162442240⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨24786296543, 98162442240⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨258882661, 3067576320⟩, ⟨3392966557, 12270305280⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨196614, 100000⟩⟩), (some ⟨(.splitA0 ⟨4428497201, 24540610560⟩ (.splitA1 ⟨5600879, 95861760⟩ .keep (.splitA0 ⟨6499558489, 49081221120⟩ (.splitA1 ⟨5600879, 63907840⟩ .keep (.splitA0 ⟨2128336213, 19632488448⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨15356552891, 98162442240⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨2242886063, 9816244224⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨20071424717, 98162442240⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨24786296543, 98162442240⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨258882661, 3067576320⟩, ⟨24786296543, 98162442240⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65734, 65536⟩, ⟨0, 65536⟩) ⟨112743, 100000⟩ 493118378773666931213108193131556775876660730876817793234745681752948952024058460941276440980932741543337187223684238966762928134812002500723106014922971822835367906720768156362896951595338960373496751755352528411020667107109575860585105513541412853320558125556605264768184123953481869492086757664168692274947129045432556224494440251845958113640568562639448721308045430927457486111051601264360048829224890757009769665372753873899505232593484554574010271275586856957628172108722591264463003087175149550113560158923773013117912628745180548130470432369222363463941534278966163885061367710417743905833864781331528816)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65688, 65536⟩, ⟨0, 1⟩), (⟨65625, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108930, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨165135, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65705, 65536⟩, ⟨0, 65536⟩), (⟨65704, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111070, 100000⟩, (some ⟨(.splitA0 ⟨10111807, 57517056⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep) (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .keep) (.splitA0 ⟨33124885, 230068224⟩ .keep .keep))) (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep) (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨47769571, 230068224⟩ .keep .keep) (.splitA0 ⟨47769571, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨62414257, 230068224⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨348683, 1456128⟩ .pruneDef .pruneDef))), ⟨18480199, 230068224⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨190791, 100000⟩⟩), (some ⟨(.splitA0 ⟨88216799, 460136448⟩ (.splitA1 ⟨3700363, 47930880⟩ .keep (.splitA0 ⟨125177197, 920272896⟩ (.splitA1 ⟨3700363, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨227689999, 920272896⟩ (.splitA1 ⟨3700363, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨506636399, 1840545792⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨506636399, 1840545792⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65720, 65536⟩, ⟨0, 65536⟩), (⟨65724, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111645, 100000⟩, (some ⟨(.splitA0 ⟨654477991, 3681091584⟩ (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨950161175, 7362183168⟩ (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨1541527543, 14724366336⟩ .keep .keep) (.splitA0 ⟨1541527543, 14724366336⟩ .keep .keep)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨2259117157, 14724366336⟩ .keep .keep) (.splitA0 ⟨2259117157, 14724366336⟩ .keep .keep))) (.splitA0 ⟨950161175, 7362183168⟩ (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨1541527543, 14724366336⟩ .keep .keep) (.splitA0 ⟨1541527543, 14724366336⟩ .keep .pruneDef)) (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨2259117157, 14724366336⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨1667750789, 7362183168⟩ (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨2976706771, 14724366336⟩ .keep .keep) (.splitA0 ⟨2976706771, 14724366336⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨3694296385, 14724366336⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨3694296385, 14724366336⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨193211, 100000⟩⟩), (some ⟨(.splitA0 ⟨4877029121, 29448732672⟩ (.splitA1 ⟨3700363, 63907840⟩ .keep (.splitA0 ⟨7242494593, 58897465344⟩ (.splitA1 ⟨11101089, 127815680⟩ .keep (.splitA0 ⟨11973425537, 117794930688⟩ .keep .pruneDef)) (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨16996552835, 117794930688⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨12265621891, 58897465344⟩ (.splitA1 ⟨3700363, 127815680⟩ .keep (.splitA0 ⟨22019680133, 117794930688⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨3694296385, 14724366336⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65737, 65536⟩, ⟨0, 65536⟩) ⟨112212, 100000⟩ 671197956405276975610107559439022281731533837665965398200152457213587375186263871483584095756623602988439098353819061410364129393322204392016923549075071579357796302507767496861534805668625663511888631085069374020963943842116569471762031621480297431828141124891863879215324841286408266399203273212476770000231113043062869556076529345227497288651691609769996360367302901175243123495629506590326687014042805220431789871072192873163534045644544061206265281096321975990972259966289604777871536408350870452664054420900564472258133231465948013317631571272056919281244535680290763740324347865733354678823899200953562894033970790971409646436470526343977989232)

theorem n6Chunk01474_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01474Box n6Chunk01474Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01475Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk01475Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65739, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109169, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨208473, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨8019709, 28758528⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨348683, 3594816⟩, ⟨1743415, 7189632⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65985, 65536⟩, ⟨0, 65536⟩), (⟨65975, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113172, 100000⟩, (some ⟨(.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨6624977, 57517056⟩ .keep .keep) (.splitA0 ⟨6624977, 57517056⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨8717075, 57517056⟩ .keep .keep) (.splitA0 ⟨8717075, 57517056⟩ .keep .pruneDef))) (.splitA0 ⟨3835513, 28758528⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨10809173, 57517056⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨12901271, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 3594816⟩, ⟨12901271, 57517056⟩, ⟨0, 1⟩, ⟨5600879, 71896320⟩, ⟨219364, 100000⟩⟩), (some ⟨(.splitA0 ⟨18480199, 115034112⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨29638055, 230068224⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨51953767, 460136448⟩ .pruneRho (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨111229877, 920272896⟩ .keep .keep) (.splitA0 ⟨111229877, 920272896⟩ .keep .keep))) (.splitA0 ⟨51953767, 460136448⟩ .pruneRho (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨111229877, 920272896⟩ .keep .keep) (.splitA0 ⟨111229877, 920272896⟩ .keep .keep)))) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨66598453, 460136448⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨125874563, 920272896⟩ .keep .keep) (.splitA0 ⟨125874563, 920272896⟩ .keep .keep)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨140519249, 920272896⟩ .keep .keep) (.splitA0 ⟨140519249, 920272896⟩ .keep .keep))) (.splitA0 ⟨66598453, 460136448⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨125874563, 920272896⟩ .keep .keep) (.splitA0 ⟨125874563, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨140519249, 920272896⟩ .keep .pruneDef) .pruneDef)))) (.splitA0 ⟨29638055, 230068224⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨51953767, 460136448⟩ .pruneRho (.splitA1 ⟨5600879, 115034112⟩ (.splitA0 ⟨111229877, 920272896⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨44282741, 230068224⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨81243139, 460136448⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨155163935, 920272896⟩ .keep .keep) (.splitA0 ⟨155163935, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨169808621, 920272896⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨81243139, 460136448⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨95887825, 460136448⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨51953767, 460136448⟩, ⟨44282741, 230068224⟩, ⟨0, 1⟩, ⟨5600879, 143792640⟩, ⟨231196, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66065, 65536⟩, ⟨0, 65536⟩), (⟨66101, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114914, 100000⟩, (some ⟨(.splitA0 ⟨140519249, 920272896⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨244426783, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨452241851, 3681091584⟩ .keep .keep) (.splitA0 ⟨452241851, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨525465281, 3681091584⟩ .keep .keep) (.splitA0 ⟨525465281, 3681091584⟩ .keep .keep))) (.splitA0 ⟨244426783, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨452241851, 3681091584⟩ .keep .keep) (.splitA0 ⟨452241851, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨525465281, 3681091584⟩ .keep .keep) (.splitA0 ⟨525465281, 3681091584⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨317650213, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨598688711, 3681091584⟩ .keep .keep) (.splitA0 ⟨598688711, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨671912141, 3681091584⟩ .keep .keep) (.splitA0 ⟨671912141, 3681091584⟩ .pruneDef .pruneDef))) (.splitA0 ⟨317650213, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨598688711, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))), ⟨51953767, 460136448⟩, ⟨44282741, 230068224⟩, ⟨0, 1⟩, ⟨5600879, 143792640⟩, ⟨230521, 100000⟩⟩), (some ⟨(.splitA0 ⟨140519249, 920272896⟩ (.splitA1 ⟨5600879, 287585280⟩ .keep (.splitA0 ⟨244426783, 1840545792⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨452241851, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨525465281, 3681091584⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨317650213, 1840545792⟩ (.splitA1 ⟨5600879, 575170560⟩ .keep (.splitA0 ⟨598688711, 3681091584⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨671912141, 3681091584⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨51953767, 460136448⟩, ⟨317650213, 1840545792⟩, ⟨0, 1⟩, ⟨5600879, 143792640⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66119, 65536⟩, ⟨0, 65536⟩) ⟨115617, 100000⟩ 1164342852003891509039316189548199171006094966688361108317615560277225343597848116409365803591540599792249034625071845838222002406344327429942125609665932936430367201342854125411604941960477159706517717947788651219227260006816749721347956127758854545923674727576302260336016044256047360485091776843668790364163595915439198648073451479745867516107878226447260203458857815995903152860128288249043429428363591460069061648607509603045841103220701143669797254910306524430926868306142875736562187021804188694385046850051600076315492348801369009982273401402887588836579801334425656453360825477993909282180797461836691826110038475036002450544

theorem n6Chunk01475_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01475Box n6Chunk01475Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01476Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk01476Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65696, 65536⟩, ⟨0, 1⟩), (⟨65611, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109815, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 35948160⟩ .pruneRho (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep))) (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))) (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨198317, 100000⟩⟩), (some ⟨(.splitA0 ⟨6872991, 31953920⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨25200967, 191723520⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 25563136⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨11454985, 38344704⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨2290997, 25563136⟩, ⟨11454985, 38344704⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65702, 65536⟩, ⟨0, 65536⟩), (⟨65702, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112204, 100000⟩, (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨43528943, 306757632⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨71020907, 613515264⟩ .keep .keep) (.splitA0 ⟨71020907, 613515264⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨34364955, 204505088⟩ .keep .keep) (.splitA0 ⟨34364955, 204505088⟩ .keep .keep))) (.splitA0 ⟨43528943, 306757632⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨71020907, 613515264⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨25200967, 102252544⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨135168823, 613515264⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨167242781, 613515264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 25563136⟩, ⟨167242781, 613515264⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨202326, 100000⟩⟩), (some ⟨(.splitA0 ⟨222226709, 1227030528⟩ (.splitA1 ⟨5600879, 95861760⟩ .keep (.splitA0 ⟨332194565, 2454061056⟩ (.splitA1 ⟨5600879, 63907840⟩ .keep (.splitA0 ⟨552130277, 4908122112⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨258882661, 1636040704⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨185570757, 818020352⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨1001165689, 4908122112⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨1225683395, 4908122112⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 25563136⟩, ⟨1225683395, 4908122112⟩, ⟨0, 1⟩, ⟨5600879, 63907840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65727, 65536⟩, ⟨0, 65536⟩), (⟨65743, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113429, 100000⟩, (some ⟨(.splitA0 ⟨1665554819, 9816244224⟩ (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨2545297667, 19632488448⟩ (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨4304783363, 39264976896⟩ .keep .keep) (.splitA0 ⟨4304783363, 39264976896⟩ .keep .keep)) (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨1958802435, 13088325632⟩ .keep .keep) (.splitA0 ⟨1958802435, 13088325632⟩ .keep .keep))) (.splitA0 ⟨2545297667, 19632488448⟩ (.splitA1 ⟨16802637, 255631360⟩ (.splitA0 ⟨4304783363, 39264976896⟩ .keep .keep) (.splitA0 ⟨4304783363, 39264976896⟩ .keep .keep)) (.splitA1 ⟨16802637, 255631360⟩ (.splitA0 ⟨1958802435, 13088325632⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨1372307203, 6544162816⟩ (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨7448031247, 39264976896⟩ .keep .keep) (.splitA0 ⟨7448031247, 39264976896⟩ .keep .keep)) (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨9019655189, 39264976896⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨1372307203, 6544162816⟩ .pruneDef .pruneDef))), ⟨2290997, 25563136⟩, ⟨1225683395, 4908122112⟩, ⟨0, 1⟩, ⟨5600879, 63907840⟩, ⟨204767, 100000⟩⟩), (some ⟨(.splitA0 ⟨1665554819, 9816244224⟩ (.splitA1 ⟨5600879, 127815680⟩ .keep (.splitA0 ⟨2545297667, 19632488448⟩ .keep (.splitA1 ⟨16802637, 255631360⟩ (.splitA0 ⟨1958802435, 13088325632⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨1372307203, 6544162816⟩ (.splitA1 ⟨5600879, 255631360⟩ .keep (.splitA0 ⟨7448031247, 39264976896⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨9019655189, 39264976896⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨1372307203, 6544162816⟩ .pruneDef .pruneDef))), ⟨2290997, 25563136⟩, ⟨9019655189, 39264976896⟩, ⟨0, 1⟩, ⟨5600879, 63907840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65743, 65536⟩, ⟨0, 65536⟩) ⟨113884, 100000⟩ 22642885489651972235868336553682455338627032785585988094569787194079324216614646191988176885801723948219095361976667691434729807536710585071923946065016975921142878291296169979117299680521918952792731103004381405240652832620283931392635624549957640950583321080849915135257763657612970582006552328303691448508671410294315590562784354470965575079989684265531075075462910198015851468804395138716488905074654646919457169720479031948507794832999205872773081040806807154684339261826930840013566843001485628810876094062587546943207774747804550752048008294892222621000074560109680)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65693, 65536⟩, ⟨0, 1⟩), (⟨65610, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109197, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨168032, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨348683, 7189632⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65700, 65536⟩, ⟨0, 65536⟩), (⟨65701, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111578, 100000⟩, (some ⟨(.splitA0 ⟨10111807, 57517056⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep) (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .keep) (.splitA0 ⟨33124885, 230068224⟩ .keep .keep))) (.splitA0 ⟨12901271, 115034112⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .keep) (.splitA0 ⟨18480199, 230068224⟩ .pruneRho .pruneDef)) (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨33124885, 230068224⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨47769571, 230068224⟩ .keep .keep) (.splitA0 ⟨47769571, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨62414257, 230068224⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨194327, 100000⟩⟩), (some ⟨(.splitA0 ⟨88216799, 460136448⟩ (.splitA1 ⟨3700363, 63907840⟩ .keep (.splitA0 ⟨125177197, 920272896⟩ (.splitA1 ⟨11101089, 127815680⟩ .keep (.splitA0 ⟨199097993, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨301610795, 1840545792⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨227689999, 920272896⟩ (.splitA1 ⟨3700363, 127815680⟩ .keep (.splitA0 ⟨404123597, 1840545792⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨506636399, 1840545792⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨227689999, 920272896⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65734, 65536⟩, ⟨0, 65536⟩), (⟨65742, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112819, 100000⟩, (some ⟨(.splitA0 ⟨301610795, 1840545792⟩ (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨449452387, 3681091584⟩ (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨745135571, 7362183168⟩ .keep .keep) (.splitA0 ⟨745135571, 7362183168⟩ .keep .keep)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨1052673977, 7362183168⟩ .keep .keep) (.splitA0 ⟨1052673977, 7362183168⟩ .keep .keep))) (.splitA0 ⟨449452387, 3681091584⟩ (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨745135571, 7362183168⟩ .keep .keep) (.splitA0 ⟨745135571, 7362183168⟩ .keep .pruneDef)) (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨1052673977, 7362183168⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨756990793, 3681091584⟩ (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨1360212383, 7362183168⟩ .keep .keep) (.splitA0 ⟨1360212383, 7362183168⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨1667750789, 7362183168⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨227689999, 920272896⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨197985, 100000⟩⟩), (some ⟨(.splitA0 ⟨301610795, 1840545792⟩ (.splitA1 ⟨3700363, 63907840⟩ .keep (.splitA0 ⟨449452387, 3681091584⟩ (.splitA1 ⟨11101089, 127815680⟩ .keep (.splitA0 ⟨745135571, 7362183168⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11101089, 127815680⟩ (.splitA0 ⟨1052673977, 7362183168⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨756990793, 3681091584⟩ (.splitA1 ⟨3700363, 127815680⟩ .keep (.splitA0 ⟨1360212383, 7362183168⟩ .keep .pruneDef)) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨1667750789, 7362183168⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨18480199, 230068224⟩, ⟨1667750789, 7362183168⟩, ⟨0, 1⟩, ⟨11101089, 127815680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65747, 65536⟩, ⟨0, 65536⟩) ⟨113358, 100000⟩ 208843756858960758832425151753779295353401340965727822024825652383356414006508341448568389154516003128603608478504768865375622775831668694940289177650865639580971327078118902127066614862968057533049186583227261289923999604491053550418924714491200745740259894696125676252332122381986785528289471008907317453006850826937631194953879787271133741532495460939550964250555489323702237113192384039933238563083981253937132444111587608881213928474721210964034622786642950317085775176683249934902153782834948800774822206363874653122806999626982199366994435972133750605964638303766496889560659344063600)

theorem n6Chunk01476_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01476Box n6Chunk01476Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01477Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk01477Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65858, 65536⟩, ⟨0, 1⟩), (⟨65712, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109417, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨211060, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨8019709, 28758528⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨348683, 3594816⟩, ⟨1743415, 7189632⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65979, 65536⟩, ⟨0, 65536⟩), (⟨65970, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113647, 100000⟩, (some ⟨(.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨6624977, 57517056⟩ .pruneRho .keep) (.splitA0 ⟨6624977, 57517056⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨8717075, 57517056⟩ .keep .keep) (.splitA0 ⟨8717075, 57517056⟩ .keep .pruneDef))) (.splitA0 ⟨3835513, 28758528⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨10809173, 57517056⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨12901271, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6624977, 57517056⟩, ⟨12901271, 57517056⟩, ⟨0, 1⟩, ⟨5600879, 71896320⟩, ⟨231196, 100000⟩⟩), (some ⟨(.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨16388101, 115034112⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨29638055, 230068224⟩ .pruneRho (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨62414257, 460136448⟩ .pruneRho .keep) .keep)) (.splitA0 ⟨29638055, 230068224⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨56137963, 460136448⟩ .pruneRho .keep) (.splitA0 ⟨56137963, 460136448⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨62414257, 460136448⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨35914349, 230068224⟩ .keep (.splitA1 ⟨5600879, 575170560⟩ .keep .pruneDef)) (.splitA0 ⟨35914349, 230068224⟩ .pruneDef .pruneDef))) (.splitA0 ⟨16388101, 115034112⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨42190643, 230068224⟩ (.splitA1 ⟨5600879, 575170560⟩ (.splitA0 ⟨81243139, 460136448⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨56137963, 460136448⟩, ⟨2440781, 14379264⟩, ⟨0, 1⟩, ⟨5600879, 191723520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66097, 65536⟩, ⟨0, 65536⟩), (⟨66130, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨116515, 100000⟩, (some ⟨(.splitA0 ⟨134242955, 920272896⟩ (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨246518881, 1840545792⟩ (.splitA1 ⟨5600879, 766894080⟩ .pruneOut (.splitA0 ⟨471070733, 3681091584⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 766894080⟩ .pruneOut (.splitA0 ⟨515004791, 3681091584⟩ .keep .keep))) (.splitA0 ⟨246518881, 1840545792⟩ (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨471070733, 3681091584⟩ .pruneRho .keep) (.splitA0 ⟨471070733, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨515004791, 3681091584⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨5600879, 383447040⟩ (.splitA0 ⟨290452939, 1840545792⟩ (.splitA1 ⟨5600879, 766894080⟩ .pruneOut (.splitA0 ⟨558938849, 3681091584⟩ .keep .keep)) (.splitA1 ⟨5600879, 766894080⟩ .pruneOut (.splitA0 ⟨602872907, 3681091584⟩ .pruneDef .pruneDef))) (.splitA0 ⟨290452939, 1840545792⟩ (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨558938849, 3681091584⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))), ⟨56137963, 460136448⟩, ⟨290452939, 1840545792⟩, ⟨5600879, 766894080⟩, ⟨5600879, 191723520⟩, ⟨248512, 100000⟩⟩), none⟩] ((.splitA0 ⟨515004791, 3681091584⟩ (.splitA1 ⟨5600879, 306757632⟩ (.splitA0 ⟨12203905, 93192192⟩ (.splitA1 ⟨39206153, 3067576320⟩ .pruneRho (.splitA0 ⟨1862315903, 14724366336⟩ .pruneRho .pruneDef)) (.splitA1 ⟨39206153, 3067576320⟩ (.splitA0 ⟨1994118077, 14724366336⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 306757632⟩ (.splitA0 ⟨1095910669, 7362183168⟩ .pruneDef .pruneDef) .pruneDef)))

theorem n6Chunk01477_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01477Box n6Chunk01477Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01478Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk01478Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66180, 65536⟩, ⟨0, 1⟩), (⟨65953, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109241, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨212776, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3835513, 28758528⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨8019709, 28758528⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨10111807, 28758528⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨3835513, 28758528⟩, ⟨8019709, 28758528⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66333, 65536⟩, ⟨0, 65536⟩), (⟨66320, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112725, 100000⟩, (some ⟨(.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨8717075, 57517056⟩ .keep .keep) (.splitA0 ⟨8717075, 57517056⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨10809173, 57517056⟩ .keep .keep) (.splitA0 ⟨10809173, 57517056⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨12901271, 57517056⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨14993369, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3835513, 28758528⟩, ⟨14993369, 57517056⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨238863, 100000⟩⟩), (some ⟨(.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨38006447, 230068224⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨68690551, 460136448⟩ (.splitA1 ⟨475129, 47930880⟩ (.splitA0 ⟨130058759, 920272896⟩ .pruneRho .keep) (.splitA0 ⟨130058759, 920272896⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨68690551, 460136448⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨130058759, 920272896⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨144703445, 920272896⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨83335237, 460136448⟩ (.splitA1 ⟨475129, 47930880⟩ .keep (.splitA0 ⟨159348131, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 47930880⟩ .keep .pruneDef)) (.splitA0 ⟨83335237, 460136448⟩ .pruneDef .pruneDef))) (.splitA0 ⟨38006447, 230068224⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨52651133, 230068224⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨97979923, 460136448⟩ (.splitA1 ⟨475129, 47930880⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨130058759, 920272896⟩, ⟨22664395, 115034112⟩, ⟨0, 1⟩, ⟨475129, 15976960⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66581, 65536⟩, ⟨0, 65536⟩), (⟨66662, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨115823, 100000⟩, (some ⟨(.splitA0 ⟨311373919, 1840545792⟩ (.splitA1 ⟨475129, 31953920⟩ (.splitA0 ⟨571491437, 3681091584⟩ (.splitA1 ⟨475129, 63907840⟩ (.splitA0 ⟨1091726473, 7362183168⟩ .pruneRho .keep) (.splitA0 ⟨1091726473, 7362183168⟩ .keep .keep)) (.splitA1 ⟨475129, 63907840⟩ (.splitA0 ⟨1194239275, 7362183168⟩ .keep .keep) (.splitA0 ⟨1194239275, 7362183168⟩ .keep .keep))) (.splitA0 ⟨571491437, 3681091584⟩ (.splitA1 ⟨1425387, 63907840⟩ (.splitA0 ⟨1091726473, 7362183168⟩ .keep .keep) (.splitA0 ⟨1091726473, 7362183168⟩ .pruneDef .pruneDef)) (.splitA1 ⟨1425387, 63907840⟩ (.splitA0 ⟨1194239275, 7362183168⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 31953920⟩ (.splitA0 ⟨674004239, 3681091584⟩ (.splitA1 ⟨475129, 63907840⟩ (.splitA0 ⟨1296752077, 7362183168⟩ .keep .keep) (.splitA0 ⟨1296752077, 7362183168⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 63907840⟩ (.splitA0 ⟨1399264879, 7362183168⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨674004239, 3681091584⟩ .pruneDef .pruneDef))), ⟨130058759, 920272896⟩, ⟨1399264879, 7362183168⟩, ⟨0, 1⟩, ⟨1425387, 63907840⟩, ⟨249173, 100000⟩⟩), (some ⟨(.splitA0 ⟨2439734951, 14724366336⟩ (.splitA1 ⟨1425387, 127815680⟩ (.splitA0 ⟨4520675095, 29448732672⟩ (.splitA1 ⟨1425387, 255631360⟩ .pruneOut .keep) (.splitA1 ⟨1425387, 255631360⟩ .pruneOut (.splitA0 ⟨9400144997, 58897465344⟩ .pruneDef .pruneDef))) (.splitA0 ⟨4520675095, 29448732672⟩ (.splitA1 ⟨4276161, 255631360⟩ (.splitA0 ⟨8682555383, 58897465344⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨1425387, 127815680⟩ (.splitA0 ⟨5238264709, 29448732672⟩ (.splitA1 ⟨1425387, 255631360⟩ .pruneOut .pruneDef) .pruneDef) .pruneDef)), ⟨130058759, 920272896⟩, ⟨4520675095, 29448732672⟩, ⟨1425387, 255631360⟩, ⟨1425387, 127815680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨16006, 65536⟩) ⟨118069, 100000⟩ 855424028094303268177613421583479993767531892595621159013685872162227871770658166573336121976897548814760380328393774678198459189222466983218834150458568098114202865042161187155188089794130227284218134580998025433246358247324990380358083179936733428517010390835465649259226263479777770688296478229991265448737332392481679857655405716581174547436471967511097429534961232423011743148711450020415703868609333284947440110905592024039645304076669385665074984009920688381719255281633014585197699711556697907530783730492349865355095369560584496095292602330444298014695469335726618760626008269344595056

theorem n6Chunk01478_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01478Box n6Chunk01478Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01479Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk01479Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66195, 65536⟩, ⟨0, 1⟩), (⟨66039, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109683, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 2396544⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨241773, 100000⟩⟩), (some ⟨(.splitA0 ⟨3835513, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨10111807, 57517056⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨4532879, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1046049, 3195392⟩ .pruneDef .pruneDef) .pruneDef)), ⟨10111807, 57517056⟩, ⟨5927611, 28758528⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨2440781, 12781568⟩ .pruneDef .pruneDef))

theorem n6Chunk01479_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01479Box n6Chunk01479Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01480Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk01480Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66246, 65536⟩, ⟨0, 1⟩), (⟨66151, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111996, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨271506, 100000⟩⟩), none⟩] ((.splitA0 ⟨4532879, 14379264⟩ .pruneDef .pruneDef))

theorem n6Chunk01480_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01480Box n6Chunk01480Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01481Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk01481Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65709, 65536⟩, ⟨0, 1⟩), (⟨65590, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111402, 100000⟩, (some ⟨(.splitA0 ⟨6671653, 35948160⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep))) (.splitA0 ⟨6671653, 71896320⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 47930880⟩ .keep .keep) (.splitA0 ⟨6671653, 47930880⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))) (.splitA0 ⟨6671653, 23965440⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨6671653, 28758528⟩ .keep .keep) (.splitA0 ⟨6671653, 28758528⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨46701571, 143792640⟩ .keep .keep) (.splitA0 ⟨46701571, 143792640⟩ .keep .keep))))), ⟨6671653, 71896320⟩, ⟨6671653, 17974080⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨201484, 100000⟩⟩), (some ⟨(.splitA0 ⟨6671653, 28758528⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨46701571, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨73388183, 575170560⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨86731489, 287585280⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨73388183, 575170560⟩, ⟨86731489, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65692, 65536⟩, ⟨0, 65536⟩), (⟨65694, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113914, 100000⟩, (some ⟨(.splitA0 ⟨246851161, 1150341120⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨393627527, 2300682240⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨687180259, 4601364480⟩ .keep .keep) (.splitA0 ⟨687180259, 4601364480⟩ .keep .keep)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨887329849, 4601364480⟩ .keep .keep) (.splitA0 ⟨887329849, 4601364480⟩ .keep .pruneDef))) (.splitA0 ⟨393627527, 2300682240⟩ (.splitA1 ⟨475129, 3994240⟩ (.splitA0 ⟨687180259, 4601364480⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨593777117, 2300682240⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨1087479439, 4601364480⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨1287629029, 4601364480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨73388183, 575170560⟩, ⟨1287629029, 4601364480⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨230116, 100000⟩⟩), (some ⟨(.splitA0 ⟨1874734493, 9202728960⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨3048945421, 18405457920⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨5397367277, 36810915840⟩ .pruneRho (.splitA1 ⟨475129, 47930880⟩ .pruneOut (.splitA0 ⟨11495258119, 73621831680⟩ .pruneRho .keep))) (.splitA0 ⟨5397367277, 36810915840⟩ .pruneRho (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨11495258119, 73621831680⟩ .keep .keep) (.splitA0 ⟨11495258119, 73621831680⟩ .keep .keep)))) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨6798414407, 36810915840⟩ (.splitA1 ⟨475129, 47930880⟩ .pruneOut (.splitA0 ⟨12896305249, 73621831680⟩ .keep .keep)) (.splitA1 ⟨475129, 47930880⟩ .pruneOut (.splitA0 ⟨14297352379, 73621831680⟩ .keep .keep))) (.splitA0 ⟨6798414407, 36810915840⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨12896305249, 73621831680⟩ .keep .keep) .pruneDef) .pruneDef))) (.splitA0 ⟨3048945421, 18405457920⟩ (.splitA1 ⟨475129, 7988480⟩ (.splitA0 ⟨5397367277, 36810915840⟩ (.splitA1 ⟨475129, 9586176⟩ (.splitA0 ⟨10094210989, 73621831680⟩ .pruneRho .keep) (.splitA0 ⟨10094210989, 73621831680⟩ .pruneRho .pruneDef)) (.splitA1 ⟨475129, 9586176⟩ (.splitA0 ⟨11495258119, 73621831680⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨4449992551, 18405457920⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨8199461537, 36810915840⟩ (.splitA1 ⟨475129, 47930880⟩ .pruneOut .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨10094210989, 73621831680⟩, ⟨1874734493, 9202728960⟩, ⟨475129, 47930880⟩, ⟨475129, 9586176⟩, ⟨257644, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65740, 65536⟩, ⟨0, 65536⟩), (⟨65793, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨116649, 100000⟩, (some ⟨(.splitA0 ⟨25092086933, 147243663360⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨45280508911, 294487326720⟩ (.splitA1 ⟨475129, 23965440⟩ .pruneRho (.splitA0 ⟨85657352867, 588974653440⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨95464682777, 588974653440⟩ .keep .keep) (.splitA0 ⟨95464682777, 588974653440⟩ .keep .keep))) (.splitA0 ⟨45280508911, 294487326720⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨85657352867, 588974653440⟩ .pruneRho .keep) (.splitA0 ⟨85657352867, 588974653440⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨95464682777, 588974653440⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨55087838821, 294487326720⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨105272012687, 588974653440⟩ .keep .keep) (.splitA0 ⟨105272012687, 588974653440⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨115079342597, 588974653440⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨55087838821, 294487326720⟩ .pruneDef .pruneDef))), ⟨10094210989, 73621831680⟩, ⟨115079342597, 588974653440⟩, ⟨475129, 47930880⟩, ⟨475129, 9586176⟩, ⟨256744, 100000⟩⟩), (some ⟨(.splitA0 ⟨195833030509, 1177949306880⟩ (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨357340406333, 2355898613760⟩ .pruneRho (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨749006467351, 4711797227520⟩ .pruneRho .keep) .pruneDef)) (.splitA0 ⟨357340406333, 2355898613760⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 15976960⟩ (.splitA0 ⟨425991715703, 2355898613760⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨817657776721, 4711797227520⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨749006467351, 4711797227520⟩, ⟨195833030509, 1177949306880⟩, ⟨475129, 47930880⟩, ⟨475129, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨15785, 65536⟩) ⟨118348, 100000⟩ 2192166381902129368761597045092783134535243684858880819425301370498169243185842844688853028433907259702799050644379182739683089956854936393513817411354630580248905399427926510895683807087686810119907828008307028628092935366329574161279478202352842235250389852317094118546249223787886839847963665730600420135292325938518437287101501181395711363595476006290518509764559338140941959293187492397260051821609439294437605149384025665953798471021068967312848)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65707, 65536⟩, ⟨0, 1⟩), (⟨65589, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110705, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 71896320⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨11302427, 23965440⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨11302427, 17974080⟩, ⟨200996, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 35948160⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨11302427, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨3386161, 35948160⟩, ⟨44020093, 143792640⟩, ⟨0, 1⟩, ⟨11302427, 71896320⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65690, 65536⟩, ⟨0, 65536⟩), (⟨65693, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113200, 100000⟩, (some ⟨(.splitA0 ⟨57564737, 287585280⟩ (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨16930805, 115034112⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨138832601, 1150341120⟩ .pruneRho .keep) (.splitA0 ⟨138832601, 1150341120⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨199783499, 1150341120⟩ .keep .keep) (.splitA0 ⟨199783499, 1150341120⟩ .keep .keep))) (.splitA0 ⟨16930805, 115034112⟩ (.splitA1 ⟨11302427, 95861760⟩ (.splitA0 ⟨138832601, 1150341120⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨11302427, 143792640⟩ (.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨260734397, 1150341120⟩ .keep .keep) .pruneDef) (.splitA1 ⟨11302427, 287585280⟩ (.splitA0 ⟨64337059, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3386161, 35948160⟩, ⟨64337059, 230068224⟩, ⟨0, 1⟩, ⟨11302427, 95861760⟩, ⟨224064, 100000⟩⟩), (some ⟨(.splitA0 ⟨430042447, 2300682240⟩ (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨646756751, 4601364480⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1080185359, 9202728960⟩ .pruneRho (.splitA1 ⟨11302427, 766894080⟩ .pruneRho (.splitA0 ⟨2373698861, 18405457920⟩ .pruneRho .keep))) (.splitA0 ⟨1080185359, 9202728960⟩ .pruneRho (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨2373698861, 18405457920⟩ .pruneRho .keep) .keep))) (.splitA1 ⟨11302427, 383447040⟩ .keep (.splitA0 ⟨301368329, 1840545792⟩ (.splitA1 ⟨11302427, 255631360⟩ .keep (.splitA0 ⟨2800355147, 18405457920⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨3227011433, 18405457920⟩ .pruneDef .pruneDef) .pruneDef)))) (.splitA0 ⟨646756751, 4601364480⟩ (.splitA1 ⟨11302427, 127815680⟩ (.splitA0 ⟨1080185359, 9202728960⟩ .pruneRho (.splitA1 ⟨11302427, 153378816⟩ (.splitA0 ⟨2373698861, 18405457920⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) .pruneDef)) (.splitA1 ⟨11302427, 191723520⟩ (.splitA0 ⟨1073413037, 4601364480⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨1933497931, 9202728960⟩ (.splitA1 ⟨11302427, 766894080⟩ .keep (.splitA0 ⟨3653667719, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 766894080⟩ (.splitA0 ⟨816064801, 3681091584⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨11302427, 383447040⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨1080185359, 9202728960⟩, ⟨816064801, 3681091584⟩, ⟨0, 1⟩, ⟨11302427, 191723520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65729, 65536⟩, ⟨0, 65536⟩), (⟨65774, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨115444, 100000⟩, (some ⟨(.splitA0 ⟨6240694723, 36810915840⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨10561436159, 73621831680⟩ (.splitA1 ⟨11302427, 766894080⟩ .pruneRho (.splitA0 ⟨19202919031, 147243663360⟩ .pruneRho .keep)) (.splitA1 ⟨11302427, 766894080⟩ (.splitA0 ⟨4608565121, 29448732672⟩ .keep .keep) (.splitA0 ⟨4608565121, 29448732672⟩ .keep .keep))) (.splitA0 ⟨10561436159, 73621831680⟩ (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨19202919031, 147243663360⟩ .keep .keep) (.splitA0 ⟨19202919031, 147243663360⟩ .keep .keep)) (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨4608565121, 29448732672⟩ .keep .keep) (.splitA0 ⟨4608565121, 29448732672⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨14401342733, 73621831680⟩ (.splitA1 ⟨11302427, 766894080⟩ (.splitA0 ⟨26882732179, 147243663360⟩ .keep .keep) (.splitA0 ⟨26882732179, 147243663360⟩ .keep .keep)) (.splitA1 ⟨11302427, 766894080⟩ (.splitA0 ⟨30722638753, 147243663360⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨14401342733, 73621831680⟩ (.splitA1 ⟨11302427, 255631360⟩ .pruneDef .pruneDef) .pruneDef))), ⟨1080185359, 9202728960⟩, ⟨816064801, 3681091584⟩, ⟨0, 1⟩, ⟨11302427, 191723520⟩, ⟨241383, 100000⟩⟩), (some ⟨(.splitA0 ⟨6240694723, 36810915840⟩ (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨10561436159, 73621831680⟩ (.splitA1 ⟨11302427, 766894080⟩ .pruneRho (.splitA0 ⟨19202919031, 147243663360⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨10561436159, 73621831680⟩ (.splitA1 ⟨11302427, 255631360⟩ .keep (.splitA0 ⟨19202919031, 147243663360⟩ .keep .pruneDef)) (.splitA1 ⟨11302427, 255631360⟩ (.splitA0 ⟨4608565121, 29448732672⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11302427, 383447040⟩ (.splitA0 ⟨14401342733, 73621831680⟩ (.splitA1 ⟨11302427, 766894080⟩ .keep (.splitA0 ⟨26882732179, 147243663360⟩ .pruneDef .pruneDef)) (.splitA1 ⟨11302427, 766894080⟩ (.splitA0 ⟨30722638753, 147243663360⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨1080185359, 9202728960⟩, ⟨14401342733, 73621831680⟩, ⟨0, 1⟩, ⟨11302427, 191723520⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65754, 65536⟩, ⟨0, 65536⟩) ⟨116118, 100000⟩ 2454946563922117312616119335156375268661484068641189415349946646074174034267449997710858643489378443723082402975237353006302357413544920529144628253632636877891676523061281404383429365095801696383059253749863858694451361895713515450119712421732159730037860308552310733863356285207608508056582014299360064632213040177692498817366043394707100531174318004786690438534932273184665766606802295784482258609255648333138012969148965749425432613659194029544259539401085208083943595006423291686462638308576451580406202069046521065332763326145593655995844685298800)

theorem n6Chunk01481_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01481Box n6Chunk01481Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01482Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk01482Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65883, 65536⟩, ⟨0, 1⟩), (⟨65677, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110835, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨237621, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨37247771, 287585280⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨37247771, 287585280⟩, ⟨3386161, 14379264⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65974, 65536⟩, ⟨0, 65536⟩), (⟨65966, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨115504, 100000⟩, (some ⟨(.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨179466533, 1150341120⟩ .pruneRho (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨77881703, 460136448⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨240417431, 1150341120⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨450359413, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨511310311, 2300682240⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨179466533, 1150341120⟩, ⟨240417431, 1150341120⟩, ⟨0, 1⟩, ⟨475129, 11982720⟩, ⟨255626, 100000⟩⟩), none⟩] ((.splitA0 ⟨104970991, 575170560⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨77881703, 460136448⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef))

theorem n6Chunk01482_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01482Box n6Chunk01482Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01483Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk01483Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65879, 65536⟩, ⟨0, 1⟩), (⟨65627, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110952, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨198311, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨37247771, 287585280⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨98198669, 287585280⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨44020093, 143792640⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨98198669, 287585280⟩ .pruneDef .keep))))), ⟨37247771, 287585280⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65879, 65536⟩, ⟨0, 65536⟩), (⟨65627, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110952, 100000⟩, (some ⟨(.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨511310311, 2300682240⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨362319227, 1150341120⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨653529073, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨159149567, 460136448⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨362319227, 1150341120⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .keep))))), ⟨37247771, 287585280⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨221645, 100000⟩⟩), (some ⟨(.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨369091549, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨667073717, 4601364480⟩ .keep .keep) (.splitA0 ⟨667073717, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨809292479, 4601364480⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨511310311, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨951511241, 4601364480⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1093730003, 4601364480⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨362319227, 1150341120⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨653529073, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨247189753, 920272896⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1378167527, 4601364480⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨362319227, 1150341120⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨159149567, 460136448⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneDef (.splitA0 ⟨1662605051, 4601364480⟩ .pruneDef .keep))))))), ⟨37247771, 287585280⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨227334, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65879, 65536⟩, ⟨0, 65536⟩), (⟨65627, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110952, 100000⟩, (some ⟨(.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨511310311, 2300682240⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨362319227, 1150341120⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨653529073, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨362319227, 1150341120⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .keep))))), ⟨37247771, 287585280⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨221645, 100000⟩⟩), (some ⟨(.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨369091549, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨667073717, 4601364480⟩ .keep .keep) (.splitA0 ⟨667073717, 4601364480⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨809292479, 4601364480⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨511310311, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨951511241, 4601364480⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1093730003, 4601364480⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨362319227, 1150341120⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨653529073, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨247189753, 920272896⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1378167527, 4601364480⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨37247771, 287585280⟩, ⟨653529073, 2300682240⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨227334, 100000⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65820, 65536⟩, ⟨0, 65536⟩) ⟨114827, 100000⟩ 261913905922903743862813766440733149206063600014795404726327964988295412085018420346659937822069806679936868229425903214754548107426807720692587915996963710064253009046765437571688318255182317870791702327649515654530865226306092711073037259086339156722383125021201207243989292636281031851129707575497899866504731272188148986608900089561669930922519132772082677223005825221613458579328115775150356830211158634466699413897821566787962787835495111488143454463283518099844668718915181644778613262296655638783146739492799672865882306841643668796205125670155377021894700923830971055161900022805664259753166629873357073883373455264060872954834353441571434272187729614668301815865878905884462240545648138238257434291333294963472065346432324432762564375767018684723124047049881334318744299450464334634448

theorem n6Chunk01483_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01483Box n6Chunk01483Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01484Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk01484Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65705, 65536⟩, ⟨0, 1⟩), (⟨65588, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110001, 100000⟩, (some ⟨(.splitA0 ⟨2290997, 11982720⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 23965440⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep))) (.splitA0 ⟨2290997, 23965440⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep) (.splitA0 ⟨2290997, 47930880⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 15976960⟩ .keep .keep) (.splitA0 ⟨2290997, 15976960⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))) (.splitA0 ⟨2290997, 7988480⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2290997, 9586176⟩ .keep .keep) (.splitA0 ⟨2290997, 9586176⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨16036979, 47930880⟩ .keep .keep) (.splitA0 ⟨16036979, 47930880⟩ .keep .keep))))), ⟨2290997, 47930880⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨200674, 100000⟩⟩), (some ⟨(.splitA0 ⟨6872991, 31953920⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨25200967, 191723520⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2290997, 25563136⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨11454985, 38344704⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨2290997, 25563136⟩, ⟨11454985, 38344704⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65695, 65536⟩, ⟨0, 65536⟩), (⟨65698, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112747, 100000⟩, (some ⟨(.splitA0 ⟨29782961, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨43528943, 306757632⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨71020907, 613515264⟩ .pruneRho .keep) (.splitA0 ⟨71020907, 613515264⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨34364955, 204505088⟩ .keep .keep) (.splitA0 ⟨34364955, 204505088⟩ .keep .keep))) (.splitA0 ⟨43528943, 306757632⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨71020907, 613515264⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨25200967, 102252544⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨135168823, 613515264⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨167242781, 613515264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 25563136⟩, ⟨167242781, 613515264⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨220386, 100000⟩⟩), (some ⟨(.splitA0 ⟨222226709, 1227030528⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨332194565, 2454061056⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨552130277, 4908122112⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨332194565, 2454061056⟩ (.splitA1 ⟨5600879, 63907840⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨185570757, 818020352⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨1225683395, 4908122112⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨2290997, 25563136⟩, ⟨185570757, 818020352⟩, ⟨0, 1⟩, ⟨5600879, 63907840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65735, 65536⟩, ⟨0, 65536⟩), (⟨65761, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114531, 100000⟩, (some ⟨(.splitA0 ⟨258882661, 1636040704⟩ (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨405506469, 3272081408⟩ (.splitA1 ⟨5600879, 255631360⟩ .pruneRho (.splitA0 ⟨698754085, 6544162816⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨923271791, 6544162816⟩ .keep .keep) (.splitA0 ⟨923271791, 6544162816⟩ .keep .keep))) (.splitA0 ⟨405506469, 3272081408⟩ (.splitA1 ⟨16802637, 255631360⟩ (.splitA0 ⟨698754085, 6544162816⟩ .pruneRho .keep) (.splitA0 ⟨698754085, 6544162816⟩ .pruneRho .pruneDef)) (.splitA1 ⟨16802637, 255631360⟩ (.splitA0 ⟨923271791, 6544162816⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 127815680⟩ (.splitA0 ⟨630024175, 3272081408⟩ (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨1147789497, 6544162816⟩ .keep .keep) (.splitA0 ⟨1147789497, 6544162816⟩ .keep .keep)) (.splitA1 ⟨5600879, 255631360⟩ (.splitA0 ⟨1372307203, 6544162816⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨630024175, 3272081408⟩ .pruneDef .pruneDef))), ⟨698754085, 6544162816⟩, ⟨185570757, 818020352⟩, ⟨0, 1⟩, ⟨16802637, 255631360⟩, ⟨228091, 100000⟩⟩), (some ⟨(.splitA0 ⟨2183320141, 13088325632⟩ (.splitA1 ⟨16802637, 511262720⟩ (.splitA0 ⟨3580828311, 26176651264⟩ (.splitA1 ⟨16802637, 1022525440⟩ (.splitA0 ⟨6375844651, 52353302528⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨3580828311, 26176651264⟩ (.splitA1 ⟨50407911, 1022525440⟩ .keep (.splitA0 ⟨6375844651, 52353302528⟩ .keep .pruneDef)) (.splitA1 ⟨50407911, 1022525440⟩ (.splitA0 ⟨7947468593, 52353302528⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨16802637, 511262720⟩ (.splitA0 ⟨5152452253, 26176651264⟩ (.splitA1 ⟨16802637, 1022525440⟩ .keep (.splitA0 ⟨9519092535, 52353302528⟩ .keep .pruneDef)) (.splitA1 ⟨16802637, 1022525440⟩ (.splitA0 ⟨11090716477, 52353302528⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨698754085, 6544162816⟩, ⟨11090716477, 52353302528⟩, ⟨0, 1⟩, ⟨16802637, 255631360⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65742, 65536⟩, ⟨0, 65536⟩) ⟨114997, 100000⟩ 22642885489651972235868336553682455338627032785585988094569787194079324216614646191988176885801723948219095361976667691434729807536710585071923946065016975921142878291296169979117299680521918952792731103004385675423558016286437147463271066528084475336757169870519518912066984578666432636254232314932353815039656067408098051165158088056274749428735218842570666798236899663820732292710877171954616325670522779689396351212487785154149225179980984461913681046104985832084354987720476906899999213620835082810694438295827815528634303134920845504020820704052543070771577486146672)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65703, 65536⟩, ⟨0, 1⟩), (⟨65586, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109390, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨3700363, 7988480⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨3700363, 5991360⟩, ⟨170570, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨1743415, 19172352⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨3700363, 11982720⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨3700363, 23965440⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 23965440⟩ (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨8717075, 28758528⟩, ⟨0, 1⟩, ⟨3700363, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65693, 65536⟩, ⟨0, 65536⟩), (⟨65697, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112072, 100000⟩, (some ⟨(.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨33124885, 230068224⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨54045865, 460136448⟩ .keep .keep) (.splitA0 ⟨54045865, 460136448⟩ .keep .keep)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨8717075, 51126272⟩ .keep .keep) (.splitA0 ⟨8717075, 51126272⟩ .keep .keep))) (.splitA0 ⟨33124885, 230068224⟩ (.splitA1 ⟨3700363, 31953920⟩ (.splitA0 ⟨54045865, 460136448⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨3700363, 47930880⟩ (.splitA0 ⟨19177565, 76689408⟩ (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨102861485, 460136448⟩ .keep .keep) (.splitA0 ⟨102861485, 460136448⟩ .pruneDef .pruneDef)) (.splitA1 ⟨3700363, 95861760⟩ (.splitA0 ⟨127269295, 460136448⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨127269295, 460136448⟩, ⟨0, 1⟩, ⟨3700363, 31953920⟩, ⟨205192, 100000⟩⟩), (some ⟨(.splitA0 ⟨169111255, 920272896⟩ (.splitA1 ⟨3700363, 63907840⟩ .keep (.splitA0 ⟨252795175, 1840545792⟩ (.splitA1 ⟨11101089, 127815680⟩ .keep (.splitA0 ⟨420163015, 3681091584⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨3700363, 63907840⟩ (.splitA0 ⟨47072205, 204505088⟩ (.splitA1 ⟨3700363, 127815680⟩ .keep .pruneDef) (.splitA1 ⟨3700363, 127815680⟩ (.splitA0 ⟨932727025, 3681091584⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨47072205, 204505088⟩, ⟨0, 1⟩, ⟨11101089, 127815680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65733, 65536⟩, ⟨0, 65536⟩), (⟨65761, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113894, 100000⟩, (some ⟨(.splitA0 ⟨197005895, 1227030528⟩ (.splitA1 ⟨11101089, 255631360⟩ (.splitA0 ⟨102861485, 818020352⟩ (.splitA1 ⟨11101089, 511262720⟩ (.splitA0 ⟨531741575, 4908122112⟩ .pruneRho .keep) (.splitA0 ⟨531741575, 4908122112⟩ .keep .keep)) (.splitA1 ⟨11101089, 511262720⟩ (.splitA0 ⟨702596245, 4908122112⟩ .keep .keep) (.splitA0 ⟨702596245, 4908122112⟩ .keep .keep))) (.splitA0 ⟨102861485, 818020352⟩ (.splitA1 ⟨33303267, 511262720⟩ (.splitA0 ⟨531741575, 4908122112⟩ .keep .keep) (.splitA0 ⟨531741575, 4908122112⟩ .keep .keep)) (.splitA1 ⟨33303267, 511262720⟩ (.splitA0 ⟨702596245, 4908122112⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨11101089, 255631360⟩ (.splitA0 ⟨479439125, 2454061056⟩ (.splitA1 ⟨11101089, 511262720⟩ (.splitA0 ⟨291150305, 1636040704⟩ .keep .keep) (.splitA0 ⟨291150305, 1636040704⟩ .keep .keep)) (.splitA1 ⟨11101089, 511262720⟩ (.splitA0 ⟨1044305585, 4908122112⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨479439125, 2454061056⟩ .pruneDef .pruneDef))), ⟨1743415, 19172352⟩, ⟨47072205, 204505088⟩, ⟨0, 1⟩, ⟨11101089, 127815680⟩, ⟨218547, 100000⟩⟩), (some ⟨(.splitA0 ⟨197005895, 1227030528⟩ (.splitA1 ⟨11101089, 255631360⟩ (.splitA0 ⟨102861485, 818020352⟩ (.splitA1 ⟨11101089, 511262720⟩ (.splitA0 ⟨531741575, 4908122112⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨102861485, 818020352⟩ (.splitA1 ⟨33303267, 511262720⟩ .keep (.splitA0 ⟨531741575, 4908122112⟩ .keep .pruneDef)) (.splitA1 ⟨33303267, 511262720⟩ (.splitA0 ⟨702596245, 4908122112⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨11101089, 255631360⟩ (.splitA0 ⟨479439125, 2454061056⟩ (.splitA1 ⟨11101089, 511262720⟩ .keep (.splitA0 ⟨291150305, 1636040704⟩ .keep .pruneDef)) (.splitA1 ⟨11101089, 511262720⟩ (.splitA0 ⟨1044305585, 4908122112⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨1044305585, 4908122112⟩, ⟨0, 1⟩, ⟨11101089, 127815680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65749, 65536⟩, ⟨0, 65536⟩) ⟨114302, 100000⟩ 3341500109743372141318802428060468725654421455451645152397210438133702624104133463177094226472256050057657735656077149899302755666293988868423338445949701483018045934707264071266904782373806945847096261653930582959740854615661731479346035061402940982746491012087553031301744848498480980499352195317880501109911537258023495806125545827502130180725099909233843799488751328638081253266659659597044682993042240527503849729029260283818061448457364560946445807433500901756102382133520265658542799941305323290726420201463731248761738957705499550241167234447759925257977149015282786357205734986185840)

theorem n6Chunk01484_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01484Box n6Chunk01484Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01485Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨19, 512⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk01485Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65874, 65536⟩, ⟨0, 1⟩), (⟨65672, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109602, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨213204, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨8019709, 28758528⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨348683, 3594816⟩, ⟨1743415, 7189632⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65969, 65536⟩, ⟨0, 65536⟩), (⟨65963, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114170, 100000⟩, (some ⟨(.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ .pruneRho (.splitA0 ⟨6624977, 57517056⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨8717075, 57517056⟩ .keep .keep) (.splitA0 ⟨8717075, 57517056⟩ .keep .pruneDef))) (.splitA0 ⟨3835513, 28758528⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨10809173, 57517056⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨12901271, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨6624977, 57517056⟩, ⟨12901271, 57517056⟩, ⟨0, 1⟩, ⟨5600879, 71896320⟩, ⟨242577, 100000⟩⟩), none⟩] ((.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨16388101, 115034112⟩ (.splitA1 ⟨5600879, 287585280⟩ .pruneRho (.splitA0 ⟨29638055, 230068224⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨35914349, 230068224⟩ (.splitA1 ⟨5600879, 575170560⟩ .pruneOut (.splitA0 ⟨68690551, 460136448⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 575170560⟩ .pruneOut .pruneDef)) .pruneDef)) (.splitA0 ⟨16388101, 115034112⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨5600879, 287585280⟩ (.splitA0 ⟨42190643, 230068224⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)))

theorem n6Chunk01485_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01485Box n6Chunk01485Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01486Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk01486Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65870, 65536⟩, ⟨0, 1⟩), (⟨65623, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109658, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨5600879, 35948160⟩ .pruneRho (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨198025, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 19172352⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 19172352⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨6624977, 19172352⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨6624977, 19172352⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65788, 65536⟩, ⟨0, 65536⟩), (⟨65815, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111967, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨5927611, 38344704⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨3138147, 25563136⟩ .pruneRho .keep) (.splitA0 ⟨3138147, 25563136⟩ .keep .keep)) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨14296003, 76689408⟩ .keep .keep) (.splitA0 ⟨14296003, 76689408⟩ .keep .keep))) (.splitA0 ⟨5927611, 38344704⟩ (.splitA1 ⟨5600879, 47930880⟩ (.splitA0 ⟨3138147, 25563136⟩ .keep .keep) (.splitA0 ⟨3138147, 25563136⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5600879, 47930880⟩ .pruneDef .pruneDef))) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨10809173, 38344704⟩ (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨19177565, 76689408⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 143792640⟩ (.splitA0 ⟨8019709, 25563136⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨8019709, 25563136⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨220335, 100000⟩⟩), (some ⟨(.splitA0 ⟨31032787, 153378816⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨14993369, 102252544⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨72874747, 613515264⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨14993369, 102252544⟩ (.splitA1 ⟨5600879, 63907840⟩ .keep (.splitA0 ⟨72874747, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨107045681, 613515264⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨79151041, 306757632⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 191723520⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨79151041, 306757632⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65874, 65536⟩, ⟨0, 65536⟩), (⟨65925, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113908, 100000⟩, (some ⟨(.splitA0 ⟨107045681, 613515264⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨162834961, 1227030528⟩ (.splitA1 ⟨5600879, 191723520⟩ .pruneRho (.splitA0 ⟨274413521, 2454061056⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨376926323, 2454061056⟩ .keep .keep) (.splitA0 ⟨376926323, 2454061056⟩ .keep .keep))) (.splitA0 ⟨162834961, 1227030528⟩ (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨274413521, 2454061056⟩ .pruneRho .keep) (.splitA0 ⟨274413521, 2454061056⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨376926323, 2454061056⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨265347763, 1227030528⟩ (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨479439125, 2454061056⟩ .keep .keep) (.splitA0 ⟨479439125, 2454061056⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ (.splitA0 ⟨581951927, 2454061056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨1743415, 19172352⟩, ⟨581951927, 2454061056⟩, ⟨0, 1⟩, ⟨5600879, 47930880⟩, ⟨228808, 100000⟩⟩), (some ⟨(.splitA0 ⟨805109047, 4908122112⟩ (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨1251423287, 9816244224⟩ (.splitA1 ⟨5600879, 191723520⟩ .pruneRho (.splitA0 ⟨2144051767, 19632488448⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨1251423287, 9816244224⟩ (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨2144051767, 19632488448⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨5600879, 63907840⟩ (.splitA0 ⟨2861641381, 19632488448⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨5600879, 95861760⟩ (.splitA0 ⟨1969012901, 9816244224⟩ (.splitA1 ⟨5600879, 191723520⟩ .keep (.splitA0 ⟨3579230995, 19632488448⟩ .keep .pruneDef)) (.splitA1 ⟨5600879, 191723520⟩ .keep .pruneDef)) .pruneDef)), ⟨2144051767, 19632488448⟩, ⟨581951927, 2454061056⟩, ⟨0, 1⟩, ⟨5600879, 63907840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65889, 65536⟩, ⟨0, 65536⟩) ⟨114561, 100000⟩ 751656046909603074971404740159491953435626536201268100655574221300231701128795622999833418684448958900631212191668093920787243938352976251574359493332984153538794827133066086542192230571391428278101559134058337513553778354441653686254728070851583541993703210141491683772804987514986323795273508890648145255109013713056630645177813515766194800848223046146843372378743569291618485336691141190193110653279826313326128539424062528526766511499015318090533911558591858915027702642745376147179805743455296585490792124751351088593652278559827601627116699752514984074424833656821175185484590510470859922904769117462142422701820706050758551098786813516991051373391080022168587996093573400928890639570485811930198996082718155485524446972025149140629307390865276016

theorem n6Chunk01486_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01486Box n6Chunk01486Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01487Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩

def n6Chunk01487Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66228, 65536⟩, ⟨0, 1⟩), (⟨65828, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109588, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨237131, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3835513, 28758528⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨8019709, 28758528⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨3835513, 28758528⟩, ⟨8019709, 28758528⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66301, 65536⟩, ⟨0, 65536⟩), (⟨66296, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113695, 100000⟩, (some ⟨(.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨8717075, 57517056⟩ .pruneRho .keep) (.splitA0 ⟨8717075, 57517056⟩ .pruneRho .pruneDef)) (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨10809173, 57517056⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨475129, 11982720⟩ (.splitA0 ⟨12901271, 57517056⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 11982720⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨8717075, 57517056⟩, ⟨1743415, 7189632⟩, ⟨0, 1⟩, ⟨475129, 11982720⟩, ⟨250515, 100000⟩⟩), none⟩] ((.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨40098545, 230068224⟩ (.splitA1 ⟨475129, 47930880⟩ .pruneOut (.splitA0 ⟨74966845, 460136448⟩ .pruneRho .pruneDef)) (.splitA1 ⟨475129, 47930880⟩ .pruneOut .pruneDef)) (.splitA0 ⟨40098545, 230068224⟩ .pruneDef .pruneDef)) (.splitA1 ⟨475129, 23965440⟩ (.splitA0 ⟨50559035, 230068224⟩ .pruneDef .pruneDef) .pruneDef)))

theorem n6Chunk01487_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01487Box n6Chunk01487Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01488Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk01488Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65915, 65536⟩, ⟨0, 1⟩), (⟨65549, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111323, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨227082, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨37247771, 287585280⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨98198669, 287585280⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨44020093, 143792640⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨98198669, 287585280⟩ .pruneDef .keep))))), ⟨37247771, 287585280⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65915, 65536⟩, ⟨0, 65536⟩), (⟨65549, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111323, 100000⟩, (some ⟨(.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨369091549, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨511310311, 2300682240⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨362319227, 1150341120⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨653529073, 2300682240⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨362319227, 1150341120⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .keep))))), ⟨37247771, 287585280⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨224172, 100000⟩⟩), (some ⟨(.splitA0 ⟨145604923, 575170560⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 230068224⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨369091549, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ .pruneRho (.splitA0 ⟨667073717, 4601364480⟩ .pruneRho .pruneDef)) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨809292479, 4601364480⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨511310311, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨951511241, 4601364480⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1093730003, 4601364480⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨362319227, 1150341120⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨653529073, 2300682240⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨247189753, 920272896⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1378167527, 4601364480⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨159149567, 460136448⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨362319227, 1150341120⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨159149567, 460136448⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneDef (.splitA0 ⟨1662605051, 4601364480⟩ .pruneDef .keep))))))), ⟨369091549, 2300682240⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨245810, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65915, 65536⟩, ⟨0, 65536⟩), (⟨65549, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111323, 100000⟩, (some ⟨(.splitA0 ⟨247189753, 920272896⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1974131863, 9202728960⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3450498059, 18405457920⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨4446029393, 18405457920⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨2969663197, 9202728960⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨5441560727, 18405457920⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .pruneDef .pruneDef)) (.splitA0 ⟨2969663197, 9202728960⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨6437092061, 18405457920⟩ .pruneDef .keep))))), ⟨369091549, 2300682240⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨240553, 100000⟩⟩), (some ⟨(.splitA0 ⟨247189753, 920272896⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1974131863, 9202728960⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3450498059, 18405457920⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨6403230451, 36810915840⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨1479752357, 7362183168⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨4446029393, 18405457920⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨8394293119, 36810915840⟩ .keep .keep) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨9389824453, 36810915840⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨2969663197, 9202728960⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨5441560727, 18405457920⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨10385355787, 36810915840⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨369091549, 2300682240⟩, ⟨247189753, 920272896⟩, ⟨0, 1⟩, ⟨475129, 5991360⟩, ⟨246197, 100000⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65791, 65536⟩, ⟨0, 65536⟩) ⟨116144, 100000⟩ 405714269785456804835569795397911310669574383554599599333255237608870073982881370078309195510582428643668141205369329340315469579922929771120513031178066522055761401194088117225716692869685793548438718930821946298177430704167940473047593087060669238189997412445071751129739230113476911652854020058078302896224724541324895726521439509963119085907453966833327847532170238466462736343698057801118007612746451102724427234782786963964527405058239038648962697569498333264909804401937192075896999759468871408030389865572898009781506692072935910768661376967312619064994873170113103099014598642212750216225627964217542069847838395249912651645166029710358613059632385373732981354388944)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65906, 65536⟩, ⟨0, 1⟩), (⟨65546, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109933, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨200795, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 19172352⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 19172352⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨6624977, 19172352⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨8717075, 28758528⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .keep))))), ⟨1743415, 19172352⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65906, 65536⟩, ⟨0, 65536⟩), (⟨65546, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109933, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨38006447, 230068224⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨58927427, 460136448⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨31032787, 153378816⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨8019709, 25563136⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨127269295, 460136448⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨161440229, 460136448⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨8019709, 25563136⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨161440229, 460136448⟩ .pruneDef .keep))))), ⟨1743415, 19172352⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨199933, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1456128⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨38006447, 230068224⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨58927427, 460136448⟩ (.splitA1 ⟨5600879, 71896320⟩ .pruneRho (.splitA0 ⟨100769387, 920272896⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨14993369, 102252544⟩ .keep .keep) (.splitA0 ⟨14993369, 102252544⟩ .keep .pruneDef))) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨31032787, 153378816⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨169111255, 920272896⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨203282189, 920272896⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨8019709, 25563136⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨127269295, 460136448⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨79151041, 306757632⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨271624057, 920272896⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨161440229, 460136448⟩ (.splitA1 ⟨5600879, 71896320⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA0 ⟨8019709, 25563136⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨161440229, 460136448⟩ .pruneDef (.splitA1 ⟨39206153, 71896320⟩ .pruneDef (.splitA0 ⟨113321975, 306757632⟩ .pruneDef .keep))))))), ⟨100769387, 920272896⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨227484, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65906, 65536⟩, ⟨0, 65536⟩), (⟨65546, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109933, 100000⟩, (some ⟨(.splitA0 ⟨457820779, 1840545792⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨659359553, 3681091584⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1062437101, 7362183168⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1575001111, 7362183168⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨1171923563, 3681091584⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2087565121, 7362183168⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2600129131, 7362183168⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨1171923563, 3681091584⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨2600129131, 7362183168⟩ .pruneDef .keep))))), ⟨100769387, 920272896⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨210921, 100000⟩⟩), (some ⟨(.splitA0 ⟨457820779, 1840545792⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨659359553, 3681091584⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1062437101, 7362183168⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨1868592197, 14724366336⟩ .pruneRho .keep) (.splitA0 ⟨1868592197, 14724366336⟩ .keep .keep)) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨2381156207, 14724366336⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1575001111, 7362183168⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨2893720217, 14724366336⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨3406284227, 14724366336⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨1171923563, 3681091584⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2087565121, 7362183168⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨3918848237, 14724366336⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ .pruneDef .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨100769387, 920272896⟩, ⟨3918848237, 14724366336⟩, ⟨0, 1⟩, ⟨5600879, 35948160⟩, ⟨227136, 100000⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65849, 65536⟩, ⟨0, 65536⟩) ⟨114397, 100000⟩ 81494711902125788516500209009033018461468629658011738092788637871791213087282715110486842853660096727379123074238942071816678240059576606283299431287236528981353013221056615070232796010350447054948552585015518227304298305206702078046810107182748558986604425453310812396019671221449208369123297653028674651882369100945447039114302245095629268495465249080526063815244739958032913809845301994195593168934208885482190004838869110086618058891070870835086797511354449115790780617095831863286796212488166267273139592200987935301746877392241242543848094582087179699695069976909022904346652774356735342510240730040460964022322592659075049199448492613366714143102547524517910732560039020927600878663256269027769459390459924484999091118631910512)

theorem n6Chunk01488_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01488Box n6Chunk01488Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01489Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk01489Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66280, 65536⟩, ⟨0, 1⟩), (⟨65708, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110255, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨243884, 100000⟩⟩), (some ⟨(.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨2440781, 14379264⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨8019709, 28758528⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨2440781, 14379264⟩, ⟨1743415, 7189632⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨10809173, 57517056⟩ .pruneRho (.splitA1 ⟨475129, 11982720⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨12901271, 57517056⟩ (.splitA1 ⟨475129, 11982720⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)))

theorem n6Chunk01489_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01489Box n6Chunk01489Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01490Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩

def n6Chunk01490Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66259, 65536⟩, ⟨0, 1⟩), (⟨65867, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110406, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 2396544⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨260419, 100000⟩⟩), none⟩] ((.splitA0 ⟨3835513, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨4532879, 19172352⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1046049, 3195392⟩ .pruneDef .pruneDef) .pruneDef)))

theorem n6Chunk01490_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01490Box n6Chunk01490Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01491Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk01491Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩
    (.split 0 ⟨3386161, 8987040⟩
      (.split 2 ⟨13, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65958, 65536⟩, ⟨0, 1⟩), (⟨65477, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111982, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep))) (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .keep .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨257390, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨57564737, 287585280⟩ .pruneRho .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨57564737, 287585280⟩, ⟨77881703, 287585280⟩, ⟨0, 1⟩, ⟨475129, 2995680⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 5991360⟩ .pruneRho .pruneDef) (.splitA1 ⟨475129, 5991360⟩ (.splitA0 ⟨145604923, 575170560⟩ .pruneRho .pruneDef) .pruneDef))))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66009, 65536⟩, ⟨0, 1⟩), (⟨65407, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨112710, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep) (.splitA0 ⟨3386161, 23965440⟩ .keep .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 35948160⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨288398, 100000⟩⟩), none⟩] ((.splitA0 ⟨3386161, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨23703127, 143792640⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨44020093, 143792640⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨77881703, 287585280⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) .pruneDef)))))
      (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66007, 65536⟩, ⟨0, 1⟩), (⟨65395, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110679, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep))) (.splitA0 ⟨348683, 3594816⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .keep .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨232485, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1597696⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨3835513, 28758528⟩ (.splitA1 ⟨5600879, 35948160⟩ .pruneRho (.splitA0 ⟨1743415, 19172352⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨8717075, 28758528⟩ (.splitA1 ⟨5600879, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨6624977, 19172352⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨8717075, 28758528⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨6624977, 19172352⟩ .pruneDef .keep))))), ⟨3835513, 28758528⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66007, 65536⟩, ⟨0, 65536⟩), (⟨65395, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110679, 100000⟩, (some ⟨(.splitA0 ⟨14993369, 57517056⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨22664395, 115034112⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨38006447, 230068224⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨52651133, 230068224⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨37309081, 115034112⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨67295819, 230068224⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .pruneDef .pruneDef)) (.splitA0 ⟨37309081, 115034112⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨81940505, 230068224⟩ .pruneDef .keep))))), ⟨38006447, 230068224⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨245114, 100000⟩⟩), (some ⟨(.splitA0 ⟨127269295, 460136448⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨203282189, 920272896⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨355307977, 1840545792⟩ (.splitA1 ⟨5600879, 71896320⟩ .pruneRho .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨761872355, 3681091584⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨457820779, 1840545792⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨864385157, 3681091584⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨966897959, 3681091584⟩ .keep .pruneDef) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨305794991, 920272896⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨560333581, 1840545792⟩ (.splitA1 ⟨5600879, 71896320⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ .pruneDef .pruneDef)) (.splitA0 ⟨305794991, 920272896⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨662846383, 1840545792⟩ .pruneDef (.splitA1 ⟨39206153, 71896320⟩ .pruneDef (.splitA0 ⟨1376949167, 3681091584⟩ .pruneDef .keep))))))), ⟨355307977, 1840545792⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨265292, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66007, 65536⟩, ⟨0, 65536⟩), (⟨65395, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110679, 100000⟩, (some ⟨(.splitA0 ⟨1069410761, 3681091584⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨1780026715, 7362183168⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨3201258623, 14724366336⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨3918848237, 14724366336⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2497616329, 7362183168⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨4636437851, 14724366336⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) (.splitA0 ⟨2497616329, 7362183168⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨5354027465, 14724366336⟩ .pruneDef .keep))))), ⟨355307977, 1840545792⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨258904, 100000⟩⟩), (some ⟨(.splitA0 ⟨1069410761, 3681091584⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨1780026715, 7362183168⟩ (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨3201258623, 14724366336⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨6043722439, 29448732672⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨6761312053, 29448732672⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨3918848237, 14724366336⟩ (.splitA1 ⟨5600879, 71896320⟩ (.splitA0 ⟨7478901667, 29448732672⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2497616329, 7362183168⟩ (.splitA1 ⟨5600879, 35948160⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨6043722439, 29448732672⟩, ⟨7478901667, 29448732672⟩, ⟨0, 1⟩, ⟨5600879, 71896320⟩, ⟨270607, 100000⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65679, 65536⟩, ⟨0, 65536⟩) ⟨117393, 100000⟩ 493118378773666931213108193131556775876660730876817793234745681752948952024058461038749282702374935409982641392625336345405570122645770125203481567536970118063762285306233724014186891187587706787475289987921671062103726650572451026474888452609110360345558049878235262151196719274732724685667048066403748549322316315241264217098034186220484291520841163014167467229526281048400770471919844785915890800838624893461952677519001119909319015221989232400970864320824914465852477059388636819284715490920409429733453667123282328432565685644148988756958121919548099392182149487323516093263565039563824337106828577625464272))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66416, 65536⟩, ⟨0, 1⟩), (⟨65468, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110796, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 2396544⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨265373, 100000⟩⟩), (some ⟨(.splitA0 ⟨3835513, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨5927611, 28758528⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho .pruneDef) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨4532879, 19172352⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1046049, 3195392⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneDef .pruneDef) .pruneDef) (.splitA0 ⟨1046049, 3195392⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨20572297, 57517056⟩ .pruneDef .keep))))), ⟨5927611, 28758528⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66416, 65536⟩, ⟨0, 65536⟩), (⟨65468, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110796, 100000⟩, (some ⟨(.splitA0 ⟨17085467, 57517056⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨28940689, 115034112⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨52651133, 230068224⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .pruneDef .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨39401179, 115034112⟩ .pruneDef .pruneDef) (.splitA0 ⟨39401179, 115034112⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨84032603, 230068224⟩ .pruneDef .keep))))), ⟨5927611, 28758528⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨275218, 100000⟩⟩), none⟩] ((.splitA0 ⟨17085467, 57517056⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨28940689, 115034112⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨52651133, 230068224⟩ (.splitA1 ⟨475129, 5991360⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨475129, 2995680⟩ .pruneDef .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨39401179, 115034112⟩ .pruneDef .pruneDef) .pruneDef))))

theorem n6Chunk01491_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01491Box n6Chunk01491Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01492Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk01492Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66331, 65536⟩, ⟨0, 1⟩), (⟨65707, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111562, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1797408⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨273761, 100000⟩⟩), none⟩] ((.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .pruneDef) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ .pruneDef .pruneDef)))

theorem n6Chunk01492_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01492Box n6Chunk01492Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01493Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩

def n6Chunk01493Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66325, 65536⟩, ⟨0, 1⟩), (⟨65944, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨112429, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨264172, 100000⟩⟩), none⟩] ((.splitA0 ⟨4532879, 14379264⟩ .pruneDef .pruneDef))

theorem n6Chunk01493_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01493Box n6Chunk01493Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01494Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩

def n6Chunk01494Tree : CellTree5To9 :=
  .split 2 ⟨11, 256⟩
    (.split 0 ⟨3386161, 8987040⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65262, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨113470, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 35948160⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨3386161, 23965440⟩ .pruneRho .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))) (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨3386161, 14379264⟩ .keep .keep) (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 23965440⟩, ⟨3386161, 8987040⟩, ⟨475129, 2995680⟩, ⟨475129, 748920⟩, ⟨285687, 100000⟩⟩), (some ⟨(.splitA0 ⟨37247771, 143792640⟩ .pruneDef (.splitA1 ⟨475129, 1198272⟩ .pruneDef (.splitA0 ⟨10158483, 31953920⟩ .pruneDef (.splitA1 ⟨6176677, 11982720⟩ .pruneDef (.splitA0 ⟨199783499, 575170560⟩ .pruneDef .keep))))), ⟨199783499, 575170560⟩, ⟨3386161, 8987040⟩, ⟨6176677, 11982720⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15665, 65536⟩), (⟨0, 65536⟩, ⟨15679, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113470, 100000⟩, (some ⟨(.splitA0 ⟨138832601, 383447040⟩ .pruneDef (.splitA1 ⟨13778741, 23965440⟩ .pruneDef (.splitA0 ⟨849926411, 2300682240⟩ (.splitA1 ⟨28982869, 47930880⟩ .pruneDef (.splitA0 ⟨1682922017, 4601364480⟩ .pruneDef .keep)) (.splitA1 ⟨28982869, 47930880⟩ .pruneDef (.splitA0 ⟨572261209, 1533788160⟩ .keep .keep))))), ⟨1682922017, 4601364480⟩, ⟨3386161, 8987040⟩, ⟨28982869, 47930880⟩, ⟨475129, 748920⟩, ⟨285687, 100000⟩⟩), (some ⟨(.splitA0 ⟨3416636449, 9202728960⟩ .pruneDef (.splitA1 ⟨11878225, 19172352⟩ .pruneDef (.splitA0 ⟨6884065313, 18405457920⟩ .pruneDef (.splitA1 ⟨120207637, 191723520⟩ .pruneDef (.splitA0 ⟨13818923041, 36810915840⟩ .pruneDef (.splitA1 ⟨241840661, 383447040⟩ .pruneDef (.splitA0 ⟨27688638497, 73621831680⟩ .pruneDef .keep))))))), ⟨27688638497, 73621831680⟩, ⟨3386161, 8987040⟩, ⟨241840661, 383447040⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15665, 65536⟩), (⟨0, 65536⟩, ⟨15679, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113470, 100000⟩, (some ⟨(.splitA0 ⟨55428069409, 147243663360⟩ (.splitA1 ⟨485106709, 766894080⟩ .pruneDef (.splitA0 ⟨110805346403, 294487326720⟩ (.splitA1 ⟨194327761, 306757632⟩ .pruneDef (.splitA0 ⟨221559900391, 588974653440⟩ .keep .keep)) (.splitA1 ⟨194327761, 306757632⟩ .pruneDef (.splitA0 ⟨221661485221, 588974653440⟩ .keep .keep)))) (.splitA1 ⟨485106709, 766894080⟩ .pruneDef (.splitA0 ⟨110906931233, 294487326720⟩ (.splitA1 ⟨194327761, 306757632⟩ .pruneDef (.splitA0 ⟨2807127469, 7455375360⟩ .keep .keep)) (.splitA1 ⟨194327761, 306757632⟩ .pruneDef (.splitA0 ⟨221864654881, 588974653440⟩ .keep .keep))))), ⟨27688638497, 73621831680⟩, ⟨3386161, 8987040⟩, ⟨194327761, 306757632⟩, ⟨475129, 748920⟩, ⟨285687, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65262, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨112025, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨348683, 2396544⟩ .keep .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 35948160⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 35948160⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 3594816⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨5600879, 8987040⟩, ⟨285965, 100000⟩⟩), none⟩] ((.splitA0 ⟨1743415, 7189632⟩ (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨2440781, 14379264⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨4532879, 14379264⟩ (.splitA1 ⟨5600879, 35948160⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)))))
    (.split 0 ⟨3386161, 8987040⟩
      (.split 1 ⟨19, 512⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65019, 65536⟩, ⟨0, 1⟩), (⟨65255, 65536⟩, ⟨0, 1⟩), ⟨114899, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 17974080⟩, ⟨3386161, 8987040⟩, ⟨475129, 1497840⟩, ⟨475129, 748920⟩, ⟨292928, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 11982720⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨23703127, 71896320⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneDef (.splitA0 ⟨3386161, 9586176⟩ .pruneDef (.splitA1 ⟨475129, 798848⟩ .pruneDef (.splitA0 ⟨104970991, 287585280⟩ .pruneDef .keep))))))), ⟨104970991, 287585280⟩, ⟨3386161, 8987040⟩, ⟨475129, 798848⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30489, 65536⟩), (⟨0, 65536⟩, ⟨15621, 65536⟩), (⟨0, 65536⟩, ⟨30179, 65536⟩), ⟨114899, 100000⟩, (some ⟨(.splitA0 ⟨23703127, 63907840⟩ .pruneDef (.splitA1 ⟨14728999, 23965440⟩ .pruneDef (.splitA0 ⟨430042447, 1150341120⟩ .pruneDef (.splitA1 ⟨9977709, 15976960⟩ .pruneDef (.splitA0 ⟨57564737, 153378816⟩ .pruneDef .keep))))), ⟨57564737, 153378816⟩, ⟨3386161, 8987040⟩, ⟨9977709, 15976960⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65134, 65536⟩, ⟨0, 1⟩), (⟨65232, 65536⟩, ⟨0, 1⟩), ⟨114992, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 17974080⟩, ⟨3386161, 8987040⟩, ⟨475129, 1497840⟩, ⟨475129, 748920⟩, ⟨296158, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65140, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), ⟨113455, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep)))) (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 2396544⟩, ⟨348683, 898704⟩, ⟨5600879, 35948160⟩, ⟨5600879, 8987040⟩, ⟨287348, 100000⟩⟩), (some ⟨(.splitA0 ⟨3835513, 14379264⟩ .pruneDef (.splitA1 ⟨5600879, 14379264⟩ .pruneDef (.splitA0 ⟨1046049, 3195392⟩ .pruneDef (.splitA1 ⟨72811427, 143792640⟩ .pruneDef (.splitA0 ⟨20572297, 57517056⟩ .pruneDef (.splitA1 ⟨162425491, 287585280⟩ .pruneDef (.splitA0 ⟨14296003, 38344704⟩ .pruneDef .keep))))))), ⟨14296003, 38344704⟩, ⟨348683, 898704⟩, ⟨162425491, 287585280⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30532, 65536⟩), (⟨0, 65536⟩, ⟨15650, 65536⟩), (⟨0, 65536⟩, ⟨30163, 65536⟩), ⟨113455, 100000⟩, (some ⟨(.splitA0 ⟨87519433, 230068224⟩ .pruneDef (.splitA1 ⟨341653619, 575170560⟩ .pruneDef (.splitA0 ⟨58927427, 153378816⟩ (.splitA1 ⟨140021975, 230068224⟩ .pruneDef (.splitA0 ⟨351821147, 920272896⟩ .pruneDef .keep)) (.splitA1 ⟨140021975, 230068224⟩ .pruneDef .keep)))), ⟨351821147, 920272896⟩, ⟨348683, 898704⟩, ⟨140021975, 230068224⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01494_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01494Box n6Chunk01494Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01495Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩

def n6Chunk01495Tree : CellTree5To9 :=
  .split 2 ⟨11, 256⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66592, 65536⟩, ⟨0, 1⟩), (⟨65254, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨112046, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨348683, 3594816⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨348683, 2396544⟩ .pruneRho .keep)))) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .keep .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 2396544⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨277894, 100000⟩⟩), (some ⟨(.splitA0 ⟨3835513, 14379264⟩ (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨5927611, 28758528⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨1046049, 3195392⟩ .pruneDef .pruneDef) (.splitA0 ⟨1046049, 3195392⟩ .pruneDef (.splitA1 ⟨475129, 998560⟩ .pruneDef (.splitA0 ⟨20572297, 57517056⟩ .pruneDef .keep))))), ⟨20572297, 57517056⟩, ⟨348683, 898704⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15641, 65536⟩), (⟨0, 65536⟩, ⟨15677, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112046, 100000⟩, (some ⟨(.splitA0 ⟨14296003, 38344704⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneDef (.splitA0 ⟨87519433, 230068224⟩ (.splitA1 ⟨475129, 798848⟩ .pruneDef (.splitA0 ⟨173295451, 460136448⟩ .pruneDef .keep)) (.splitA1 ⟨475129, 798848⟩ .pruneDef .keep)))), ⟨173295451, 460136448⟩, ⟨348683, 898704⟩, ⟨475129, 798848⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.split 0 ⟨3386161, 8987040⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65298, 65536⟩, ⟨0, 1⟩), (⟨65160, 65536⟩, ⟨0, 1⟩), ⟨115165, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨23703127, 71896320⟩ .keep .keep) (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 14379264⟩, ⟨3386161, 8987040⟩, ⟨475129, 1497840⟩, ⟨475129, 748920⟩, ⟨293832, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65298, 65536⟩, ⟨0, 1⟩), (⟨65175, 65536⟩, ⟨0, 1⟩), ⟨113869, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 35948160⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1797408⟩, ⟨348683, 898704⟩, ⟨5600879, 35948160⟩, ⟨5600879, 8987040⟩, ⟨294024, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01495_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01495Box n6Chunk01495Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01496Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩

def n6Chunk01496Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩
    (.split 1 ⟨19, 512⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨64952, 65536⟩, ⟨0, 1⟩), (⟨65321, 65536⟩, ⟨0, 1⟩), ⟨116387, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 14379264⟩, ⟨3386161, 8987040⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨294492, 100000⟩⟩), (some ⟨(.splitA0 ⟨44020093, 143792640⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneDef (.splitA0 ⟨98198669, 287585280⟩ .pruneDef (.splitA1 ⟨475129, 798848⟩ .pruneDef (.splitA0 ⟨206555821, 575170560⟩ .pruneDef (.splitA1 ⟨14728999, 23965440⟩ .pruneDef (.splitA0 ⟨84654025, 230068224⟩ .pruneDef .keep))))))), ⟨84654025, 230068224⟩, ⟨3386161, 8987040⟩, ⟨14728999, 23965440⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30469, 65536⟩), (⟨0, 65536⟩, ⟨15605, 65536⟩), (⟨0, 65536⟩, ⟨30209, 65536⟩), ⟨116387, 100000⟩, (some ⟨(.splitA0 ⟨856698733, 2300682240⟩ .pruneDef (.splitA1 ⟨9977709, 15976960⟩ .pruneDef (.splitA0 ⟨1723555949, 4601364480⟩ .pruneDef (.splitA1 ⟨60341383, 95861760⟩ .pruneDef .keep)))), ⟨1723555949, 4601364480⟩, ⟨3386161, 8987040⟩, ⟨60341383, 95861760⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65019, 65536⟩, ⟨0, 1⟩), (⟨65302, 65536⟩, ⟨0, 1⟩), ⟨116452, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨3386161, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 14379264⟩, ⟨3386161, 8987040⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨297574, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨19, 512⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨64952, 65536⟩, ⟨0, 1⟩), (⟨65371, 65536⟩, ⟨0, 1⟩), ⟨117865, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .pruneRho .keep))))), ⟨23703127, 71896320⟩, ⟨3386161, 8987040⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨296154, 100000⟩⟩), (some ⟨(.splitA0 ⟨3386161, 9586176⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneRho (.splitA0 ⟨104970991, 287585280⟩ .pruneDef (.splitA1 ⟨475129, 798848⟩ .pruneRho (.splitA0 ⟨23703127, 63907840⟩ .pruneDef (.splitA1 ⟨14728999, 23965440⟩ .pruneDef (.splitA0 ⟨430042447, 1150341120⟩ .pruneDef .keep))))))), ⟨430042447, 1150341120⟩, ⟨3386161, 8987040⟩, ⟨14728999, 23965440⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65574, 65536⟩, ⟨131, 65536⟩), (⟨0, 65536⟩, ⟨15605, 65536⟩), (⟨65371, 65536⟩, ⟨0, 65536⟩), ⟨117865, 100000⟩, (some ⟨(.splitA0 ⟨57564737, 153378816⟩ (.splitA1 ⟨9977709, 15976960⟩ .pruneDef (.splitA0 ⟨1723555949, 4601364480⟩ .pruneDef (.splitA1 ⟨60341383, 95861760⟩ .pruneDef .keep))) (.splitA1 ⟨9977709, 15976960⟩ .pruneDef (.splitA0 ⟨1730328271, 4601364480⟩ (.splitA1 ⟨60341383, 95861760⟩ .pruneDef .keep) (.splitA1 ⟨60341383, 95861760⟩ .pruneDef .keep)))), ⟨1723555949, 4601364480⟩, ⟨3386161, 8987040⟩, ⟨60341383, 95861760⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨64952, 65536⟩, ⟨0, 1⟩), (⟨65356, 65536⟩, ⟨0, 1⟩), ⟨117862, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .pruneRho .keep))))), ⟨23703127, 71896320⟩, ⟨3386161, 8987040⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨299091, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01496_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01496Box n6Chunk01496Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01497Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩

def n6Chunk01497Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65030, 65536⟩, ⟨0, 1⟩), (⟨65297, 65536⟩, ⟨0, 1⟩), ⟨114991, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1797408⟩, ⟨348683, 898704⟩, ⟨5600879, 17974080⟩, ⟨5600879, 8987040⟩, ⟨288843, 100000⟩⟩), (some ⟨(.splitA0 ⟨348683, 1198272⟩ .pruneDef (.splitA1 ⟨5600879, 11982720⟩ .pruneDef (.splitA0 ⟨2440781, 7189632⟩ .pruneDef (.splitA1 ⟨39206153, 71896320⟩ .pruneDef (.splitA0 ⟨1743415, 4793088⟩ .pruneDef (.splitA1 ⟨5600879, 9586176⟩ .pruneDef (.splitA0 ⟨10809173, 28758528⟩ .pruneDef .keep))))))), ⟨10809173, 28758528⟩, ⟨348683, 898704⟩, ⟨5600879, 9586176⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65788, 65536⟩, ⟨82, 65536⟩), (⟨0, 65536⟩, ⟨15624, 65536⟩), (⟨65297, 65536⟩, ⟨0, 65536⟩), ⟨114991, 100000⟩, (some ⟨(.splitA0 ⟨2440781, 6390784⟩ (.splitA1 ⟨173627249, 287585280⟩ .pruneDef (.splitA0 ⟨43585375, 115034112⟩ .pruneDef (.splitA1 ⟨39206153, 63907840⟩ .pruneDef (.splitA0 ⟨87519433, 230068224⟩ .pruneDef .keep)))) (.splitA1 ⟨173627249, 287585280⟩ .pruneDef (.splitA0 ⟨44282741, 115034112⟩ (.splitA1 ⟨39206153, 63907840⟩ .pruneDef .keep) (.splitA1 ⟨39206153, 63907840⟩ .pruneDef .keep)))), ⟨87519433, 230068224⟩, ⟨348683, 898704⟩, ⟨39206153, 63907840⟩, ⟨5600879, 8987040⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.split 1 ⟨19, 512⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨64942, 65536⟩, ⟨0, 1⟩), (⟨65393, 65536⟩, ⟨0, 1⟩), ⟨116488, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨295894, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨64942, 65536⟩, ⟨0, 1⟩), (⟨65377, 65536⟩, ⟨0, 1⟩), ⟨116491, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨298869, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01497_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01497Box n6Chunk01497Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01498Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩

def n6Chunk01498Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65090, 65536⟩, ⟨0, 1⟩), (⟨65314, 65536⟩, ⟨0, 1⟩), ⟨116433, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 11982720⟩, ⟨3386161, 8987040⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨288688, 100000⟩⟩), (some ⟨(.splitA0 ⟨23703127, 71896320⟩ .pruneDef (.splitA1 ⟨3325903, 5991360⟩ .pruneDef (.splitA0 ⟨3386161, 9586176⟩ .pruneDef (.splitA1 ⟨475129, 798848⟩ .pruneDef (.splitA0 ⟨104970991, 287585280⟩ .pruneDef (.splitA1 ⟨14728999, 23965440⟩ .pruneDef (.splitA0 ⟨23703127, 63907840⟩ .pruneDef .keep))))))), ⟨23703127, 63907840⟩, ⟨3386161, 8987040⟩, ⟨14728999, 23965440⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65750, 65536⟩, ⟨89, 65536⟩), (⟨0, 65536⟩, ⟨15638, 65536⟩), (⟨65314, 65536⟩, ⟨0, 65536⟩), ⟨116433, 100000⟩, (some ⟨(.splitA0 ⟨430042447, 1150341120⟩ .pruneDef (.splitA1 ⟨9977709, 15976960⟩ .pruneDef (.splitA0 ⟨57564737, 153378816⟩ .pruneDef (.splitA1 ⟨60341383, 95861760⟩ .pruneDef (.splitA0 ⟨1730328271, 4601364480⟩ .pruneDef .keep))))), ⟨1730328271, 4601364480⟩, ⟨3386161, 8987040⟩, ⟨60341383, 95861760⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65092, 65536⟩, ⟨0, 1⟩), (⟨65331, 65536⟩, ⟨0, 1⟩), ⟨115178, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 17974080⟩, ⟨5600879, 8987040⟩, ⟨288627, 100000⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk01498_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01498Box n6Chunk01498Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01499Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩

def n6Chunk01499Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩
    (.split 2 ⟨11, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66412, 65536⟩, ⟨0, 1⟩), (⟨65561, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨112718, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨1743415, 7189632⟩ .keep .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1797408⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨274428, 100000⟩⟩), none⟩] ((.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 1497840⟩ .pruneRho .pruneDef) (.splitA1 ⟨475129, 1497840⟩ .pruneDef .pruneDef))))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66503, 65536⟩, ⟨0, 1⟩), (⟨65427, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨113834, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨1743415, 7189632⟩ .pruneRho .keep)) (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨1743415, 7189632⟩, ⟨348683, 898704⟩, ⟨475129, 2995680⟩, ⟨475129, 748920⟩, ⟨275222, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨3386161, 8987040⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66120, 65536⟩, ⟨0, 1⟩), (⟨65341, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨116753, 100000⟩, (some ⟨(.splitA0 ⟨3386161, 17974080⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨3386161, 11982720⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨23703127, 71896320⟩ .keep .keep))))), ⟨3386161, 11982720⟩, ⟨3386161, 8987040⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨285199, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65341, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨115598, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1198272⟩, ⟨348683, 898704⟩, ⟨5600879, 17974080⟩, ⟨5600879, 8987040⟩, ⟨285403, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk01499_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01499Box n6Chunk01499Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01500Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk01500Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.split 0 ⟨3386161, 8987040⟩
      (.pruneTangent [])
      (.split 1 ⟨19, 512⟩
        (.split 2 ⟨23, 256⟩
          (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨64942, 65536⟩, ⟨0, 1⟩), (⟨65435, 65536⟩, ⟨0, 1⟩), ⟨117931, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨297537, 100000⟩⟩), none⟩] (.pruneDef))
          (.pruneTangent []))
        (.split 2 ⟨23, 256⟩
          (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨64942, 65536⟩, ⟨0, 1⟩), (⟨65421, 65536⟩, ⟨0, 1⟩), ⟨117980, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨300374, 100000⟩⟩), none⟩] (.pruneDef))
          (.pruneTangent []))))
    (.pruneTangent [])

theorem n6Chunk01500_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01500Box n6Chunk01500Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01501Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk01501Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.split 0 ⟨3386161, 8987040⟩
      (.pruneTangent [])
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨64947, 65536⟩, ⟨0, 1⟩), (⟨65422, 65536⟩, ⟨0, 1⟩), ⟨117983, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨291502, 100000⟩⟩), none⟩] (.pruneDef)))
    (.pruneTangent [])

theorem n6Chunk01501_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01501Box n6Chunk01501Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01502Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk01502Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.split 0 ⟨3386161, 8987040⟩
      (.pruneTangent [])
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66130, 65536⟩, ⟨0, 1⟩), (⟨65241, 65536⟩, ⟨0, 1⟩), (⟨65361, 65536⟩, ⟨0, 1⟩), ⟨118164, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨5600879, 17974080⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨5600879, 11982720⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨5600879, 11982720⟩, ⟨5600879, 8987040⟩, ⟨287946, 100000⟩⟩), none⟩] (.pruneDef)))
    (.pruneTangent [])

theorem n6Chunk01502_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01502Box n6Chunk01502Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01503Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk01503Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩
    (.split 2 ⟨7, 128⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66409, 65536⟩, ⟨0, 1⟩), (⟨65762, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨114308, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .keep .keep) (.splitA0 ⟨2440781, 7189632⟩ .keep .keep))))), ⟨348683, 1198272⟩, ⟨348683, 898704⟩, ⟨475129, 2995680⟩, ⟨475129, 748920⟩, ⟨264983, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66493, 65536⟩, ⟨0, 1⟩), (⟨65610, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨116476, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨266263, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨13, 128⟩
      (.pruneTangent [])
      (.pruneTangent []))

theorem n6Chunk01503_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01503Box n6Chunk01503Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01504Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n6Chunk01504Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩
    (.split 2 ⟨5, 16⟩
      (.pruneTangent [])
      (.pruneTangent []))
    (.split 2 ⟨5, 16⟩
      (.pruneTangent [])
      (.pruneTangent []))

theorem n6Chunk01504_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01504Box n6Chunk01504Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01505Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk01505Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 1 ⟨11, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66429, 65536⟩, ⟨0, 1⟩), (⟨66351, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨117054, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk01505_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01505Box n6Chunk01505Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01506Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩

def n6Chunk01506Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 2 ⟨7, 512⟩
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66446, 65536⟩, ⟨0, 1⟩), (⟨66311, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨117632, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 2995680⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))) (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep) (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨475129, 2995680⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66462, 65536⟩, ⟨0, 1⟩), (⟨66272, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨117921, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk01506_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01506Box n6Chunk01506Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01507Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk01507Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 1 ⟨11, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66498, 65536⟩, ⟨0, 1⟩), (⟨66195, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨118355, 100000⟩, (some ⟨(.splitA0 ⟨348683, 1797408⟩ .pruneRho (.splitA1 ⟨475129, 1497840⟩ .pruneRho (.splitA0 ⟨348683, 1198272⟩ .pruneRho (.splitA1 ⟨475129, 998560⟩ .pruneRho (.splitA0 ⟨2440781, 7189632⟩ .pruneRho .keep))))), ⟨2440781, 7189632⟩, ⟨348683, 898704⟩, ⟨475129, 998560⟩, ⟨475129, 748920⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk01507_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01507Box n6Chunk01507Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01508Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 16⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩

def n6Chunk01508Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01508_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01508Box n6Chunk01508Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01509Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk01509Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩
    (.split 2 ⟨5, 64⟩
      (.split 1 ⟨7, 32⟩
        (.split 2 ⟨7, 128⟩
          (.split 1 ⟨11, 64⟩
            (.pruneTangent [])
            (.pruneTangent []))
          (.pruneTangent []))
        (.pruneTangent []))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk01509_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01509Box n6Chunk01509Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01510Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n6Chunk01510Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk01510_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01510Box n6Chunk01510Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01511Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01511Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107325, 100000⟩ 41281354200282592295570789593959692029401112048351779684482422567667197872228360311975994862836028872458964890965549631164723175404207352503743703319513268429142289300370217154710679628328842147582776545097156070917947591808200813765707589516246460420545973326092161750898421467896973447494023448617141509799432591535440373354651576126665305156154178436850524642709630153891539835606957958525377128272776299440293671275810692882284380178343351150090272876771200406017033672417810988214663418924577716214134392)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106968, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437577622086940734895107228388124519665580120338625012603695036063090786924021985775601654230739553116967594881140207698068281069808370048218232365549167996716547260317425397851765691785926715400566265258376775723337462553038624852579755595478986920870024606582044725440123910486080932537379381140470683698172686716363830847365095581803052749349036113354977590317271616495855756630239888732026488)

theorem n6Chunk01511_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01511Box n6Chunk01511Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01512Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01512Tree : CellTree5To9 :=
  .split 1 ⟨1, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107466, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107466, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437578304181185044421165461440674613798289979028451649474461157456437782974879784528942144760863606486565372714083099805828475307621753063488855055875773393004901377461839366537647772245560643419368276254236512410124048314869167392501872002910913492416121154731297942838114268999844192940919367433171172424251703352347647715595068083230144897585959049131292372445891030626468018922373147956573816)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107462, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107462, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486744477519263114187663802216738214355781492478748594593855549773315949924084120510004877052706872536373164753189093322552394787954789121606493996859326860906501223219395997081495039631840145587871548188623651655062629593886496576743994141266052582071864618284255647697606727136376402266313949733779458533505944221304)

theorem n6Chunk01512_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01512Box n6Chunk01512Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01513Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01513Tree : CellTree5To9 :=
  .split 1 ⟨1, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107101, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7074329, 35948160⟩ (.splitA1 ⟨7300057, 23965440⟩ .keep (.splitA0 ⟨7074329, 71896320⟩ (.splitA1 ⟨7300057, 15976960⟩ (.splitA0 ⟨7074329, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 23965440⟩ (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107148, 100000⟩ 279733336919312438041985627390851194464402470248705659483754596086741796176733879665365625226916195631183215319096518527726947651312495615710377863689493853055801993969935899900781609856123585963604307342032998418762227538163894610356771641813375721503921311093232928957886420389650196547993377531235270200237147089991301793663545839316705076824978135889551289403864160381844800339851969251535108757818317948600861714663956540930263855502751777424312352193156201162581042215406393993164408)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107099, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7074329, 35948160⟩ (.splitA1 ⟨7300057, 23965440⟩ .keep (.splitA0 ⟨7074329, 71896320⟩ (.splitA1 ⟨7300057, 15976960⟩ (.splitA0 ⟨7074329, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 23965440⟩ (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107147, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775405148855121633441413836476830249242430379191704208232454046046690378062472753508489771196213742588193141509721913001236870909262529223721274385492326242503495014095156432548410056584305641072328074864362010531425167820551190201847637707456569506843069801277637315554683370803930875977233036920)

theorem n6Chunk01513_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01513Box n6Chunk01513Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01514Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨1, 1024⟩, ⟨3, 2048⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01514Tree : CellTree5To9 :=
  .split 2 ⟨1, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107270, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4682663, 23965440⟩ (.splitA1 ⟨550021, 1797408⟩ .keep (.splitA0 ⟨4682663, 47930880⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4682663, 15976960⟩ (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef) (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 1198272⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107270, 100000⟩ 279733336919312438041985627390851194464402470240539203328640245537883137775372944502677973488679523712546109307880041761647932185707249604640892220126528579240520375851586297387041030699655098297118396981502118883068705349225424557726505490899417071018265271919562405300564295459688894756550283189814082076251168566000129818724297376344667501353794705511826897003997488972221521836313860172017809397742705567516638908002779658620095508595696032261349001208084809694013204853362386869384824)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107337, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4682663, 23965440⟩ (.splitA1 ⟨550021, 1797408⟩ .keep (.splitA0 ⟨4682663, 47930880⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4682663, 15976960⟩ (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef) (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 1198272⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107362, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437578304181185044421165461440674613798289979028451649474461157456437782974879784528942144760863606486565937942295760995914424211652883068843981090945156381911781985952086136328205625506718534000924097101975728951467126325092745273445298300314175520237688844271259802638427279143308958920069387188672416113591957730084746083075747153280744250610624891552509127654468831349196117960644973850752632)

theorem n6Chunk01514_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01514Box n6Chunk01514Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01515Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨3, 2048⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01515Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107325, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4682663, 23965440⟩ (.splitA1 ⟨550021, 1797408⟩ .keep (.splitA0 ⟨4682663, 47930880⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef) (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4682663, 15976960⟩ (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef) (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef)) (.splitA0 ⟨4682663, 15976960⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨32778641, 95861760⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107325, 100000⟩, (some ⟨(.splitA0 ⟨4682663, 23965440⟩ (.splitA1 ⟨550021, 1797408⟩ .keep (.splitA0 ⟨4682663, 47930880⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef) (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4682663, 15976960⟩ (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef) (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef)) (.splitA0 ⟨4682663, 15976960⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨32778641, 95861760⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4682663, 23965440⟩ (.splitA1 ⟨550021, 1797408⟩ .keep (.splitA0 ⟨4682663, 47930880⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨4682663, 95861760⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4682663, 15976960⟩ (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef) (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef)) (.splitA0 ⟨4682663, 15976960⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨32778641, 95861760⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107325, 100000⟩ 132673157165929524819541034494115393499549770000209785431749421592429537534572053567062457520975907624338393749591358498429561120109455243531654197639399909689449928542430482243968571738178978326946711863536317990917804012524574691510541573791079820449591744464830215148762100917626168932692833529957782802452997031592351578699837144734140312934218230692367949938367855506164552461623369591135739029987159577559335028069983634854896049528679326231691101135031103705661442345164497706657718873279183493173607337508891698118810987244627441057873904715060932737541562922872

theorem n6Chunk01515_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01515Box n6Chunk01515Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01516Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨3, 2048⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01516Tree : CellTree5To9 :=
  .split 2 ⟨1, 2048⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106904, 100000⟩ 279733336919312438041985627390851194464402470240539203328640245537883137775372944502677973488679523712546109307880041761647932185707249604640892220126528579240520375851586297387041030699655098297118396981502118883068705349225424557726505476579965111780784669710170438463145050098819308671224018469089230920719165889548050146082164464030479786674040096011966859805567110435533171613800839389727999141305551577910587774602148919130707386075691916388725263242808006325221397173968833632237176)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106970, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106995, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775365232048930939045180709022569512471109030166495499081624758195534361469091178653572241126159849745794396648171028074022561611422673234851227942545656055561570545204376321532510468957982115309636574547045360880040311350253086849824499051310371070979085003329703855353278572940436254661178521208)

theorem n6Chunk01516_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01516Box n6Chunk01516Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01517Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨3, 2048⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01517Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106966, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7074329, 35948160⟩ (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 71896320⟩ .keep (.splitA1 ⟨7300057, 47930880⟩ .keep (.splitA0 ⟨7074329, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7074329, 71896320⟩ (.splitA1 ⟨7300057, 15976960⟩ (.splitA0 ⟨7074329, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 23965440⟩ (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106966, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303192480595362451564573414680135664510934101407323022985526378420761680941240213241383363822019030206597102459599815821575536836437464176570399120548281222586632304202333688584604039076133957666986480599460159327125685734539217696613508841586130000003934098742653886006099291144912709278597908265313343434445939220058670381028371588413304

theorem n6Chunk01517_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01517Box n6Chunk01517Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01518Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01518Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107459, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107459, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838761039975742085689664044278022030778066193529958821995872037870420499897319780945900439035974627521683428160303879818008258269100228439119347702103842123572689558883711395777990439117387679921550931270281019131021519459361648043656022718955057776662868351386289950231645409495638882904190997981277736279048045276618484813757823168462279795285901799574911965796484611525189836436965288876767890426061822174429078992168289318742497010560054403948802202891896)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107457, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107457, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303192480595362451564573414680135664510960261285428156465041720829185997391693372538544172090010930870198821073721600957875813832043666897948440185073038887473315823800107361020898044436228858387413370813405463659721397427347103390880791787930947243981877937508140854574425627020529098704075418055974232029335898148302115237700861813028472)

theorem n6Chunk01518_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01518Box n6Chunk01518Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01519Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01519Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107098, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7074329, 35948160⟩ (.splitA1 ⟨7300057, 23965440⟩ .keep (.splitA0 ⟨7074329, 71896320⟩ (.splitA1 ⟨7300057, 15976960⟩ (.splitA0 ⟨7074329, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 23965440⟩ (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107145, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486750368200127431024430249603987391832028611863600014619490424544804177437243944295212841705118777977341146716586400802798985161250255963285197433334864361906465214911305497181658637317009555123319866004835546103484889859809728475409506155852023658150250195778717713377440513167613356054294228723107998135960265521016)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107097, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107097, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303192480595362451564573414680135664510960261285428156465041720829185997391693372538544172090010930870198821073721600957875813832043666897948440185073038887473315823800107361020898044436228858387413370813405463659721397427347103390880791787930947243981877937508140854574641306593866303822432754176670389074724995303682439817549690695022200)

theorem n6Chunk01519_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01519Box n6Chunk01519Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01520Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01520Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106524, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437577622086940734895107228388124519665580120338625012603695036063090786924021985775601654230739553116967594881140207698068281069808370048218232365549167996716547260317425397851765691785926715400566265258376775723337462553038624852579755595478986920870024606582044725440123910486080932537379381140470683698172686716363830847365095581803052749349036113354977590317271616495855756630239888732026488)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106185, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437577622086940734895107228388124519665580120338625012603695036063090786924021985775601654230739553116967594881140207698068281069808370048218232365549167996716547260317425397851765691785926715400566265258376775723337462553038624852579755595478986920870024606582044725440123910486080932537379381140470683698172686716363830847365095581803052749349036113354977590317271616495855756630239888732026488)

theorem n6Chunk01520_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01520Box n6Chunk01520Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01521Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01521Tree : CellTree5To9 :=
  .split 1 ⟨1, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106650, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 143792640⟩ .keep (.splitA1 ⟨10899751, 71896320⟩ .keep (.splitA0 ⟨14249327, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106698, 100000⟩ 279733336919312438041985627390851194464402470248705659483754596086741796176733879665365625226916195631183215319096518527726947651312495615710377863689493853055801993969935899900781609856123585963604307342032998418762227538163894610356771641813375721503921311093232928957886420389650196547993377531235270200237147089991301793663545839316705076824978135889551289403864160381844800339851969251535108757818317948600861714663956540930263855502751777424312352193156201162581042215406393993164408)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106650, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 143792640⟩ .keep (.splitA1 ⟨10899751, 71896320⟩ .keep (.splitA0 ⟨14249327, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106698, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775405148855121633441413836476830249242430379191704208232454046046690378062472753508489771196213742588193141509721913001236870909262529223721274385492326242503495014095156432548410056584305641072328074864362010531425167820551190201847637707456569506843069801277637315554683370803930875977233036920)

theorem n6Chunk01521_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01521Box n6Chunk01521Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01522Box : CellBox5To9 :=
  ⟨⟨14249327, 35948160⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01522Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106315, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨398611, 3994240⟩ .keep (.splitA1 ⟨21698833, 143792640⟩ .keep (.splitA0 ⟨1195833, 7988480⟩ .keep .pruneDef))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106362, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486750368200127431024430252098787778750428376436179084040081293114500763148808367082544443906672963184917321841993743573969206580293877656240827292339419653057898957006154204295194186991493947134127221711017561971677341163125127067330670588330776138705231648288628795008305074745179205664342721282924082243127563744888

theorem n6Chunk01522_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01522Box n6Chunk01522Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01523Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨14249327, 35948160⟩, ⟨1, 1024⟩, ⟨3, 2048⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01523Tree : CellTree5To9 :=
  .split 2 ⟨1, 2048⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106572, 100000⟩ 279733336919312438041985627390851194464402470240539203328640245537883137775372944502677973488679523712546109307880041761647932185707249604640892220126528579240520375851586297387041030699655098297118396981502118883068705349225424557726505476579965111780784669710170438463145050098819308671224018469089230920719165889549982414843673093202827462619506089684116323470420327934861789239526598960872779353573648461201549063583380727146458474664374455719246757070679460661954937548317324039648888)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106614, 100000⟩, (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 71896320⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .keep) (.splitA0 ⟨14249327, 287585280⟩ .keep .keep)) (.splitA1 ⟨10899751, 71896320⟩ (.splitA0 ⟨14249327, 95861760⟩ .keep .keep) (.splitA0 ⟨14249327, 95861760⟩ .keep .keep))) (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .keep) (.splitA0 ⟨14249327, 287585280⟩ .keep .keep)) (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 95861760⟩ .keep .keep) (.splitA0 ⟨14249327, 95861760⟩ .keep .keep)))) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ (.splitA0 ⟨14249327, 57517056⟩ .keep .keep) (.splitA0 ⟨14249327, 57517056⟩ .keep .keep)) (.splitA1 ⟨10899751, 71896320⟩ (.splitA0 ⟨99745289, 287585280⟩ .keep .keep) (.splitA0 ⟨99745289, 287585280⟩ .keep .keep))) (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 57517056⟩ .keep .keep) (.splitA0 ⟨14249327, 57517056⟩ .keep .keep)) (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨99745289, 287585280⟩ .keep .keep) (.splitA0 ⟨99745289, 287585280⟩ .keep .keep))))), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨5706, 100000⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 143792640⟩ .keep (.splitA1 ⟨10899751, 71896320⟩ .keep (.splitA0 ⟨14249327, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨106638, 100000⟩, (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 47930880⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 31953920⟩ .keep (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10899751, 47930880⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 47930880⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 31953920⟩ .keep (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10899751, 47930880⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 95861760⟩ (.splitA0 ⟨99745289, 287585280⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨99745289, 287585280⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106663, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437578304181185044421165461440674613798289979028451649474461157456437782974879784528942144760863606486565937942295760995914424211652883068843981090945156381911781985952086136328205625506718534000924097101975728951467126325092745273445298300314175520237688844271259802638427279143308958920069387188672416113591957730084746083075747153280744250610624891552509127654468712506952346564138583534827128)

theorem n6Chunk01523_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01523Box n6Chunk01523Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01524Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨14249327, 35948160⟩, ⟨3, 2048⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01524Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106520, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 143792640⟩ .keep (.splitA1 ⟨10899751, 71896320⟩ .keep (.splitA0 ⟨14249327, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106520, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303192480595362451564573426461497393144607634302097521340478872659535610137540568312897162575187671795806476110956043286924660209564496724735080111835463403326478376766498121225187687080728591038374540926619771573489853650608499831790327403501882446070663891582835535987506681259633204178171706138816411027743426048572881464658122023335800

theorem n6Chunk01524_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01524Box n6Chunk01524Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01525Box : CellBox5To9 :=
  ⟨⟨14249327, 35948160⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01525Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106176, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨398611, 3994240⟩ .keep (.splitA1 ⟨21698833, 143792640⟩ .keep (.splitA0 ⟨1195833, 7988480⟩ .keep .pruneDef))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨2790277, 7988480⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨106200, 100000⟩, (some ⟨(.splitA0 ⟨2790277, 15976960⟩ (.splitA1 ⟨21698833, 95861760⟩ .keep (.splitA0 ⟨2790277, 31953920⟩ (.splitA1 ⟨21698833, 63907840⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 95861760⟩ (.splitA0 ⟨8370831, 31953920⟩ (.splitA1 ⟨21698833, 191723520⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 191723520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨2790277, 7988480⟩, ⟨0, 1⟩, ⟨21698833, 63907840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨2790277, 15976960⟩ (.splitA1 ⟨21698833, 127815680⟩ .keep (.splitA0 ⟨2790277, 31953920⟩ .keep (.splitA1 ⟨65096499, 255631360⟩ (.splitA0 ⟨8370831, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨21698833, 127815680⟩ (.splitA0 ⟨8370831, 31953920⟩ (.splitA1 ⟨21698833, 255631360⟩ .keep (.splitA0 ⟨2790277, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨21698833, 255631360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨2790277, 7988480⟩, ⟨0, 1⟩, ⟨21698833, 63907840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106200, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775365232048930939045180709022569512471109030166495499081624045974754482334265761188933949976187620538820272329367274811622013084496026454081869879413849096332517803056943551258414991333293717550304870697369361188110339028123927332888628056010057003929324524278297739416963919573759866446689040248)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106179, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨398611, 3994240⟩ .keep (.splitA1 ⟨21698833, 143792640⟩ .keep (.splitA0 ⟨1195833, 7988480⟩ .keep .pruneDef))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨2790277, 7988480⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106215, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486744477519263114187663802216738214355781492476635416469312888787904800852923149741398734810753138101124326408573352638296723415786940560090225951785532402872753226793421152183612682409041580458489773405874041953124332528974722560165353616313362099670968627540619249100713710482740135649817346340021033553287192213368)

theorem n6Chunk01525_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01525Box n6Chunk01525Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01526Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01526Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106656, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106703, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303193349906421043171516963966411543075345940538159557656990711712124235937919931027680372359184915554747333464445825268770651037022279877115861248986665308354975199543965211614063914572210005862653706474885201789548919597546472223699830131761074984854720461887691716879635051658016429638396896159208422156865175309054011233627644259432312)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106319, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨398611, 3994240⟩ .keep (.splitA1 ⟨21698833, 143792640⟩ .keep (.splitA0 ⟨1195833, 7988480⟩ .keep .pruneDef))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106366, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303193349906421043171516963966411543075345940538159557656990711712124235937919931027680372359184915554747333464445825268770651037022279877115861248986665308354975199543965211614063914572210005862653706474885201789548919597546472223699830131761074984854720461887691716879635051658016429638396896159208422156865175309054011233627644259432312)

theorem n6Chunk01526_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01526Box n6Chunk01526Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01527Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01527Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107587, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107587, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838761039975742085689664044278022030778066193529958821995872037870420499897319780945900439035974627521683428160303879818008260007722345622333234776466500894883679901366244118420740026415577684374608074522123819300680270741376998717557170319708674435654355717185251013186754177835650593408837333899078205935967569973952879261284451735510062156472672795266739385085928497017901704397154988720897223299679077941315187406064661129707800823469334225177286398146168

theorem n6Chunk01527_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01527Box n6Chunk01527Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01528Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01528Tree : CellTree5To9 :=
  .split 1 ⟨1, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107233, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107233, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486750368200127431024430249603987391832028057908746912632711718871656189082387488748901429578060457645345254949609871261513039768188890143689553796969373310798923741510933471543508890369430776415330826419254482955581973607663455014185149876397411996435996371213507959708735305436962354552015774758647112775801780008568)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107231, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107231, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303192480595362451564573426461497393144607634302097521340478872659535610137540568312897162575187671795806476499085566362101893996809368840360718926056967682500631161529507627737925858674950173757976748088239259195422527933376801374685338432205486564917001951419377353766405480081820341855398455794589571566953641137042942158231230874089080)

theorem n6Chunk01528_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01528Box n6Chunk01528Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01529Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01529Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107719, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107719, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207489273989384625243514297019014707300412281047586144606444126049683094792685421551120044953648546129264373120007925483210162576984107923907139303323188049030793378310844138759012383144529009154657439947621483942486585050062089584433428226790220638279526965481262274995768024211219400225341539824933886873485093164874612075587279728129433251053669113624184)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107360, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107360, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207489273989384625243514297019014707300412281047586144606444126049683094792685421551120044953648546129264373120007925483210162576984107923907139303323188049030793378310844138759012383144529009154657439947621483942486585050062089584433428226790220638279526965481262274995768024211219400225341539824933886873485093164874612075587279728129433251053669113624184)

theorem n6Chunk01529_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01529Box n6Chunk01529Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01530Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01530Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107580, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107580, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026076885340461687575883564221591613840607100389306046249651022342673125393749594049288673290588635043920446177421600483076962984097236095171601640468238219909090124016222179874114014844005240606115993073221176223945681443761573917220542769826839881897778226056006048324804556016927105368995391089890311390047212449171720913240787523171960)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107226, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107226, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026076885340461687575883564221591613840607100388994196201286222372101817157337588023340634031145594803111546083639295755359399108696275696794034953181908377143489503816389124056054713645804968713131075953277757297030665313625538983130415291058396700334992661501499689845443129723734314612876602030314041705927576815694359204066890855446136)

theorem n6Chunk01530_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01530Box n6Chunk01530Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01531Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01531Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107711, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107711, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911705458255570870517299284148505860504016423233186342909905189180584039707242682158587172687149982319748844650255888646194565224786067586341424492831970047218694493631555615600034665108825462036417640935835387633246942343268816854503291953979346038261439117115753120796234204189263542084429997250736590844443388697188385063388306238970400572724157138664850671190419239322329512210959425752070037397902996230508375719577481110171315304056)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107356, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107356, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911705458255570870517299284148505860504016423233186342909905189180584039707242682158587172687149982319748844650255888646194565224786067586341424492831970047218694493631555615600034665108825462036417640935835387633246942343958273387391040366320437064190303341566767259431873248301422216611454858178763568360525888940164458542611417932887391924805040162560942211138308176941212838976290502774217527772080748303922322917760430201683651819128)

theorem n6Chunk01531_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01531Box n6Chunk01531Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01532Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01532Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106786, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106975, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775405148855121633441413834363652124699761886263726332371253255409939778342246619538297999137652649782497906619063870304636535973987520706430617102408384195440368834517252174164895158216536491858115461445512336525124287674164680011155904389025572123541135938193655715092581243146474577392727193464)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106445, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨398611, 3994240⟩ .keep (.splitA1 ⟨21698833, 143792640⟩ .keep (.splitA0 ⟨1195833, 7988480⟩ .keep .pruneDef))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106540, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775405148855121633441413834363652124699761886263726332371253255409939778342246619538297999137652649782497906619063870304636535973987520706430617102408384195440368834517252174164895158216536491858115461445512336525124287674164680011155904389025572123541135938193655715092581243146474577392727193464)

theorem n6Chunk01532_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01532Box n6Chunk01532Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01533Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01533Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107012, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107012, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207489273989384625243514297019014707300412281047586144606444126049683094792685421551120044953648546129264373120007925483210162576984107923907139303323188049030793378310844138759012383144529009154657439947621483942486585050062089584433428226790220638279526965481262274995768024211219400225341539824933886873485093164874612075587279728129433251053669113624184)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106576, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ .keep (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) (.splitA0 ⟨1195833, 3994240⟩ .pruneDef (.splitA1 ⟨21698833, 47930880⟩ .pruneDef (.splitA0 ⟨2790277, 7988480⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨106576, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ .keep (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) (.splitA0 ⟨1195833, 3994240⟩ .pruneDef (.splitA1 ⟨21698833, 47930880⟩ .pruneDef (.splitA0 ⟨2790277, 7988480⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ .keep (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106717, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437578304181185044421241189114174287047329350470554971993702460416344438460893110917947113042667443651196726127726692974878987999409515079845026945989068750798286937262335996376678899470257803892222010367073026330634557970236973398599326596475951416897136845312870961072438265207950068678251370646781396388877304599819779337205713629661632940363769821903335650576965525590306977782120717598816120)

theorem n6Chunk01533_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01533Box n6Chunk01533Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01534Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01534Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106882, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106882, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026076885340461687575883564221591613840607100388994196201286222372101817157337588023340634031145594803111546083639295755360778021762051193618717135233766105592391532093660402144279030994859018434987129908309922297516617460583985206518249273762558466382784844581395467720680896377264976766920897011062397210074404710090725102249915528476280)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106449, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106449, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026076885340461687575883564221591613840607100388994196201286222372101817157337588023340634031145594803111546083639295755360778021762051193618717135233766105592391532093660402144279030994859018434987129908309922297516617460583985206518249273762558466382784844581395467720680896377264976766920897011062397210074404710090725102249915528476280)

theorem n6Chunk01534_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01534Box n6Chunk01534Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01535Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01535Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107011, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107011, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911705458255570870517299284148505860504016423233186342909905189180584039707242682158587172687149982319748844650255888646194565224786067586341424492831970047218694493631555615600034665108825462036417640935835387633246942343958273387391040366320437064190303341566767259431873248301422216611454858178763568360525888940164458542611417932887391924805040162560942211138308176941212838976290502774217527772080748303922322917760430201683651819128)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106578, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106578, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911705458255570870517299284148505860504016423233186342909905189180584039707242682158587172687149982319748844650255888646194565224786067586341424492831970047218694493631555615600034665108825462036417640935835387633246942343958273387391040366320437064190303341566767259431873248301422216611454858178763568360525888940164458542611417932887391924805040162560942211138308176941212838976290502774217527772080748303922322917760430201683651819128)

theorem n6Chunk01535_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01535Box n6Chunk01535Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01536Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01536Tree : CellTree5To9 :=
  .split 1 ⟨5, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107323, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107323, 100000⟩ 19579102205527571140539857976899433102555950142943716021966420498987510823871773867627489222182594626015996676788245334150324273300530905438565981784941837267430522649286050258374600511627164660766692289797130995742918679226871336941807859243397600582936437123690679976580031979057015566938903506691121750394561349666294563300930179347152271370776509282333397793011830270607409289796063243448087513912272350009652751638772234768810941549142981727368650292124291398887229974786217974867531052617260893864482954339333897451984256295891678656312464399407011565016866412956343406774228966930040)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107322, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107322, 100000⟩ 132673157165929524819541034494115393499549770000209785431749421592429537534572053567062457520975907624338393749591358498429561120109455243531654197639399909689449928542430482243968571738178978326946711863536317990917804012524574691510541573791079820449591744464830215148788260800720903186044975467457522513637430253374042376574391556693537702167426512302904176104471431495025530911610916085870144626775733737798515496822022123217786051975644411035351884842557639298270231853422370051198038802659266806326795483140334641027612909087631222677193752955066763170464090519160)

theorem n6Chunk01536_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01536Box n6Chunk01536Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01537Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01537Tree : CellTree5To9 :=
  .split 1 ⟨5, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106966, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7074329, 35948160⟩ (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 71896320⟩ .keep (.splitA1 ⟨7300057, 47930880⟩ .keep (.splitA0 ⟨7074329, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7074329, 71896320⟩ (.splitA1 ⟨7300057, 15976960⟩ (.splitA0 ⟨7074329, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7300057, 23965440⟩ (.splitA0 ⟨7074329, 23965440⟩ (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨7300057, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106966, 100000⟩ 132673157165929524819541034494115393499549770004083008169119046122373220450245465916577393515808709412861539312184501170690978639507911462078896471173924346715069066192591760077739568374942001525876537344976304953619728587533223103303192480595362451564573426461497393144633794180202654819994215067962039766118270271043380202319238525936016328208515245264606355007556824810302172037382845518474224242935272989447288172341051269635824623296729602899273398131981285459725874844659030273711744005465547244773172475111214049746060120646498263066334543925437419765039306864504)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106966, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106966, 100000⟩ 19579102205527571140539857976899433102555950142943716021966420498987510823871773867627489222182594626015996676788245334150324273300530905438565981784941837267430522649286050258374600511627164660766692289797130995742918679226871336941807859243397600582936437123690679976580031979057015566938903506691121750394561349666294563300930179347152328648584346232968027216394070908115306847541784744406557236903030228977202523859165710138780930262588600733749456945178272516994970686655675870262030325577935575085555717044431359901619350644812910311854962517538948414301688114998048986266965516973688)

theorem n6Chunk01537_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01537Box n6Chunk01537Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01538Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01538Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107446, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107446, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996465649039856711783422127632976906722355759944053191406640831691243388309548517791734159673329789218433007907428243173802239507427574412265508033250736303292320813791482465618352058485069635082173493454105963000504024673993239701952248200143878052716229962498015632297112645694290974707778338894792489501753859339896)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107096, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107096, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398644566600317488789015923791941344463201366717562750146023855163578120500498545612702558662853280915010179433618820187383497401101473527723343535737645467867967549630943990562979043318927454454916550183033899789227578452132594376712866141120359088163902018435138233726233019933858499255422691267833269197046002710136)

theorem n6Chunk01538_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01538Box n6Chunk01538Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01539Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01539Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107315, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107315, 100000⟩ 2889365500626954675076805819127651262732427663021063715641162798761239463632576849388395055245838500838755850917550619021385023569483390921905942727112606387820528601913281720408431678995958563454961442932489218089390357328433186636247987653012792695690425081145906254847122439493857432133792122775988058856976402122831883807047791752538872989054924687776658338427621884351772955866881659047479295690350634344650797591382036049846749547429140970894456386666335249515824067604610189171943684584937921203895006905742933734159338846088384983799071288641190832921495087821682722029665288474805699071505629145691768)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106969, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106969, 100000⟩ 2889365500626954675076805819127651262732427663021063715641162798761239463632576849388395055245838500838755850917550619021385023569483390921905942727112606387820528601913281720408431678995958563454961442932489218089390357328433186636247987653012792695690425081145906254847122439493857432133792122775988058856976402122851842210143138950655436716185293073437332851031976459766900174116950797226942859867956092567038469884293220347396283414232940626013646718896307414899666557386773409820421723363752959088109745253527160112461876933160596249658782411940221571365127965076822367013582251387287797635220758412621432)

theorem n6Chunk01539_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01539Box n6Chunk01539Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01540Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01540Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107444, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107444, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755221249064052962266585282044370150922112570909761653626898436309527137852234794770186316057642119231351360272077847325641067117295427080653563307765194131135474822677091900975363451918830697550881517746499331003521505327205044853725120455780399681229622757144103610432100801804185253856427527325463627454349149237860017910598591805048)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107097, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107097, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755221249064052962266585282044370150922112590868164748974096552873254268220620455444698920412217534256823784644196766015281724966875082007010574201189662573060427262401471784911300059310548680399195720946556060514378270502582259297354992282313967126668862690452208161640804690692737938336869102396672696211909565661444970214038691083896)

theorem n6Chunk01540_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01540Box n6Chunk01540Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01541Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01541Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106529, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 35948160⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 23965440⟩ (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10899751, 35948160⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨106529, 100000⟩, (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 47930880⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 31953920⟩ .keep (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10899751, 47930880⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14249327, 71896320⟩ (.splitA1 ⟨10899751, 47930880⟩ .keep (.splitA0 ⟨14249327, 143792640⟩ (.splitA1 ⟨10899751, 31953920⟩ .keep (.splitA0 ⟨14249327, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10899751, 47930880⟩ (.splitA0 ⟨14249327, 47930880⟩ (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10899751, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106529, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838761039975742085689664044278022030778066193529958821995872037870420499897319780945900439035974627521683428160303879818008260007722345622337095293077739577026938861073553219205687387886125155691280334460783869729189036615122282778584549762533144450176575559780221959704956815672335982018904788839711790811194471224019813071641986287227674716758185058325670408161941548830377190959178171253034659559832716322716624212395793917864240848344789981583169904146296)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106197, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106197, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838761039975742085689664044278022030778066193529958821995872037870420499897319780945900439035974627521683428160303879818008260007722345622337095293077739577026938861073553219205687387886125155691280334460783869729189036615122282778584549762533144450176575559780221959704956815672335982018904788839711790811194471224019813071641986287227674716758185058325670408161941548830377190959178171253034659559832716322716624212395793917864240848344789981583169904146296)

theorem n6Chunk01541_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01541Box n6Chunk01541Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01542Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01542Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106659, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106659, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398644566600317488789015923791941344463201366709110037647853211221940683941834279908401001446275336560962808089192037746475899649510797433520828529422855147975853490768826429610936074722918830799509516952499712845243497105432890093890043084271971361632523003968769781042208032112444148875150107644000651902682194736760)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106326, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ .keep (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106373, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026076885340461687575883564221591613840607100389306046249651022342669163184766076404285203184833482264271534321883069820235236480120614922835062818709772139217719151920561870846399786679997292649317159089708796107076671853016335703986938491965982269616453395480316802267956055778284451373087330023363565858927735762369708685671042729342584)

theorem n6Chunk01542_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01542Box n6Chunk01542Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01543Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01543Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106535, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106535, 100000⟩ 2889365500626954675076805819127651262732427663021063715641162798761239463632576849388395055245838500838755850917550619021385023569483390921905942727112606387820528601913281720408431678995958563454961442932489218089390357328433186636247987653012792695690425081145906254847122439493857432133792122775988058856976402122851842210143138950655436716185293073437332851031976459766900174116950797226942859867956092567038469884293220347396283414232940626013646718896307414899666557386773409820421723363752959088109745253527160112461876933160596249658782411940221571365127965076822367013582251387287797635220758412621432)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106206, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨398611, 3994240⟩ .keep (.splitA1 ⟨21698833, 143792640⟩ .keep (.splitA0 ⟨1195833, 7988480⟩ .keep .pruneDef))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106206, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996466385374964751388017933556383053906886649867423766175413023660855810382588618649866536702541813408553344123525256272581253002117852905993153569361513516440720186677878465151762472402666565003080443822182277253408341738082142598934214513852740693688082497083740145514739211818035831912527985481654307155613220042360)

theorem n6Chunk01543_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01543Box n6Chunk01543Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01544Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01544Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106760, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106760, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755221249064052962266585282044370150922112590868164748974096552869027911971535133473880202132885401404673006035907793838258039294661690786556775325394324525959169759244076624965243029879489899923174236648551748686674753887315165825362951608964114985257451162028014298375115183459553711994856608485965521021773273849528661566856787097208)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106334, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨21698833, 71896320⟩ .keep (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨21698833, 47930880⟩ (.splitA0 ⟨398611, 7988480⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21698833, 71896320⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21698833, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106380, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996489948098422018735083723105379763811875127415282158776123166688453316719871795745918857354697312204948227061275016787173484144677722600541879219920338639619674749347181006191936323679479002673649323752402310850917555834604158985802723139522828442035352954725237285555447041313402110911724967303949562695352352994936)

theorem n6Chunk01544_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01544Box n6Chunk01544Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01545Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01545Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107576, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107576, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996465649039856711783422127632976906722355759944053191406640831691243388309548519317921545128618700827285801615538804319354060031714959842142667838658437617154706735340586996902734780668775078299078930542354505513224712577023205498725551537961656583614512685710798492354603377156070691360026660228907751376186550744696)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107225, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107225, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996489211763313979130487917181973616627344237491911584007350974718840894646831697940161275494158303427847161871105266822624235084607537885358211221156866394307137178133913980871620916153302652827127355496843201199100845731109441490020352086700881390922142160388934942449886283521490339773402167608732587882492663920248)

theorem n6Chunk01545_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01545Box n6Chunk01545Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01546Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01546Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107706, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107706, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398644566600317488789015923207222503779178451146417192710744500036026121421632070909787993710650448788517300269089631289611442609757318668743935619437103166162075678315506299998260783668266610257676000299504328424214207535915505484705171018684281030914248743869535009612311655422228673957340004222979931226468420908664)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107354, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107354, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398644566600317488789015923207222503779178451146417192710744500036026121421632070909787993710650448788517300269089631289611442609757318668743935619437103166162075678315506299998260783668266610257676000299504328424214207535915505484705171018684281030914248743869535009612311655422228673957340004222979931226468420908664)

theorem n6Chunk01546_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01546Box n6Chunk01546Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01547Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01547Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107573, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107573, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755221249064052962266585282044370150922112570909761653626898436305300781603149472799364017915320176066205100505863651811419602533978838489037562261115506535970628154091149087258016177870890647650512543361822072830252892682988459068845886228075698988772646748622760533046143860443688737676828008109119564816333243146772538260371535263352)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107225, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107225, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398643093930101409579824291402007114062918554731722556555729133451466374778654515581466711879760021032007072642696643016333870693516861298683179611080383608285817703123999132557614345636291084506718684158777919436492749665192571597323492226619991720691128775018778157430851807627877643394419058745810155566880479737464)

theorem n6Chunk01547_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01547Box n6Chunk01547Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01548Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01548Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107702, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4682663, 11982720⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107702, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398643093930101409579824291402007114062918554596479156584998830385267389840026267365016567325090734585299452074669022007441312713825349131935877501619815069699940776007052617614207705753111925157154598399662577312960222524822070297071783254114571820071088511205121227851204464092947728423947064000514435527429798196856)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107354, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨7300057, 11982720⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107354, 100000⟩ 426395087403768863173577706132995307634404835544378321897605805977090844837371485232666909863560673592581359005382899415995569498235922784723747742108940909457001079383843035986789312055287387853690770880066337960209428721839737577168372536738407723028559877695488390119397087333824279321204991901619255275760647687299312101134388834614796089351795941456868693060226608426111798897917854612121698120891114055395412752919198496714311691183201145203956277105384460866544304508421692990806764997936634614767928972156591734411207819733222645161949889993220093342852859207439108331884030588291015293922813155182769042297646124419741304)

theorem n6Chunk01548_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01548Box n6Chunk01548Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01549Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01549Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106884, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106884, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996489211763313979130487917181973616627344237491911584007350974718840894646831697940161275494158303427847161871105266822624235084607537885358211221156866394307137178133913980871620916153302652827127355496843201199100845731109441490020352086700881390922142160388934942449886283521490339773402167608732587882492663920248)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106454, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106454, 100000⟩ 19579102205527571140539857976899433102555950143515302810580262165870731660055971136938747713770506823373543212699730080448907302629838796956429743170145341614928093358376651562122220280764587891487597885844302757787836983886802490530207360986320438346026075146718344504361996489211763313979130487917181973616627344237491911584007350974718840894646831697940161275494158303427847161871105266822624235084607537885358211221156866394307137178133913980871620916153302652827127355496843201199100845731109441490020352086700881390922142160388934942449886283521490339773402167608732587882492663920248)

theorem n6Chunk01549_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01549Box n6Chunk01549Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01550Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01550Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107012, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107012, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625758589829416095439172794586256917211742240867455367769826534661496694037979110037197931983515601073569265651137677661541663224510615308211230259554337737582595480871735556042140955062105353677789315609683357011563159760083794900221099825815789897331871238084751561138588743526941392476997808703367633417783771383489194512960789023258232)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106583, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106583, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625758589829416095439172794586256917211742240867455367769826534661496694037979110037197931983515601073569265651137677661541663224510615308211230259554337737582595480871735556042140955062105353677789315609683357011563159760083794900221099825815789897331871238084751561138588743526941392476997808703367633417783771383489194512960789023258232)

theorem n6Chunk01550_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01550Box n6Chunk01550Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01551Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk01551Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106888, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106888, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398643093930101409579824311360410209410116671295449686924114794125978979133229930606939136251878939721647730492276297942690881586941329740608132050804763492221754310515717115405928548836347814017575449334155133880122621491726139042762732159928096271899832663907330841911293382699086712151979475169395107870320579016312)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106462, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106462, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398643093930101409579824311360410209410116671295449686924114794125978979133229930606939136251878939721647730492276297942690881586941329740608132050804763492221754310515717115405928548836347814017575449334155133880122621491726139042762732159928096271899832663907330841911293382699086712151979475169395107870320579016312)

theorem n6Chunk01551_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01551Box n6Chunk01551Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01552Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk01552Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107016, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14249327, 35948160⟩, ⟨0, 1⟩, ⟨10899751, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨107016, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398643093930101409579824291402007114062918554731722556555729133451466374778654518633841482790337844250057393585497541061962876739276166639176117602656460187973765717800933592846895203289249903643667130088209568416705524072017338822236952163688775444573152742667016470795604269235577334508308401981836312237250725770872)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106590, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨21698833, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106590, 100000⟩ 2889365500626954675076805819127651262732427663105415037284947262632309032414465392920631941789621143676753077548334786787500953323677826581733391778117771334724613156620555523771194228146938427082487204061478241775194760161485493297369503455711290479530059565907443165477625755112585181729011398643093930101409579824291402007114062918554731722556555729133451466374778654518633841482790337844250057393585497541061962876739276166639176117602656460187973765717800933592846895203289249903643667130088209568416705524072017338822236952163688775444573152742667016470795604269235577334508308401981836312237250725770872)

theorem n6Chunk01552_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01552Box n6Chunk01552Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01553Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01553Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105856, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨2890133, 7189632⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨2890133, 14379264⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 28758528⟩ .keep (.splitA1 ⟨599949, 3994240⟩ .keep (.splitA0 ⟨2890133, 19172352⟩ .keep .pruneDef))) (.splitA0 ⟨2890133, 28758528⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨2890133, 57517056⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 9586176⟩ (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨20230931, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨20230931, 57517056⟩, ⟨0, 1⟩, ⟨1799847, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105856, 100000⟩ 41281354200282592295570789593959692029401112049556935897942938861957256175242517382938581731608522643502769795770437578304181185044421165461440674613798289979028451649474461157456437782974879784528942144760863606486565996414179829405769550302394591710396724663924973386867160325520503315437507940625613128668909073234087523055646262519711206604971658664327890664765365663367413704963492799387003686546884609900214840500421924273512911698169459237630545374181094282193697925621659708010044110221039758579562104)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105537, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨4299499, 7189632⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7275667, 35948160⟩ (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 71896320⟩ .keep (.splitA1 ⟨4299499, 28758528⟩ .keep (.splitA0 ⟨7275667, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7275667, 71896320⟩ (.splitA1 ⟨4299499, 9586176⟩ (.splitA0 ⟨7275667, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 23965440⟩ (.splitA1 ⟨4299499, 28758528⟩ .keep .pruneDef) (.splitA1 ⟨4299499, 28758528⟩ (.splitA0 ⟨50929669, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 9586176⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105537, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443532407982934228207030975981898616480593365815987624623120993743798850616007724122725269208877062401172639485282508980980155985045224669259526914795114315499428353703911426120484541123686200864570093742324832958272818100015210480979794252602558529058030468031709296604653534775971721564239679849145219709533827792256596214251477810468907194931380108637288094648544449913124472)

theorem n6Chunk01553_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01553Box n6Chunk01553Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01554Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01554Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105985, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨2890133, 7189632⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨2890133, 14379264⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 28758528⟩ .keep (.splitA1 ⟨599949, 3994240⟩ .keep (.splitA0 ⟨2890133, 19172352⟩ .keep .pruneDef))) (.splitA0 ⟨2890133, 28758528⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨2890133, 57517056⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 9586176⟩ (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨20230931, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨20230931, 57517056⟩, ⟨0, 1⟩, ⟨1799847, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106033, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775405148855121633441413836476830249242422871646236499613749164557488933381566990909390893347538555158092963984627008019647340012995326365872283273292343452936643108994552996115155217476400554596832786444214997766383728489404091665049370787867568194350500631858371730446021750014439646630013007480)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105666, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨4299499, 7189632⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7275667, 35948160⟩ (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 71896320⟩ .keep (.splitA1 ⟨4299499, 28758528⟩ .keep (.splitA0 ⟨7275667, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7275667, 71896320⟩ (.splitA1 ⟨4299499, 9586176⟩ (.splitA0 ⟨7275667, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 23965440⟩ (.splitA1 ⟨4299499, 28758528⟩ .keep .pruneDef) (.splitA1 ⟨4299499, 28758528⟩ (.splitA0 ⟨50929669, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 9586176⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105713, 100000⟩, (some ⟨(.splitA0 ⟨50929669, 287585280⟩ (.splitA1 ⟨4299499, 19172352⟩ .keep (.splitA0 ⟨50929669, 575170560⟩ (.splitA1 ⟨4299499, 12781568⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨4299499, 19172352⟩ (.splitA0 ⟨50929669, 191723520⟩ (.splitA1 ⟨4299499, 38344704⟩ .keep .pruneDef) (.splitA1 ⟨4299499, 38344704⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 12781568⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨50929669, 287585280⟩ (.splitA1 ⟨4299499, 25563136⟩ .keep (.splitA0 ⟨50929669, 575170560⟩ .keep (.splitA1 ⟨12898497, 51126272⟩ (.splitA0 ⟨50929669, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨4299499, 25563136⟩ (.splitA0 ⟨50929669, 191723520⟩ (.splitA1 ⟨4299499, 51126272⟩ .keep (.splitA0 ⟨50929669, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨4299499, 51126272⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 12781568⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105748, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652348644011324065276322841340042163362393123689278228092153822341027361435929986533058884047553975405410371121393485062244668418653301533090397484051255202971092250451117400205188584496074499924658045211206083826345110023235459094200553367085509550713074992070749030743349093622303610753915223446494547506683288878425594273937290699410370951713108730989748916435232289929807677367702554752284280)

theorem n6Chunk01554_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01554Box n6Chunk01554Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01555Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨2890133, 7189632⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01555Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105843, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨2890133, 7189632⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨2890133, 14379264⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 28758528⟩ .keep (.splitA1 ⟨599949, 3994240⟩ .keep (.splitA0 ⟨2890133, 19172352⟩ .keep .pruneDef))) (.splitA0 ⟨2890133, 28758528⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨2890133, 57517056⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 9586176⟩ (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨20230931, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨20230931, 57517056⟩, ⟨0, 1⟩, ⟨1799847, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105867, 100000⟩ 6092052607590142527494998624914379431544403110064777344947040290355241631002308231307128490252382026613855329682253776602112252920393205400773177153687790288388233098527730671192325863150300558813280510754764891463224330203190888709775365232048930939045180709022569512471109030166495499081624045974754482334265761188933949976187620538820272329367274811622013084496026454081869879413849096332517803056943551258414991333293717550304870697369361188110339028123927332888628056010057003929324524278297739416963919573759866446689040248)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105848, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨2890133, 7189632⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨2890133, 14379264⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 28758528⟩ .keep (.splitA1 ⟨599949, 3994240⟩ .keep (.splitA0 ⟨2890133, 19172352⟩ .keep .pruneDef))) (.splitA0 ⟨2890133, 28758528⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨2890133, 57517056⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 9586176⟩ (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨20230931, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨20230931, 57517056⟩, ⟨0, 1⟩, ⟨1799847, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105884, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486744477519263114187663802216738214355781492476635416469312888787904800852923149741398734810753138101124326408573352638296723415786940560090225951785532402872753226793421152183612682409041580458489773405874041953124332528974722560165353616313362099670968627540619249100713710482740135649817346340021033553287192213368)

theorem n6Chunk01555_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01555Box n6Chunk01555Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01556Box : CellBox5To9 :=
  ⟨⟨2890133, 7189632⟩, ⟨7275667, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01556Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105549, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨4299499, 7189632⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7275667, 35948160⟩ (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 71896320⟩ .keep (.splitA1 ⟨4299499, 28758528⟩ .keep (.splitA0 ⟨7275667, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7275667, 71896320⟩ (.splitA1 ⟨4299499, 9586176⟩ (.splitA0 ⟨7275667, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 23965440⟩ (.splitA1 ⟨4299499, 28758528⟩ .keep .pruneDef) (.splitA1 ⟨4299499, 28758528⟩ (.splitA0 ⟨50929669, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 9586176⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105573, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664395941991568107275036020314624956762353895546823025795901908807701193738854847702227180393921769123387535259541450920030421529844953944636728987638546138397236343279921787162115971860832246870255257576389103558240106122287226823493128700069795319165215220553832946838128639994344936317955572771824769237481084002812749201652378843615591792939752611119328292674361686021227837833020903837931865689877825075085958358657500622581694691192

theorem n6Chunk01556_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01556Box n6Chunk01556Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01557Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01557Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105993, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨2890133, 7189632⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨2890133, 14379264⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 28758528⟩ .keep (.splitA1 ⟨599949, 3994240⟩ .keep (.splitA0 ⟨2890133, 19172352⟩ .keep .pruneDef))) (.splitA0 ⟨2890133, 28758528⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨2890133, 57517056⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2890133, 9586176⟩ (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨20230931, 57517056⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨20230931, 57517056⟩, ⟨0, 1⟩, ⟨1799847, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106064, 100000⟩ 899028282686322258038129639338695036940324824753597525891747044838320915948906826628256392203733129889192655818630335071865089716400576325033999308197662328749168412734430540923219099821677563235634886302748305974200564152663214720486750368200127431024430249603987391832028611865713192744033085530213536576910010721287842879740188889653387107152603405898706916536942149359562629857513995309560147195789459209502684120647839468961451763002217485345368521008118010140588934701152882467414727066918875760260096073027256009684866309152852885106268272504)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105677, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨4299499, 7189632⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7275667, 35948160⟩ (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 71896320⟩ .keep (.splitA1 ⟨4299499, 28758528⟩ .keep (.splitA0 ⟨7275667, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7275667, 71896320⟩ (.splitA1 ⟨4299499, 9586176⟩ (.splitA0 ⟨7275667, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨4299499, 14379264⟩ (.splitA0 ⟨7275667, 23965440⟩ (.splitA1 ⟨4299499, 28758528⟩ .keep .pruneDef) (.splitA1 ⟨4299499, 28758528⟩ (.splitA0 ⟨50929669, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 9586176⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105748, 100000⟩, (some ⟨(.splitA0 ⟨50929669, 287585280⟩ (.splitA1 ⟨4299499, 19172352⟩ .keep (.splitA0 ⟨50929669, 575170560⟩ (.splitA1 ⟨4299499, 12781568⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨4299499, 19172352⟩ (.splitA0 ⟨50929669, 191723520⟩ (.splitA1 ⟨4299499, 38344704⟩ .keep .pruneDef) (.splitA1 ⟨4299499, 38344704⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 12781568⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨50929669, 287585280⟩ (.splitA1 ⟨4299499, 25563136⟩ .keep (.splitA0 ⟨50929669, 575170560⟩ .keep (.splitA1 ⟨12898497, 51126272⟩ (.splitA0 ⟨50929669, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨4299499, 25563136⟩ (.splitA0 ⟨50929669, 191723520⟩ (.splitA1 ⟨4299499, 51126272⟩ .keep (.splitA0 ⟨50929669, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨4299499, 51126272⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50929669, 143792640⟩, ⟨0, 1⟩, ⟨4299499, 12781568⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105783, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140861037632015807524575337548323572105486893024264568657983166949520366446893784925830031922172805716451520637699430544360962891238807433314567093078680464515019533087258956755144678963569108287845426800380998481741869264903799545733499197257292868955411360463518568385098787576903891700919304575986326600298183327746547273382261691285735768689921483371771896755022385494741777407579505787622697529603999977119905656)

theorem n6Chunk01557_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01557Box n6Chunk01557Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01558Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk01558Tree : CellTree5To9 :=
  .split 0 ⟨4884001, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105120, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4884001, 11982720⟩, ⟨0, 1⟩, ⟨10698413, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4884001, 23965440⟩ (.splitA1 ⟨10698413, 35948160⟩ (.splitA0 ⟨4884001, 47930880⟩ .keep (.splitA1 ⟨10698413, 71896320⟩ .keep (.splitA0 ⟨4884001, 31953920⟩ .keep .pruneDef))) (.splitA0 ⟨4884001, 47930880⟩ (.splitA1 ⟨10698413, 23965440⟩ (.splitA0 ⟨4884001, 95861760⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10698413, 35948160⟩ (.splitA0 ⟨4884001, 15976960⟩ (.splitA1 ⟨10698413, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10698413, 71896320⟩ (.splitA0 ⟨34188007, 95861760⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨34188007, 95861760⟩, ⟨0, 1⟩, ⟨10698413, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105120, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443532407982934228207030975981898616480593365815987624623120993743798850616007724122725269208877062401172639485282508980979921375144324522377337136560076619370613176106620632929730190665161813633578629972877599037216081044500487528898991138908866471102240798491853011555390690599846802197569429804630359349808901297515029902959617411526287099095393260032073436973783609358382712)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104819, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨7098719, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨7098719, 23965440⟩ (.splitA0 ⟨461021, 4493520⟩ .keep (.splitA1 ⟨7098719, 47930880⟩ .keep (.splitA0 ⟨461021, 2995680⟩ .keep .pruneDef))) (.splitA0 ⟨461021, 4493520⟩ (.splitA1 ⟨7098719, 15976960⟩ (.splitA0 ⟨461021, 8987040⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7098719, 23965440⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨7098719, 47930880⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨461021, 1497840⟩, ⟨0, 1⟩, ⟨7098719, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104819, 100000⟩ 118471676408022699017876222721649143683711051761834653120801897552352183761258143102375943796931793319837898088703676110841860097632115885484835796476392874609053042715804650676151878565360874633042407520724980185164136227042587351093960578896963187723489815217068057203083331894694023761171611276947987747570710103251890092261347743402732074292415372384877431898559767672951625374611358970218180414182676022662239107492654177851440768835189670349882117422720117864056)

theorem n6Chunk01558_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01558Box n6Chunk01558Tree = true := by
  prawitz_kernel_rfl

def n6Chunk01559Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk01559Tree : CellTree5To9 :=
  .split 0 ⟨4884001, 11982720⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105356, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨4884001, 11982720⟩, ⟨0, 1⟩, ⟨10698413, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4884001, 23965440⟩ (.splitA1 ⟨10698413, 35948160⟩ (.splitA0 ⟨4884001, 47930880⟩ .keep (.splitA1 ⟨10698413, 71896320⟩ .keep (.splitA0 ⟨4884001, 31953920⟩ .keep .pruneDef))) (.splitA0 ⟨4884001, 47930880⟩ (.splitA1 ⟨10698413, 23965440⟩ (.splitA0 ⟨4884001, 95861760⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10698413, 35948160⟩ (.splitA0 ⟨4884001, 15976960⟩ (.splitA1 ⟨10698413, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10698413, 71896320⟩ (.splitA0 ⟨34188007, 95861760⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨34188007, 95861760⟩, ⟨0, 1⟩, ⟨10698413, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105403, 100000⟩, (some ⟨(.splitA0 ⟨34188007, 191723520⟩ (.splitA1 ⟨10698413, 47930880⟩ .keep (.splitA0 ⟨34188007, 383447040⟩ (.splitA1 ⟨10698413, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10698413, 47930880⟩ (.splitA0 ⟨34188007, 127815680⟩ (.splitA1 ⟨10698413, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10698413, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨34188007, 95861760⟩, ⟨0, 1⟩, ⟨10698413, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨34188007, 191723520⟩ (.splitA1 ⟨10698413, 63907840⟩ .keep (.splitA0 ⟨34188007, 383447040⟩ (.splitA1 ⟨32095239, 127815680⟩ .keep (.splitA0 ⟨34188007, 766894080⟩ .keep .pruneDef)) (.splitA1 ⟨32095239, 127815680⟩ (.splitA0 ⟨34188007, 255631360⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10698413, 63907840⟩ (.splitA0 ⟨34188007, 127815680⟩ (.splitA1 ⟨10698413, 127815680⟩ .keep (.splitA0 ⟨34188007, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨10698413, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨34188007, 95861760⟩, ⟨0, 1⟩, ⟨10698413, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105439, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652348644011324065276322841340042163362393123689278228092153822341027361435929986533058884047553975405410371121393485062244668946947832668755643836391040119487698769298443436326710712456783526598560601936065558243600997680423353768595546624214188433060634494756286281282327556561880519140599222451578716238200965304866647298170198910598775099501949054291192620713639333974048356965855464649094776)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104947, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨7098719, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨7098719, 23965440⟩ (.splitA0 ⟨461021, 4493520⟩ .keep (.splitA1 ⟨7098719, 47930880⟩ .keep (.splitA0 ⟨461021, 2995680⟩ .keep .pruneDef))) (.splitA0 ⟨461021, 4493520⟩ (.splitA1 ⟨7098719, 15976960⟩ (.splitA0 ⟨461021, 8987040⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨7098719, 23965440⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨7098719, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨7098719, 47930880⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3227147, 8987040⟩, ⟨0, 1⟩, ⟨7098719, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105030, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443532407982934228207030975981898616480593365815987624623120993743798850616007724122725269208877062401172639221135243413147298227613335982593995081943327058059867901274430190056244924289307458787649950897301487544387560856783622459919400893405119951642776045523892462130182532836616302645049924714590991951759261831749905136317883428625573573584768549752792999737811054378841720)

theorem n6Chunk01559_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk01559Box n6Chunk01559Tree = true := by
  prawitz_kernel_rfl

def n6Spine01435Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01435Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩ n6Chunk01441Tree n6Chunk01442Tree
theorem n6Spine01435_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01435Box n6Spine01435Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01441_ok n6Chunk01442_ok

def n6Spine01436Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01436Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Spine01435Tree n6Chunk01443Tree
theorem n6Spine01436_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01436Box n6Spine01436Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01435_ok n6Chunk01443_ok

def n6Spine01437Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01437Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩ n6Chunk01444Tree n6Chunk01445Tree
theorem n6Spine01437_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01437Box n6Spine01437Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01444_ok n6Chunk01445_ok

def n6Spine01438Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01438Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Spine01437Tree n6Chunk01446Tree
theorem n6Spine01438_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01438Box n6Spine01438Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01437_ok n6Chunk01446_ok

def n6Spine01439Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01439Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01436Tree n6Spine01438Tree
theorem n6Spine01439_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01439Box n6Spine01439Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01436_ok n6Spine01438_ok

def n6Spine01442Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine01442Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Chunk01447Tree n6Chunk01448Tree
theorem n6Spine01442_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01442Box n6Spine01442Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01447_ok n6Chunk01448_ok

def n6Spine01443Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01443Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine01442Tree n6Chunk01449Tree
theorem n6Spine01443_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01443Box n6Spine01443Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01442_ok n6Chunk01449_ok

def n6Spine01444Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine01444Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Chunk01451Tree n6Chunk01452Tree
theorem n6Spine01444_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01444Box n6Spine01444Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01451_ok n6Chunk01452_ok

def n6Spine01445Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine01445Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Chunk01450Tree n6Spine01444Tree
theorem n6Spine01445_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01445Box n6Spine01445Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01450_ok n6Spine01444_ok

def n6Spine01446Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01446Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine01445Tree n6Chunk01453Tree
theorem n6Spine01446_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01446Box n6Spine01446Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01445_ok n6Chunk01453_ok

def n6Spine01447Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01447Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine01443Tree n6Spine01446Tree
theorem n6Spine01447_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01447Box n6Spine01447Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01443_ok n6Spine01446_ok

def n6Spine01448Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine01448Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Chunk01455Tree n6Chunk01456Tree
theorem n6Spine01448_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01448Box n6Spine01448Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01455_ok n6Chunk01456_ok

def n6Spine01449Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine01449Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Chunk01454Tree n6Spine01448Tree
theorem n6Spine01449_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01449Box n6Spine01449Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01454_ok n6Spine01448_ok

def n6Spine01450Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01450Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine01449Tree n6Chunk01457Tree
theorem n6Spine01450_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01450Box n6Spine01450Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01449_ok n6Chunk01457_ok

def n6Spine01451Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01451Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine01447Tree n6Spine01450Tree
theorem n6Spine01451_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01451Box n6Spine01451Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01447_ok n6Spine01450_ok

def n6Spine01455Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01455Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n6Chunk01458Tree n6Chunk01459Tree
theorem n6Spine01455_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01455Box n6Spine01455Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01458_ok n6Chunk01459_ok

def n6Spine01456Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01456Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Spine01455Tree n6Chunk01460Tree
theorem n6Spine01456_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01456Box n6Spine01456Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01455_ok n6Chunk01460_ok

def n6Spine01457Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01457Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01461Tree n6Chunk01462Tree
theorem n6Spine01457_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01457Box n6Spine01457Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01461_ok n6Chunk01462_ok

def n6Spine01458Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01458Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine01456Tree n6Spine01457Tree
theorem n6Spine01458_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01458Box n6Spine01458Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01456_ok n6Spine01457_ok

def n6Spine01459Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01459Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Chunk01463Tree n6Chunk01464Tree
theorem n6Spine01459_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01459Box n6Spine01459Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01463_ok n6Chunk01464_ok

def n6Spine01460Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01460Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Spine01459Tree n6Chunk01465Tree
theorem n6Spine01460_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01460Box n6Spine01460Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01459_ok n6Chunk01465_ok

def n6Spine01461Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨19, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01461Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Chunk01466Tree n6Chunk01467Tree
theorem n6Spine01461_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01461Box n6Spine01461Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01466_ok n6Chunk01467_ok

def n6Spine01462Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01462Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Spine01461Tree n6Chunk01468Tree
theorem n6Spine01462_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01462Box n6Spine01462Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01461_ok n6Chunk01468_ok

def n6Spine01463Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01463Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine01460Tree n6Spine01462Tree
theorem n6Spine01463_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01463Box n6Spine01463Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01460_ok n6Spine01462_ok

def n6Spine01464Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01464Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01458Tree n6Spine01463Tree
theorem n6Spine01464_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01464Box n6Spine01464Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01458_ok n6Spine01463_ok

def n6Spine01465Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01465Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine01464Tree n6Chunk01469Tree
theorem n6Spine01465_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01465Box n6Spine01465Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01464_ok n6Chunk01469_ok

def n6Spine01466Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine01466Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01470Tree n6Chunk01471Tree
theorem n6Spine01466_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01466Box n6Spine01466Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01470_ok n6Chunk01471_ok

def n6Spine01467Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine01467Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01472Tree n6Chunk01473Tree
theorem n6Spine01467_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01467Box n6Spine01467Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01472_ok n6Chunk01473_ok

def n6Spine01468Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine01468Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine01466Tree n6Spine01467Tree
theorem n6Spine01468_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01468Box n6Spine01468Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01466_ok n6Spine01467_ok

def n6Spine01469Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine01469Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01474Tree n6Chunk01475Tree
theorem n6Spine01469_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01469Box n6Spine01469Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01474_ok n6Chunk01475_ok

def n6Spine01470Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine01470Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01476Tree n6Chunk01477Tree
theorem n6Spine01470_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01470Box n6Spine01470Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01476_ok n6Chunk01477_ok

def n6Spine01471Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine01471Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine01469Tree n6Spine01470Tree
theorem n6Spine01471_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01471Box n6Spine01471Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01469_ok n6Spine01470_ok

def n6Spine01472Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine01472Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01468Tree n6Spine01471Tree
theorem n6Spine01472_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01472Box n6Spine01472Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01468_ok n6Spine01471_ok

def n6Spine01473Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine01473Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine01472Tree n6Chunk01478Tree
theorem n6Spine01473_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01473Box n6Spine01473Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01472_ok n6Chunk01478_ok

def n6Spine01474Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01474Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine01465Tree n6Spine01473Tree
theorem n6Spine01474_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01474Box n6Spine01474Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01465_ok n6Spine01473_ok

def n6Spine01475Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01475Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine01474Tree n6Chunk01479Tree
theorem n6Spine01475_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01475Box n6Spine01475Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01474_ok n6Chunk01479_ok

def n6Spine01476Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01476Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine01475Tree n6Chunk01480Tree
theorem n6Spine01476_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01476Box n6Spine01476Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01475_ok n6Chunk01480_ok

def n6Spine01477Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01477Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01481Tree n6Chunk01482Tree
theorem n6Spine01477_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01477Box n6Spine01477Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01481_ok n6Chunk01482_ok

def n6Spine01478Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01478Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine01477Tree n6Chunk01483Tree
theorem n6Spine01478_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01478Box n6Spine01478Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01477_ok n6Chunk01483_ok

def n6Spine01479Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01479Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩ n6Chunk01484Tree n6Chunk01485Tree
theorem n6Spine01479_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01479Box n6Spine01479Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01484_ok n6Chunk01485_ok

def n6Spine01480Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01480Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine01479Tree n6Chunk01486Tree
theorem n6Spine01480_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01480Box n6Spine01480Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01479_ok n6Chunk01486_ok

def n6Spine01481Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01481Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01478Tree n6Spine01480Tree
theorem n6Spine01481_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01481Box n6Spine01481Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01478_ok n6Spine01480_ok

def n6Spine01482Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01482Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine01481Tree n6Chunk01487Tree
theorem n6Spine01482_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01482Box n6Spine01482Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01481_ok n6Chunk01487_ok

def n6Spine01483Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine01483Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Chunk01488Tree n6Chunk01489Tree
theorem n6Spine01483_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01483Box n6Spine01483Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01488_ok n6Chunk01489_ok

def n6Spine01484Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine01484Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine01482Tree n6Spine01483Tree
theorem n6Spine01484_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01484Box n6Spine01484Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01482_ok n6Spine01483_ok

def n6Spine01485Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine01485Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine01484Tree n6Chunk01490Tree
theorem n6Spine01485_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01485Box n6Spine01485Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01484_ok n6Chunk01490_ok

def n6Spine01486Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine01486Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Chunk01491Tree n6Chunk01492Tree
theorem n6Spine01486_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01486Box n6Spine01486Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01491_ok n6Chunk01492_ok

def n6Spine01487Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine01487Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine01485Tree n6Spine01486Tree
theorem n6Spine01487_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01487Box n6Spine01487Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01485_ok n6Spine01486_ok

def n6Spine01488Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine01488Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine01487Tree n6Chunk01493Tree
theorem n6Spine01488_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01488Box n6Spine01488Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01487_ok n6Chunk01493_ok

def n6Spine01489Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine01489Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine01476Tree n6Spine01488Tree
theorem n6Spine01489_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01489Box n6Spine01489Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01476_ok n6Spine01488_ok

def n6Spine01490Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n6Spine01490Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Chunk01494Tree n6Chunk01495Tree
theorem n6Spine01490_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01490Box n6Spine01490Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01494_ok n6Chunk01495_ok

def n6Spine01491Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01491Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Chunk01496Tree n6Chunk01497Tree
theorem n6Spine01491_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01491Box n6Spine01491Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01496_ok n6Chunk01497_ok

def n6Spine01492Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine01492Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine01491Tree n6Chunk01498Tree
theorem n6Spine01492_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01492Box n6Spine01492Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01491_ok n6Chunk01498_ok

def n6Spine01493Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine01493Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n6Spine01490Tree n6Spine01492Tree
theorem n6Spine01493_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01493Box n6Spine01493Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01490_ok n6Spine01492_ok

def n6Spine01494Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine01494Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine01493Tree n6Chunk01499Tree
theorem n6Spine01494_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01494Box n6Spine01494Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01493_ok n6Chunk01499_ok

def n6Spine01495Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01495Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Chunk01500Tree n6Chunk01501Tree
theorem n6Spine01495_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01495Box n6Spine01495Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01500_ok n6Chunk01501_ok

def n6Spine01496Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine01496Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine01495Tree n6Chunk01502Tree
theorem n6Spine01496_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01496Box n6Spine01496Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01495_ok n6Chunk01502_ok

def n6Spine01497Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine01497Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine01494Tree n6Spine01496Tree
theorem n6Spine01497_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01497Box n6Spine01497Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01494_ok n6Spine01496_ok

def n6Spine01498Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine01498Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine01497Tree n6Chunk01503Tree
theorem n6Spine01498_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01498Box n6Spine01498Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01497_ok n6Chunk01503_ok

def n6Spine01499Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine01499Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine01489Tree n6Spine01498Tree
theorem n6Spine01499_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01499Box n6Spine01499Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01489_ok n6Spine01498_ok

def n6Spine01502Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine01502Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Chunk01506Tree n6Chunk01507Tree
theorem n6Spine01502_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01502Box n6Spine01502Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01506_ok n6Chunk01507_ok

def n6Spine01503Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine01503Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Chunk01505Tree n6Spine01502Tree
theorem n6Spine01503_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01503Box n6Spine01503Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01505_ok n6Spine01502_ok

def n6Spine01504Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine01504Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n6Spine01503Tree n6Chunk01508Tree
theorem n6Spine01504_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01504Box n6Spine01504Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01503_ok n6Chunk01508_ok

def n6Spine01505Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine01505Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine01504Tree n6Chunk01509Tree
theorem n6Spine01505_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01505Box n6Spine01505Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01504_ok n6Chunk01509_ok

def n6Spine01506Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine01506Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine01505Tree n6Chunk01510Tree
theorem n6Spine01506_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01506Box n6Spine01506Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01505_ok n6Chunk01510_ok

def n6Spine01508Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩
def n6Spine01508Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩ n6Chunk01512Tree n6Chunk01513Tree
theorem n6Spine01508_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01508Box n6Spine01508Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01512_ok n6Chunk01513_ok

def n6Spine01509Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01509Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01511Tree n6Spine01508Tree
theorem n6Spine01509_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01509Box n6Spine01509Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01511_ok n6Spine01508_ok

def n6Spine01510Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01510Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩ n6Chunk01514Tree n6Chunk01515Tree
theorem n6Spine01510_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01510Box n6Spine01510Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01514_ok n6Chunk01515_ok

def n6Spine01511Box : CellBox5To9 :=
  ⟨⟨4682663, 11982720⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01511Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩ n6Chunk01516Tree n6Chunk01517Tree
theorem n6Spine01511_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01511Box n6Spine01511Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01516_ok n6Chunk01517_ok

def n6Spine01512Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01512Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩ n6Spine01510Tree n6Spine01511Tree
theorem n6Spine01512_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01512Box n6Spine01512Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01510_ok n6Spine01511_ok

def n6Spine01513Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩
def n6Spine01513Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩ n6Chunk01518Tree n6Chunk01519Tree
theorem n6Spine01513_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01513Box n6Spine01513Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01518_ok n6Chunk01519_ok

def n6Spine01514Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01514Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Spine01512Tree n6Spine01513Tree
theorem n6Spine01514_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01514Box n6Spine01514Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01512_ok n6Spine01513_ok

def n6Spine01515Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01515Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Spine01509Tree n6Spine01514Tree
theorem n6Spine01515_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01515Box n6Spine01515Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01509_ok n6Spine01514_ok

def n6Spine01516Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩
def n6Spine01516Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩ n6Chunk01521Tree n6Chunk01522Tree
theorem n6Spine01516_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01516Box n6Spine01516Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01521_ok n6Chunk01522_ok

def n6Spine01517Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01517Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01520Tree n6Spine01516Tree
theorem n6Spine01517_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01517Box n6Spine01517Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01520_ok n6Spine01516_ok

def n6Spine01518Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨14249327, 35948160⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01518Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩ n6Chunk01523Tree n6Chunk01524Tree
theorem n6Spine01518_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01518Box n6Spine01518Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Chunk01523_ok n6Chunk01524_ok

def n6Spine01519Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01519Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩ n6Spine01518Tree n6Chunk01525Tree
theorem n6Spine01519_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01519Box n6Spine01519Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01518_ok n6Chunk01525_ok

def n6Spine01520Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01520Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Spine01519Tree n6Chunk01526Tree
theorem n6Spine01520_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01520Box n6Spine01520Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01519_ok n6Chunk01526_ok

def n6Spine01521Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01521Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Spine01517Tree n6Spine01520Tree
theorem n6Spine01521_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01521Box n6Spine01521Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01517_ok n6Spine01520_ok

def n6Spine01522Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01522Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine01515Tree n6Spine01521Tree
theorem n6Spine01522_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01522Box n6Spine01522Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01515_ok n6Spine01521_ok

def n6Spine01523Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩
def n6Spine01523Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩ n6Chunk01527Tree n6Chunk01528Tree
theorem n6Spine01523_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01523Box n6Spine01523Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01527_ok n6Chunk01528_ok

def n6Spine01524Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01524Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Spine01523Tree n6Chunk01529Tree
theorem n6Spine01524_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01524Box n6Spine01524Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01523_ok n6Chunk01529_ok

def n6Spine01525Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01525Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01530Tree n6Chunk01531Tree
theorem n6Spine01525_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01525Box n6Spine01525Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01530_ok n6Chunk01531_ok

def n6Spine01526Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01526Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Spine01524Tree n6Spine01525Tree
theorem n6Spine01526_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01526Box n6Spine01526Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01524_ok n6Spine01525_ok

def n6Spine01527Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01527Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01532Tree n6Chunk01533Tree
theorem n6Spine01527_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01527Box n6Spine01527Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01532_ok n6Chunk01533_ok

def n6Spine01528Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01528Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01534Tree n6Chunk01535Tree
theorem n6Spine01528_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01528Box n6Spine01528Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01534_ok n6Chunk01535_ok

def n6Spine01529Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01529Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Spine01527Tree n6Spine01528Tree
theorem n6Spine01529_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01529Box n6Spine01529Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01527_ok n6Spine01528_ok

def n6Spine01530Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01530Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine01526Tree n6Spine01529Tree
theorem n6Spine01530_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01530Box n6Spine01530Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01526_ok n6Spine01529_ok

def n6Spine01531Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01531Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine01522Tree n6Spine01530Tree
theorem n6Spine01531_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01531Box n6Spine01531Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01522_ok n6Spine01530_ok

def n6Spine01532Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01532Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩ n6Chunk01536Tree n6Chunk01537Tree
theorem n6Spine01532_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01532Box n6Spine01532Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01536_ok n6Chunk01537_ok

def n6Spine01533Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01533Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Spine01532Tree n6Chunk01538Tree
theorem n6Spine01533_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01533Box n6Spine01533Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01532_ok n6Chunk01538_ok

def n6Spine01534Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01534Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01539Tree n6Chunk01540Tree
theorem n6Spine01534_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01534Box n6Spine01534Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01539_ok n6Chunk01540_ok

def n6Spine01535Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01535Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine01533Tree n6Spine01534Tree
theorem n6Spine01535_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01535Box n6Spine01535Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01533_ok n6Spine01534_ok

def n6Spine01536Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01536Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01541Tree n6Chunk01542Tree
theorem n6Spine01536_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01536Box n6Spine01536Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01541_ok n6Chunk01542_ok

def n6Spine01537Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01537Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01543Tree n6Chunk01544Tree
theorem n6Spine01537_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01537Box n6Spine01537Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01543_ok n6Chunk01544_ok

def n6Spine01538Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01538Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine01536Tree n6Spine01537Tree
theorem n6Spine01538_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01538Box n6Spine01538Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01536_ok n6Spine01537_ok

def n6Spine01539Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01539Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine01535Tree n6Spine01538Tree
theorem n6Spine01539_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01539Box n6Spine01539Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01535_ok n6Spine01538_ok

def n6Spine01540Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01540Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01545Tree n6Chunk01546Tree
theorem n6Spine01540_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01540Box n6Spine01540Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01545_ok n6Chunk01546_ok

def n6Spine01541Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01541Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01547Tree n6Chunk01548Tree
theorem n6Spine01541_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01541Box n6Spine01541Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01547_ok n6Chunk01548_ok

def n6Spine01542Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01542Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine01540Tree n6Spine01541Tree
theorem n6Spine01542_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01542Box n6Spine01542Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01540_ok n6Spine01541_ok

def n6Spine01543Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01543Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01549Tree n6Chunk01550Tree
theorem n6Spine01543_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01543Box n6Spine01543Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01549_ok n6Chunk01550_ok

def n6Spine01544Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01544Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk01551Tree n6Chunk01552Tree
theorem n6Spine01544_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01544Box n6Spine01544Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01551_ok n6Chunk01552_ok

def n6Spine01545Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01545Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine01543Tree n6Spine01544Tree
theorem n6Spine01545_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01545Box n6Spine01545Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01543_ok n6Spine01544_ok

def n6Spine01546Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine01546Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine01542Tree n6Spine01545Tree
theorem n6Spine01546_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01546Box n6Spine01546Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Spine01542_ok n6Spine01545_ok

def n6Spine01547Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01547Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine01539Tree n6Spine01546Tree
theorem n6Spine01547_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01547Box n6Spine01547Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01539_ok n6Spine01546_ok

def n6Spine01548Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01548Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine01531Tree n6Spine01547Tree
theorem n6Spine01548_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01548Box n6Spine01548Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01531_ok n6Spine01547_ok

def n6Spine01549Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01549Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01553Tree n6Chunk01554Tree
theorem n6Spine01549_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01549Box n6Spine01549Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01553_ok n6Chunk01554_ok

def n6Spine01550Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n6Spine01550Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩ n6Chunk01555Tree n6Chunk01556Tree
theorem n6Spine01550_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01550Box n6Spine01550Tree = true :=
  n6f012_split_ax0 rfl rfl rfl rfl rfl n6Chunk01555_ok n6Chunk01556_ok

def n6Spine01551Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01551Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Spine01550Tree n6Chunk01557Tree
theorem n6Spine01551_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01551Box n6Spine01551Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Spine01550_ok n6Chunk01557_ok

def n6Spine01552Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01552Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Spine01549Tree n6Spine01551Tree
theorem n6Spine01552_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01552Box n6Spine01552Tree = true :=
  n6f012_split_ax1 rfl rfl rfl rfl rfl n6Spine01549_ok n6Spine01551_ok

def n6Spine01553Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01553Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01558Tree n6Chunk01559Tree
theorem n6Spine01553_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01553Box n6Spine01553Tree = true :=
  n6f012_split_ax2 rfl rfl rfl rfl rfl n6Chunk01558_ok n6Chunk01559_ok

end BerryEsseen
