module

public import BerryEsseen.Certificates.FiveToNineCellDefs

/-! # Whole-Cell Count Certificate Chunks for `n = 6` (Slice 035) -/

@[expose] public section

namespace BerryEsseen

private theorem n6f035_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6f035_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6f035_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n6Chunk04200Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04200Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩
    (.split 2 ⟨29, 256⟩
      (.split 1 ⟨25, 2048⟩
        (.split 0 ⟨14853341, 35948160⟩
          (.pruneTangent [])
          (.pruneTangent []))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65591, 65536⟩, ⟨0, 1⟩), ⟨118438, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨303882, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65626, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65595, 65536⟩, ⟨0, 1⟩), ⟨117801, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 14379264⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨301983, 100000⟩⟩), (some ⟨(.splitA0 ⟨49254881, 143792640⟩ .pruneDef (.splitA1 ⟨4898635, 9586176⟩ .pruneRho (.splitA0 ⟨109876273, 287585280⟩ .pruneDef (.splitA1 ⟨3499025, 6390784⟩ .pruneRho (.splitA0 ⟨231119057, 575170560⟩ .pruneDef (.splitA1 ⟨21693955, 38344704⟩ .pruneDef (.splitA0 ⟨94720925, 230068224⟩ .pruneDef .keep))))))), ⟨94720925, 230068224⟩, ⟨3788837, 8987040⟩, ⟨21693955, 38344704⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65479, 65536⟩, ⟨90, 65536⟩), (⟨0, 65536⟩, ⟨15669, 65536⟩), (⟨65595, 65536⟩, ⟨0, 65536⟩), ⟨117801, 100000⟩, (some ⟨(.splitA0 ⟨958575761, 2300682240⟩ .pruneDef (.splitA1 ⟨14695905, 25563136⟩ .pruneDef (.splitA0 ⟨1928518033, 4601364480⟩ (.splitA1 ⟨88875235, 153378816⟩ .pruneDef (.splitA0 ⟨769133911, 1840545792⟩ .pruneDef .keep)) (.splitA1 ⟨88875235, 153378816⟩ .pruneDef .keep)))), ⟨769133911, 1840545792⟩, ⟨3788837, 8987040⟩, ⟨88875235, 153378816⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))

theorem n6Chunk04200_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04200Box n6Chunk04200Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04201Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04201Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.split 2 ⟨29, 256⟩
      (.split 1 ⟨19, 2048⟩
        (.split 0 ⟨1695113, 3994240⟩
          (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65584, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65573, 65536⟩, ⟨0, 1⟩), ⟨117790, 100000⟩, (some ⟨(.splitA0 ⟨1695113, 7988480⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨1695113, 15976960⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨5085339, 31953920⟩ .pruneRho .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨5085339, 15976960⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨1695113, 6390784⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨11865791, 31953920⟩ .keep .keep))))), ⟨5085339, 31953920⟩, ⟨1695113, 3994240⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨305300, 100000⟩⟩), none⟩] (.pruneDef))
          (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65586, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65574, 65536⟩, ⟨0, 1⟩), ⟨117490, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨2299127, 7988480⟩ .pruneRho (.splitA0 ⟨7678343, 71896320⟩ .pruneRho (.splitA1 ⟨6897381, 15976960⟩ .pruneRho (.splitA0 ⟨7678343, 47930880⟩ .keep .keep)))) (.splitA1 ⟨2299127, 7988480⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨6897381, 15976960⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨6897381, 15976960⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 71896320⟩, ⟨7678343, 17974080⟩, ⟨6897381, 15976960⟩, ⟨2299127, 3994240⟩, ⟨305272, 100000⟩⟩), none⟩] (.pruneDef)))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65633, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65607, 65536⟩, ⟨0, 1⟩), ⟨117284, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 71896320⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 47930880⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 71896320⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨302622, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65640, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65612, 65536⟩, ⟨0, 1⟩), ⟨116762, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨300788, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65651, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65624, 65536⟩, ⟨0, 1⟩), ⟨118432, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨302911, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04201_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04201Box n6Chunk04201Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04202Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04202Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65633, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65601, 65536⟩, ⟨0, 1⟩), ⟨117248, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 71896320⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 47930880⟩ .pruneRho .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 47930880⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨301940, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65640, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65606, 65536⟩, ⟨0, 1⟩), ⟨116702, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨301979, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65858, 65536⟩, ⟨0, 1⟩), (⟨65214, 65536⟩, ⟨0, 1⟩), (⟨65618, 65536⟩, ⟨0, 1⟩), ⟨118362, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨304035, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04202_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04202Box n6Chunk04202Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04203Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk04203Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩
    (.split 0 ⟨498467, 1198272⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65591, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65557, 65536⟩, ⟨0, 1⟩), ⟨115079, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨299155, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65600, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65562, 65536⟩, ⟨0, 1⟩), ⟨114505, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨299278, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨498467, 1198272⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65605, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65571, 65536⟩, ⟨0, 1⟩), ⟨116697, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 4793088⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨498467, 4793088⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨301109, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65613, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65576, 65536⟩, ⟨0, 1⟩), ⟨116112, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨301171, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04203_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04203Box n6Chunk04203Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04204Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk04204Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩
    (.split 0 ⟨498467, 1198272⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65587, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65550, 65536⟩, ⟨0, 1⟩), ⟨115071, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 9586176⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨498467, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨300494, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65596, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65555, 65536⟩, ⟨0, 1⟩), ⟨114503, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨300633, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨498467, 1198272⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65565, 65536⟩, ⟨0, 1⟩), ⟨116685, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 4793088⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 3195392⟩ .pruneRho .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨498467, 3195392⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨302377, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65570, 65536⟩, ⟨0, 1⟩), ⟨116102, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 35948160⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨302455, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04204_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04204Box n6Chunk04204Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04205Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk04205Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩
    (.split 2 ⟨23, 256⟩
      (.split 0 ⟨7678343, 17974080⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65607, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65567, 65536⟩, ⟨0, 1⟩), ⟨113972, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 143792640⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 47930880⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .keep) (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨5198203, 17974080⟩, ⟨5198203, 8987040⟩, ⟨299368, 100000⟩⟩), none⟩] ((.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho .pruneDef) .pruneDef)))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65615, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65572, 65536⟩, ⟨0, 1⟩), ⟨113496, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨10295737, 35948160⟩, ⟨10295737, 17974080⟩, ⟨299542, 100000⟩⟩), none⟩] ((.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho .pruneDef) .pruneDef))))
      (.split 0 ⟨7678343, 17974080⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65620, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65581, 65536⟩, ⟨0, 1⟩), ⟨115581, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 143792640⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 47930880⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 143792640⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨301201, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65627, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65586, 65536⟩, ⟨0, 1⟩), ⟨115073, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨301314, 100000⟩⟩), none⟩] (.pruneDef))))
    (.split 2 ⟨23, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65681, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65589, 65536⟩, ⟨0, 1⟩), ⟨113230, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨5198203, 17974080⟩, ⟨5198203, 8987040⟩, ⟨294504, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho .pruneDef) (.splitA1 ⟨5198203, 11982720⟩ .pruneDef (.splitA0 ⟨648251, 1997120⟩ .pruneDef (.splitA1 ⟨36387421, 71896320⟩ .pruneDef (.splitA0 ⟨4537757, 11982720⟩ .pruneDef .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨36387421, 71896320⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30452, 65536⟩), (⟨0, 65536⟩, ⟨15591, 65536⟩), (⟨0, 65536⟩, ⟨30333, 65536⟩), ⟨113230, 100000⟩, (some ⟨(.splitA0 ⟨648251, 1597696⟩ .pruneDef (.splitA1 ⟨5198203, 9586176⟩ .pruneDef (.splitA0 ⟨20095781, 47930880⟩ .pruneDef (.splitA1 ⟨161144293, 287585280⟩ .pruneDef (.splitA0 ⟨13613271, 31953920⟩ .pruneDef .keep))))), ⟨13613271, 31953920⟩, ⟨648251, 1497840⟩, ⟨161144293, 287585280⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65709, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65618, 65536⟩, ⟨0, 1⟩), ⟨114751, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨296088, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ .pruneDef (.splitA1 ⟨36387421, 71896320⟩ .pruneDef (.splitA0 ⟨3241255, 9586176⟩ .pruneDef (.splitA1 ⟨5198203, 9586176⟩ .pruneDef (.splitA0 ⟨12316769, 31953920⟩ .pruneDef (.splitA1 ⟨161144293, 287585280⟩ .pruneDef (.splitA0 ⟨78438371, 191723520⟩ .pruneDef .keep))))))), ⟨78438371, 191723520⟩, ⟨648251, 1497840⟩, ⟨161144293, 287585280⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30454, 65536⟩), (⟨0, 65536⟩, ⟨15591, 65536⟩), (⟨0, 65536⟩, ⟨30347, 65536⟩), ⟨114751, 100000⟩, (some ⟨(.splitA0 ⟨53804833, 127815680⟩ .pruneDef (.splitA1 ⟨36387421, 63907840⟩ .pruneDef (.splitA0 ⟨65473351, 153378816⟩ .pruneDef (.splitA1 ⟨660171781, 1150341120⟩ .pruneDef .keep)))), ⟨65473351, 153378816⟩, ⟨648251, 1497840⟩, ⟨660171781, 1150341120⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04205_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04205Box n6Chunk04205Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04206Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04206Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65584, 65536⟩, ⟨0, 1⟩), ⟨118361, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨303161, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65590, 65536⟩, ⟨0, 1⟩), ⟨117754, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .pruneRho .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 14379264⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨303167, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))

theorem n6Chunk04206_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04206Box n6Chunk04206Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04207Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04207Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65579, 65536⟩, ⟨0, 1⟩), ⟨118288, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨304360, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65584, 65536⟩, ⟨0, 1⟩), ⟨117747, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨304382, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))

theorem n6Chunk04207_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04207Box n6Chunk04207Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04208Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04208Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65855, 65536⟩, ⟨0, 1⟩), (⟨65217, 65536⟩, ⟨0, 1⟩), (⟨65595, 65536⟩, ⟨0, 1⟩), ⟨117194, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 71896320⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 47930880⟩ .pruneRho .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 47930880⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨303142, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65640, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65600, 65536⟩, ⟨0, 1⟩), ⟨116693, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨303199, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65858, 65536⟩, ⟨0, 1⟩), (⟨65214, 65536⟩, ⟨0, 1⟩), (⟨65613, 65536⟩, ⟨0, 1⟩), ⟨118325, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨305188, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04208_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04208Box n6Chunk04208Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04209Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04209Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65855, 65536⟩, ⟨0, 1⟩), (⟨65217, 65536⟩, ⟨0, 1⟩), (⟨65589, 65536⟩, ⟨0, 1⟩), ⟨117186, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ .pruneRho (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 35948160⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨304375, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.split 2 ⟨29, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65858, 65536⟩, ⟨0, 1⟩), (⟨65214, 65536⟩, ⟨0, 1⟩), (⟨65594, 65536⟩, ⟨0, 1⟩), ⟨116686, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 3994240⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨304448, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65858, 65536⟩, ⟨0, 1⟩), (⟨65214, 65536⟩, ⟨0, 1⟩), (⟨65608, 65536⟩, ⟨0, 1⟩), ⟨118288, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨306370, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04209_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04209Box n6Chunk04209Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04210Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk04210Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩
    (.split 2 ⟨23, 256⟩
      (.split 0 ⟨498467, 1198272⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65535, 65536⟩, ⟨0, 1⟩), ⟨115110, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 9586176⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨498467, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨299236, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65540, 65536⟩, ⟨0, 1⟩), ⟨114548, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨299426, 100000⟩⟩), none⟩] (.pruneDef)))
      (.split 0 ⟨498467, 1198272⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65551, 65536⟩, ⟨0, 1⟩), ⟨116667, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨498467, 2396544⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨301075, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65556, 65536⟩, ⟨0, 1⟩), ⟨116113, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .pruneRho .keep)))) (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 23965440⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨301204, 100000⟩⟩), none⟩] (.pruneDef))))
    (.split 2 ⟨23, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64907, 65536⟩, ⟨0, 1⟩), (⟨65515, 65536⟩, ⟨0, 1⟩), ⟨114333, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 35948160⟩, ⟨3788837, 8987040⟩, ⟨662359, 2246760⟩, ⟨662359, 1123380⟩, ⟨295567, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64907, 65536⟩, ⟨0, 1⟩), (⟨65551, 65536⟩, ⟨0, 1⟩), ⟨115868, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .pruneRho .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 23965440⟩, ⟨3788837, 8987040⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨297098, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04210_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04210Box n6Chunk04210Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04211Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk04211Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩
    (.split 2 ⟨23, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65669, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65557, 65536⟩, ⟨0, 1⟩), ⟨113254, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨5198203, 17974080⟩, ⟨5198203, 8987040⟩, ⟨293347, 100000⟩⟩), none⟩] ((.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho .pruneDef) .pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66177, 65536⟩, ⟨0, 1⟩), (⟨64895, 65536⟩, ⟨0, 1⟩), (⟨65591, 65536⟩, ⟨0, 1⟩), ⟨114776, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨294893, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ .pruneDef (.splitA1 ⟨36387421, 71896320⟩ .pruneDef (.splitA0 ⟨3241255, 9586176⟩ .pruneDef (.splitA1 ⟨5198203, 9586176⟩ .pruneDef (.splitA0 ⟨12316769, 31953920⟩ .pruneDef (.splitA1 ⟨161144293, 287585280⟩ .pruneDef (.splitA0 ⟨78438371, 191723520⟩ .pruneDef .keep))))))), ⟨78438371, 191723520⟩, ⟨648251, 1497840⟩, ⟨161144293, 287585280⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30471, 65536⟩), (⟨0, 65536⟩, ⟨15591, 65536⟩), (⟨0, 65536⟩, ⟨30334, 65536⟩), ⟨114776, 100000⟩, (some ⟨(.splitA0 ⟨53804833, 127815680⟩ .pruneDef (.splitA1 ⟨36387421, 63907840⟩ .pruneDef (.splitA0 ⟨65473351, 153378816⟩ .pruneDef (.splitA1 ⟨660171781, 1150341120⟩ .pruneDef (.splitA0 ⟨219757089, 511262720⟩ .pruneDef .keep))))), ⟨219757089, 511262720⟩, ⟨648251, 1497840⟩, ⟨660171781, 1150341120⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))
    (.split 2 ⟨23, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66177, 65536⟩, ⟨0, 1⟩), (⟨64895, 65536⟩, ⟨0, 1⟩), (⟨65532, 65536⟩, ⟨0, 1⟩), ⟨113370, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨5198203, 17974080⟩, ⟨5198203, 8987040⟩, ⟨296110, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66177, 65536⟩, ⟨0, 1⟩), (⟨64895, 65536⟩, ⟨0, 1⟩), (⟨65569, 65536⟩, ⟨0, 1⟩), ⟨114858, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨297522, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04211_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04211Box n6Chunk04211Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04212Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04212Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨29, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65574, 65536⟩, ⟨0, 1⟩), ⟨118250, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨305591, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65577, 65536⟩, ⟨0, 1⟩), ⟨118216, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨299686, 100000⟩⟩), (some ⟨(.splitA0 ⟨2492335, 6390784⟩ .pruneRho (.splitA1 ⟨4636513, 8987040⟩ .pruneRho (.splitA0 ⟨15452477, 38344704⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneRho (.splitA0 ⟨10467807, 25563136⟩ .pruneDef (.splitA1 ⟨20533129, 35948160⟩ .pruneRho .keep)))))), ⟨10467807, 25563136⟩, ⟨498467, 1198272⟩, ⟨20533129, 35948160⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65522, 65536⟩, ⟨78, 65536⟩), (⟨0, 65536⟩, ⟨15670, 65536⟩), (⟨65577, 65536⟩, ⟨0, 65536⟩), ⟨118216, 100000⟩, (some ⟨(.splitA0 ⟨63305309, 153378816⟩ (.splitA1 ⟨4636513, 7988480⟩ .pruneRho (.splitA0 ⟨126112151, 306757632⟩ (.splitA1 ⟨84119593, 143792640⟩ .pruneDef (.splitA0 ⟨251725835, 613515264⟩ .keep .keep)) (.splitA1 ⟨84119593, 143792640⟩ .pruneDef (.splitA0 ⟨84240923, 204505088⟩ .keep .keep)))) (.splitA1 ⟨4636513, 7988480⟩ .pruneRho (.splitA0 ⟨42369695, 102252544⟩ (.splitA1 ⟨84119593, 143792640⟩ .pruneDef (.splitA0 ⟨253719703, 613515264⟩ .keep .keep)) (.splitA1 ⟨84119593, 143792640⟩ .pruneDef (.splitA0 ⟨254716637, 613515264⟩ .keep .keep))))), ⟨10467807, 25563136⟩, ⟨498467, 1198272⟩, ⟨84119593, 143792640⟩, ⟨662359, 1123380⟩, ⟨299686, 100000⟩⟩), (some ⟨(.splitA0 ⟨63305309, 153378816⟩ .pruneDef (.splitA1 ⟨11260103, 19172352⟩ .pruneDef (.splitA0 ⟨42369695, 102252544⟩ .pruneDef (.splitA1 ⟨338465449, 575170560⟩ .pruneDef (.splitA0 ⟨254716637, 613515264⟩ .pruneDef (.splitA1 ⟨225864419, 383447040⟩ .pruneDef .keep)))))), ⟨254716637, 613515264⟩, ⟨498467, 1198272⟩, ⟨225864419, 383447040⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65522, 65536⟩, ⟨78, 65536⟩), (⟨0, 65536⟩, ⟨15670, 65536⟩), (⟨65577, 65536⟩, ⟨0, 65536⟩), ⟨118216, 100000⟩, (some ⟨(.splitA0 ⟨169977247, 409010176⟩ (.splitA1 ⟨1355848873, 2300682240⟩ .pruneDef (.splitA0 ⟨1019365015, 2454061056⟩ (.splitA1 ⟨60274669, 102252544⟩ .pruneDef (.splitA0 ⟨679410521, 1636040704⟩ .keep .keep)) (.splitA1 ⟨60274669, 102252544⟩ (.splitA0 ⟨2039228497, 4908122112⟩ .keep .keep) (.splitA0 ⟨2039228497, 4908122112⟩ .keep .keep)))) (.splitA1 ⟨1355848873, 2300682240⟩ (.splitA0 ⟨1020361949, 2454061056⟩ (.splitA1 ⟨2711035387, 4601364480⟩ .pruneDef (.splitA0 ⟨2040225431, 4908122112⟩ .keep .keep)) (.splitA1 ⟨2711035387, 4601364480⟩ (.splitA0 ⟨680407455, 1636040704⟩ .keep .keep) (.splitA0 ⟨680407455, 1636040704⟩ .keep .keep))) (.splitA0 ⟨1020361949, 2454061056⟩ (.splitA1 ⟨60274669, 102252544⟩ (.splitA0 ⟨2040225431, 4908122112⟩ .keep .keep) (.splitA0 ⟨2040225431, 4908122112⟩ .keep .keep)) (.splitA1 ⟨60274669, 102252544⟩ (.splitA0 ⟨680407455, 1636040704⟩ .keep .keep) (.splitA0 ⟨680407455, 1636040704⟩ .keep .keep))))), ⟨254716637, 613515264⟩, ⟨498467, 1198272⟩, ⟨225864419, 383447040⟩, ⟨662359, 1123380⟩, ⟨299686, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨29, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65579, 65536⟩, ⟨0, 1⟩), ⟨117701, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨305629, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65582, 65536⟩, ⟨0, 1⟩), ⟨117644, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨299674, 100000⟩⟩), (some ⟨(.splitA0 ⟨26521859, 71896320⟩ .pruneDef (.splitA1 ⟨4898635, 9586176⟩ .pruneRho (.splitA0 ⟨3788837, 9586176⟩ .pruneDef (.splitA1 ⟨3499025, 6390784⟩ .pruneRho (.splitA0 ⟨117453947, 287585280⟩ .pruneDef (.splitA1 ⟨21693955, 38344704⟩ .pruneDef (.splitA0 ⟨26521859, 63907840⟩ .pruneDef .keep))))))), ⟨26521859, 63907840⟩, ⟨3788837, 8987040⟩, ⟨21693955, 38344704⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65529, 65536⟩, ⟨77, 65536⟩), (⟨0, 65536⟩, ⟨15669, 65536⟩), (⟨65582, 65536⟩, ⟨0, 65536⟩), ⟨117644, 100000⟩, (some ⟨(.splitA0 ⟨481182299, 1150341120⟩ .pruneDef (.splitA1 ⟨14695905, 25563136⟩ .pruneDef (.splitA0 ⟨64410229, 153378816⟩ .pruneDef (.splitA1 ⟨88875235, 153378816⟩ .pruneDef (.splitA0 ⟨1936095707, 4601364480⟩ .pruneDef .keep))))), ⟨1936095707, 4601364480⟩, ⟨3788837, 8987040⟩, ⟨88875235, 153378816⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04212_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04212Box n6Chunk04212Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04213Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04213Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65567, 65536⟩, ⟨0, 1⟩), ⟨118179, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨298518, 100000⟩⟩), (some ⟨(.splitA0 ⟨2492335, 6390784⟩ .pruneRho (.splitA1 ⟨4636513, 8987040⟩ .pruneRho (.splitA0 ⟨15452477, 38344704⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneRho (.splitA0 ⟨10467807, 25563136⟩ .pruneDef (.splitA1 ⟨20533129, 35948160⟩ .pruneRho (.splitA0 ⟨63305309, 153378816⟩ .pruneDef .keep))))))), ⟨63305309, 153378816⟩, ⟨498467, 1198272⟩, ⟨20533129, 35948160⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65554, 65536⟩, ⟨71, 65536⟩), (⟨0, 65536⟩, ⟨15670, 65536⟩), (⟨65567, 65536⟩, ⟨0, 65536⟩), ⟨118179, 100000⟩, (some ⟨(.splitA0 ⟨42369695, 102252544⟩ .pruneDef (.splitA1 ⟨4636513, 7988480⟩ .pruneRho (.splitA0 ⟨254716637, 613515264⟩ .pruneDef (.splitA1 ⟨84119593, 143792640⟩ .pruneDef .keep)))), ⟨254716637, 613515264⟩, ⟨498467, 1198272⟩, ⟨84119593, 143792640⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65572, 65536⟩, ⟨0, 1⟩), ⟨117614, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨298552, 100000⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk04213_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04213Box n6Chunk04213Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04214Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04214Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.split 1 ⟨23, 1024⟩
      (.split 2 ⟨29, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65855, 65536⟩, ⟨0, 1⟩), (⟨65217, 65536⟩, ⟨0, 1⟩), (⟨65584, 65536⟩, ⟨0, 1⟩), ⟨117181, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ .pruneRho (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 28758528⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨305637, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65630, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65586, 65536⟩, ⟨0, 1⟩), ⟨117132, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ .pruneRho (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 28758528⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨299633, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨23, 1024⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65639, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65595, 65536⟩, ⟨0, 1⟩), ⟨116634, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep)))) (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 3994240⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨298356, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65638, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65591, 65536⟩, ⟨0, 1⟩), ⟨116637, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2995680⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨299667, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04214_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04214Box n6Chunk04214Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04215Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04215Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65855, 65536⟩, ⟨0, 1⟩), (⟨65217, 65536⟩, ⟨0, 1⟩), (⟨65576, 65536⟩, ⟨0, 1⟩), ⟨117133, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ .pruneRho (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨7678343, 28758528⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨7678343, 28758528⟩, ⟨7678343, 17974080⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨298557, 100000⟩⟩), none⟩] (.pruneDef))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65636, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65580, 65536⟩, ⟨0, 1⟩), ⟨116686, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨10295737, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨10295737, 23965440⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2995680⟩, ⟨648251, 1497840⟩, ⟨10295737, 23965440⟩, ⟨10295737, 17974080⟩, ⟨298636, 100000⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk04215_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04215Box n6Chunk04215Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04216Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk04216Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65798, 65536⟩, ⟨0, 1⟩), (⟨65759, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105372, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨126821, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 2246760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65894, 65536⟩, ⟨0, 65536⟩), (⟨65876, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107212, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .keep) (.splitA0 ⟨3788837, 31953920⟩ .keep .keep))) (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 19172352⟩ .keep .keep) (.splitA0 ⟨3788837, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26521859, 95861760⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 2995680⟩, ⟨152546, 100000⟩⟩), (some ⟨(.splitA0 ⟨11366511, 63907840⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨41677207, 383447040⟩ (.splitA1 ⟨662359, 3994240⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨18944185, 76689408⟩ (.splitA1 ⟨662359, 11982720⟩ .keep .pruneDef) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨71987903, 255631360⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨71987903, 255631360⟩, ⟨0, 1⟩, ⟨662359, 3994240⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65932, 65536⟩, ⟨0, 65536⟩), (⟨65926, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107799, 100000⟩, (some ⟨(.splitA0 ⟨49254881, 306757632⟩ (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨102298599, 1022525440⟩ (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨428138581, 6135152640⟩ .keep .keep) (.splitA0 ⟨428138581, 6135152640⟩ .keep .keep)) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨799444607, 6135152640⟩ .keep .keep) (.splitA0 ⟨799444607, 6135152640⟩ .keep .keep))) (.splitA0 ⟨102298599, 1022525440⟩ (.splitA1 ⟨1987077, 15976960⟩ (.splitA0 ⟨428138581, 6135152640⟩ .keep .keep) (.splitA0 ⟨428138581, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 15976960⟩ (.splitA0 ⟨799444607, 6135152640⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨678201823, 3067576320⟩ (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨390250211, 2045050880⟩ .keep .keep) (.splitA0 ⟨390250211, 2045050880⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨1542056659, 6135152640⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨71987903, 255631360⟩, ⟨0, 1⟩, ⟨662359, 3994240⟩, ⟨156651, 100000⟩⟩), (some ⟨(.splitA0 ⟨49254881, 306757632⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨102298599, 1022525440⟩ (.splitA1 ⟨1987077, 15976960⟩ .keep (.splitA0 ⟨428138581, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 15976960⟩ (.splitA0 ⟨799444607, 6135152640⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨678201823, 3067576320⟩ (.splitA1 ⟨662359, 15976960⟩ .keep (.splitA0 ⟨390250211, 2045050880⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 15976960⟩ .keep .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨71987903, 255631360⟩, ⟨0, 1⟩, ⟨662359, 3994240⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65932, 65536⟩, ⟨0, 65536⟩) ⟨107799, 100000⟩ 1692578946386434234957545862155127516946355656132875470855239476867442319600286936229241803479372211824174503142804450924485411593134050627337424718899505819443514508154959228932348684667025441645792382605408097005466055936034877597290154440073955029736495326326009281499881919837501936912004364305601267063894910259761853714218529162964586224879603730688302218253991454902291451993336241950877487918970222582778489979885104061027147313957333735393769171441574028658103340200189323608426044624705153437185204192841051295218874508280988837833102138086944200864303971320360035217239137093824919842550332841274257133663895912183688454138764566847546132933878330626850005090814910594948513932111634072754749957070023038286825804350999038328976503239272624880922747924214896)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65808, 65536⟩, ⟨0, 1⟩), (⟨65774, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105935, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨175550, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨41677207, 287585280⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨18944185, 57517056⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨162919991, 575170560⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨3788837, 71896320⟩, ⟨3788837, 15976960⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66028, 65536⟩, ⟨0, 65536⟩), (⟨66021, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109854, 100000⟩, (some ⟨(.splitA0 ⟨41677207, 287585280⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 38344704⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨87143251, 1150341120⟩ .keep .keep) (.splitA0 ⟨87143251, 1150341120⟩ .keep .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨140186969, 1150341120⟩ .keep .keep) (.splitA0 ⟨140186969, 1150341120⟩ .keep .keep))) (.splitA0 ⟨3788837, 38344704⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨87143251, 1150341120⟩ .keep .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨109876273, 575170560⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨64410229, 383447040⟩ .keep .keep) (.splitA0 ⟨64410229, 383447040⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨49254881, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨49254881, 230068224⟩, ⟨0, 1⟩, ⟨662359, 5991360⟩, ⟨188931, 100000⟩⟩), (some ⟨(.splitA0 ⟨34099533, 255631360⟩ (.splitA1 ⟨662359, 11982720⟩ .keep (.splitA0 ⟨428138581, 4601364480⟩ (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨208386035, 1840545792⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨799444607, 4601364480⟩ (.splitA1 ⟨662359, 23965440⟩ .keep (.splitA0 ⟨1413236201, 9202728960⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨594847409, 3067576320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨594847409, 3067576320⟩, ⟨0, 1⟩, ⟨662359, 7988480⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66120, 65536⟩, ⟨0, 65536⟩), (⟨66118, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111057, 100000⟩, (some ⟨(.splitA0 ⟨2269513363, 18405457920⟩ (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨71987903, 818020352⟩ (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨5179340179, 73621831680⟩ .keep .keep) (.splitA0 ⟨5179340179, 73621831680⟩ .keep .keep)) (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨7778482361, 73621831680⟩ .keep .keep) (.splitA0 ⟨7778482361, 73621831680⟩ .keep .keep))) (.splitA0 ⟨71987903, 818020352⟩ (.splitA1 ⟨1987077, 31953920⟩ (.splitA0 ⟨5179340179, 73621831680⟩ .keep .keep) (.splitA0 ⟨5179340179, 73621831680⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 31953920⟩ (.splitA0 ⟨7778482361, 73621831680⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨5838597817, 36810915840⟩ (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨3459208181, 24540610560⟩ .keep .keep) (.splitA0 ⟨3459208181, 24540610560⟩ .keep .keep)) (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨2595353345, 14724366336⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨5838597817, 36810915840⟩ .pruneDef .pruneDef))), ⟨3788837, 71896320⟩, ⟨594847409, 3067576320⟩, ⟨0, 1⟩, ⟨662359, 7988480⟩, ⟨192167, 100000⟩⟩), (some ⟨(.splitA0 ⟨2269513363, 18405457920⟩ (.splitA1 ⟨662359, 15976960⟩ .keep (.splitA0 ⟨71987903, 818020352⟩ (.splitA1 ⟨1987077, 31953920⟩ .keep (.splitA0 ⟨5179340179, 73621831680⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 31953920⟩ (.splitA0 ⟨7778482361, 73621831680⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨5838597817, 36810915840⟩ (.splitA1 ⟨662359, 31953920⟩ .keep (.splitA0 ⟨3459208181, 24540610560⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 31953920⟩ .keep .pruneDef)) (.splitA0 ⟨5838597817, 36810915840⟩ .pruneDef .pruneDef))), ⟨3788837, 71896320⟩, ⟨594847409, 3067576320⟩, ⟨0, 1⟩, ⟨662359, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66120, 65536⟩, ⟨0, 65536⟩) ⟨111057, 100000⟩ 120390229192789778128200242463664007340332084607982372862841214020223543021141088635584917811560772911360072773920398889920610109727801311163871297278187056031735964779810021514323194095104748787314183026473040031767845687407368708360468061949790718749479172427432015798437760857657340137238510580264462521025967099629627624661675687319638846452155080542611582855761370363063726635927817528026742143387556532600745689893686638512138186967534292394787934159119773969279467004560779936851889355760312252723406045522460838409610728737652884945169380247488486331365447499701217395107655443787252168267515590702192)

theorem n6Chunk04216_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04216Box n6Chunk04216Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04217Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk04217Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65802, 65536⟩, ⟨0, 1⟩), (⟨65735, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105620, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨127312, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨662359, 2246760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65831, 65536⟩, ⟨0, 65536⟩), (⟨65807, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨106590, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26521859, 575170560⟩ .pruneRho .keep) (.splitA0 ⟨26521859, 575170560⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .keep) (.splitA0 ⟨26521859, 191723520⟩ .keep .keep))) (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨26521859, 575170560⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26521859, 115034112⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨26521859, 575170560⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨662359, 2995680⟩, ⟨154260, 100000⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨26521859, 230068224⟩ .keep (.splitA1 ⟨662359, 11982720⟩ .keep (.splitA0 ⟨344784167, 2300682240⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨610002757, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨769133911, 4601364480⟩ .keep .pruneDef) .pruneDef)))) (.splitA0 ⟨26521859, 230068224⟩ (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨662359, 4793088⟩ .keep (.splitA0 ⟨291740449, 4601364480⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 4793088⟩ (.splitA0 ⟨450871603, 4601364480⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨291740449, 1150341120⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨503915321, 2300682240⟩ .keep (.splitA1 ⟨662359, 23965440⟩ .keep (.splitA0 ⟨1087396219, 4601364480⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨132609295, 460136448⟩ (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨1246527373, 4601364480⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)) .pruneDef)), ⟨26521859, 575170560⟩, ⟨1246527373, 4601364480⟩, ⟨0, 1⟩, ⟨662359, 4793088⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65930, 65536⟩, ⟨0, 65536⟩), (⟨65927, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108409, 100000⟩, (some ⟨(.splitA0 ⟨291740449, 1840545792⟩ (.splitA1 ⟨662359, 9586176⟩ (.splitA0 ⟨1883051989, 18405457920⟩ (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨2731751477, 36810915840⟩ .keep .keep) (.splitA0 ⟨2731751477, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨4800456479, 36810915840⟩ .keep .keep) (.splitA0 ⟨4800456479, 36810915840⟩ .keep .keep))) (.splitA0 ⟨1883051989, 18405457920⟩ (.splitA1 ⟨662359, 6390784⟩ (.splitA0 ⟨2731751477, 36810915840⟩ .keep .keep) (.splitA0 ⟨2731751477, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 6390784⟩ (.splitA0 ⟨4800456479, 36810915840⟩ .keep .keep) (.splitA0 ⟨4800456479, 36810915840⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨662359, 9586176⟩ (.splitA0 ⟨3951756991, 18405457920⟩ (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨6869161481, 36810915840⟩ .keep .keep) (.splitA0 ⟨6869161481, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨8937866483, 36810915840⟩ .keep .keep) (.splitA0 ⟨8937866483, 36810915840⟩ .pruneDef .pruneDef))) (.splitA0 ⟨3951756991, 18405457920⟩ .pruneDef .pruneDef))), ⟨26521859, 575170560⟩, ⟨1246527373, 4601364480⟩, ⟨0, 1⟩, ⟨662359, 4793088⟩, ⟨161217, 100000⟩⟩), (some ⟨(.splitA0 ⟨291740449, 1840545792⟩ (.splitA1 ⟨662359, 9586176⟩ .keep (.splitA0 ⟨1883051989, 18405457920⟩ .keep (.splitA1 ⟨662359, 6390784⟩ .keep .pruneDef))) (.splitA1 ⟨662359, 9586176⟩ (.splitA0 ⟨3951756991, 18405457920⟩ .keep (.splitA1 ⟨662359, 19172352⟩ .keep .pruneDef)) (.splitA0 ⟨3951756991, 18405457920⟩ .pruneDef .pruneDef))), ⟨26521859, 575170560⟩, ⟨1246527373, 4601364480⟩, ⟨0, 1⟩, ⟨662359, 4793088⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65930, 65536⟩, ⟨0, 65536⟩) ⟨108409, 100000⟩ 1895472397944931820621671649882586474163349658158398896564412190663873045195871621157389436921276948787167718603927858357117052428075738898940687876067296172215559811784368054873519850403802449824149628839472473133929432573026190371511891832459262335770435729154519741117209283574817066575535258947093458320222799685397964993910703716616966922093767945909501600420882211488537830210033659752023515543441486470105920464555748867017705456738356405390942466129039498168717769488458052253019898045031930823579692324896267909166562651126507765936820611594785026136573350944180519063629545188163331257115957411701936739382025981164662258164340739150759111989494315813034699293917644286624767334243930798260943082542891103136257019818385612410794640036973398023975868345882195556873106755572073090172338990999473251892664080594803881914834760374683683774063685301239312121427056

theorem n6Chunk04217_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04217Box n6Chunk04217Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04218Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04218Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨64677, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104625, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨122333, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65881, 65536⟩, ⟨0, 65536⟩), (⟨65853, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨106467, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep) (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .keep) (.splitA0 ⟨1944753, 15976960⟩ .keep .keep))) (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 3195392⟩ .keep .keep) (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨4537757, 15976960⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨5198203, 23965440⟩, ⟨149030, 100000⟩⟩), (some ⟨(.splitA0 ⟨5834259, 31953920⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep (.splitA0 ⟨7130761, 63907840⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨3241255, 12781568⟩ (.splitA1 ⟨5198203, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨36950307, 127815680⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨36950307, 127815680⟩, ⟨0, 1⟩, ⟨5198203, 31953920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65914, 65536⟩, ⟨0, 65536⟩), (⟨65906, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107006, 100000⟩, (some ⟨(.splitA0 ⟨8427263, 51126272⟩ (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨52508331, 511262720⟩ (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨73252363, 1022525440⟩ .keep .keep) (.splitA0 ⟨73252363, 1022525440⟩ .keep .keep)) (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨136780961, 1022525440⟩ .keep .keep) (.splitA0 ⟨136780961, 1022525440⟩ .keep .keep))) (.splitA0 ⟨52508331, 511262720⟩ (.splitA1 ⟨15594609, 127815680⟩ (.splitA0 ⟨73252363, 1022525440⟩ .keep .keep) (.splitA0 ⟨73252363, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 127815680⟩ (.splitA0 ⟨136780961, 1022525440⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨116036929, 511262720⟩ (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨200309559, 1022525440⟩ .keep .keep) (.splitA0 ⟨200309559, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨263838157, 1022525440⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨36950307, 127815680⟩, ⟨0, 1⟩, ⟨5198203, 31953920⟩, ⟨152895, 100000⟩⟩), (some ⟨(.splitA0 ⟨8427263, 51126272⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨52508331, 511262720⟩ (.splitA1 ⟨15594609, 127815680⟩ .keep (.splitA0 ⟨73252363, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 127815680⟩ (.splitA0 ⟨136780961, 1022525440⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨116036929, 511262720⟩ (.splitA1 ⟨5198203, 127815680⟩ .keep (.splitA0 ⟨200309559, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨36950307, 127815680⟩, ⟨0, 1⟩, ⟨5198203, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65914, 65536⟩, ⟨0, 65536⟩) ⟨107006, 100000⟩ 589777684558770223053141881599108736232974438585913489623109745089758928525914048316653551818390282338105085951431197980798411343230604574139816964246736121342984455755655220839983014242683980193896496862743980214114817652635296794011501639761225266847168284364759813867015318166716290689350233397893992175203609112890612287122729833652027269924765058835589431814113370593285366307300974759686590640143707660439708716082817667791107342976217237588443594207700396139244275240601617793165994652949946440901938374974699307837815830953276640731162553347950840664079269096800432676676933155305730840378464281838844934464486090717224821076501051978755223698315720398378298594407368797427515521785962948412902401664606941211621878843590006157796281166356667917347142917342677652104104535154395616115632369567664534640

theorem n6Chunk04218_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04218Box n6Chunk04218Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04219Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04219Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66092, 65536⟩, ⟨0, 1⟩), (⟨65985, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105492, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨186268, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨27874793, 95861760⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 11982720⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66525, 65536⟩, ⟨0, 65536⟩), (⟨66506, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110090, 100000⟩, (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .keep) (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨23985287, 191723520⟩ .keep .keep) (.splitA0 ⟨23985287, 191723520⟩ .keep .keep))) (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨18799279, 95861760⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨11020267, 63907840⟩ .keep .keep) (.splitA0 ⟨11020267, 63907840⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨8427263, 38344704⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨14909773, 191723520⟩, ⟨8427263, 38344704⟩, ⟨0, 1⟩, ⟨662359, 8987040⟩, ⟨209417, 100000⟩⟩), (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨43432817, 383447040⟩ .keep (.splitA1 ⟨662359, 35948160⟩ .keep (.splitA0 ⟨20095781, 153378816⟩ (.splitA1 ⟨662359, 23965440⟩ .keep (.splitA0 ⟨187344539, 1533788160⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨214571081, 1533788160⟩ .pruneDef .pruneDef) .pruneDef)))) (.splitA0 ⟨43432817, 383447040⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨73252363, 766894080⟩ (.splitA1 ⟨662359, 14379264⟩ (.splitA0 ⟨26578291, 306757632⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨70659359, 383447040⟩ (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨127705447, 766894080⟩ (.splitA1 ⟨662359, 71896320⟩ .keep (.splitA0 ⟨241797623, 1533788160⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 71896320⟩ (.splitA0 ⟨53804833, 306757632⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) .pruneDef) .pruneDef)), ⟨14909773, 191723520⟩, ⟨127705447, 766894080⟩, ⟨0, 1⟩, ⟨662359, 14379264⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66805, 65536⟩, ⟨0, 65536⟩), (⟨66805, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112908, 100000⟩, (some ⟨(.splitA0 ⟨187344539, 1533788160⟩ (.splitA1 ⟨662359, 28758528⟩ (.splitA0 ⟨306622723, 3067576320⟩ (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨545179091, 6135152640⟩ .keep .keep) (.splitA0 ⟨545179091, 6135152640⟩ .keep .keep)) (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨681311801, 6135152640⟩ .keep .keep) (.splitA0 ⟨681311801, 6135152640⟩ .keep .keep))) (.splitA0 ⟨306622723, 3067576320⟩ (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨545179091, 6135152640⟩ .keep .keep) (.splitA0 ⟨545179091, 6135152640⟩ .keep .keep)) (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨681311801, 6135152640⟩ .keep .keep) (.splitA0 ⟨681311801, 6135152640⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨662359, 28758528⟩ (.splitA0 ⟨442755433, 3067576320⟩ (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨817444511, 6135152640⟩ .keep .keep) (.splitA0 ⟨817444511, 6135152640⟩ .keep .keep)) (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨953577221, 6135152640⟩ .keep .keep) (.splitA0 ⟨953577221, 6135152640⟩ .pruneDef .pruneDef))) (.splitA0 ⟨442755433, 3067576320⟩ (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨817444511, 6135152640⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))), ⟨14909773, 191723520⟩, ⟨127705447, 766894080⟩, ⟨0, 1⟩, ⟨662359, 14379264⟩, ⟨215643, 100000⟩⟩), (some ⟨(.splitA0 ⟨187344539, 1533788160⟩ (.splitA1 ⟨662359, 28758528⟩ .keep (.splitA0 ⟨306622723, 3067576320⟩ (.splitA1 ⟨662359, 19172352⟩ .keep (.splitA0 ⟨545179091, 6135152640⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨681311801, 6135152640⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 28758528⟩ (.splitA0 ⟨442755433, 3067576320⟩ (.splitA1 ⟨662359, 57517056⟩ .keep (.splitA0 ⟨817444511, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨953577221, 6135152640⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨442755433, 3067576320⟩ .pruneDef .pruneDef))), ⟨14909773, 191723520⟩, ⟨953577221, 6135152640⟩, ⟨0, 1⟩, ⟨662359, 19172352⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66805, 65536⟩, ⟨0, 65536⟩) ⟨113433, 100000⟩ 19896169897979928837036183840095951772819489662600521995309726042917776632680774227121024258051517111469514778747452728513131398649392898797866572683545111039810716327375982884351910128930347781618613933002461717908202755794542316197834768551390989841172047453977769440745523183116999991765933874911163265755167672042055780686481274371452286752280194176745230984938999775045233377613829751630135128536428104226749660341147551031740504052962541914551367394743868646238243616882798983501963087915347368655719193146903025308275231952913826788559378555331929995102055006825457025010057210976589799391676571917040781394159572678152779638888434575908429566523294468625892229657068688907102973455123074459440519818696576767198941696326768

theorem n6Chunk04219_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04219Box n6Chunk04219Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04220Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk04220Tree : CellTree5To9 :=
  .split 1 ⟨19, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65816, 65536⟩, ⟨0, 1⟩), (⟨65697, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105811, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨132686, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 2246760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65893, 65536⟩, ⟨0, 65536⟩), (⟨65843, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107882, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .keep) (.splitA0 ⟨3788837, 31953920⟩ .keep .keep))) (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 19172352⟩ .keep .keep) (.splitA0 ⟨3788837, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26521859, 95861760⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 2995680⟩, ⟨158934, 100000⟩⟩), (some ⟨(.splitA0 ⟨11366511, 63907840⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨41677207, 383447040⟩ (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3788837, 51126272⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨18944185, 76689408⟩ (.splitA1 ⟨662359, 11982720⟩ .keep .pruneDef) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨71987903, 255631360⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨71987903, 255631360⟩, ⟨0, 1⟩, ⟨662359, 3994240⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65920, 65536⟩, ⟨0, 65536⟩), (⟨65909, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108679, 100000⟩, (some ⟨(.splitA0 ⟨49254881, 306757632⟩ (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨102298599, 1022525440⟩ (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨428138581, 6135152640⟩ .keep .keep) (.splitA0 ⟨428138581, 6135152640⟩ .keep .keep)) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨799444607, 6135152640⟩ .keep .keep) (.splitA0 ⟨799444607, 6135152640⟩ .keep .keep))) (.splitA0 ⟨102298599, 1022525440⟩ (.splitA1 ⟨1987077, 15976960⟩ (.splitA0 ⟨428138581, 6135152640⟩ .keep .keep) (.splitA0 ⟨428138581, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 15976960⟩ (.splitA0 ⟨799444607, 6135152640⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨678201823, 3067576320⟩ (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨390250211, 2045050880⟩ .keep .keep) (.splitA0 ⟨390250211, 2045050880⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨1542056659, 6135152640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨1542056659, 6135152640⟩, ⟨0, 1⟩, ⟨662359, 3994240⟩, ⟨163408, 100000⟩⟩), (some ⟨(.splitA0 ⟨594847409, 4090101760⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2269513363, 24540610560⟩ (.splitA1 ⟨1987077, 15976960⟩ .keep (.splitA0 ⟨215963709, 3272081408⟩ .pruneDef .pruneDef)) (.splitA1 ⟨1987077, 15976960⟩ (.splitA0 ⟨5838597817, 49081221120⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨973731109, 4908122112⟩ (.splitA1 ⟨662359, 15976960⟩ .keep (.splitA0 ⟨8437739999, 49081221120⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 15976960⟩ .keep .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨1542056659, 6135152640⟩, ⟨0, 1⟩, ⟨1987077, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65959, 65536⟩, ⟨0, 65536⟩) ⟨109345, 100000⟩ 3568700457470070606211946350099333910598282935518720171360130290572065621885603392214484088853388099416330887391235410066056726557826641576009850937266192534297350879172919544460058585095954248688036296762942559100258727226411097698678342388600557686303590745521052847883544477893612371508651783732253563467852600114658380742762644185176343918514608058420422259344722289664902062813423797455335157625462848897105837306668546978786209991618954032353602361284500292233746697560078911893535671934338932005339038328928186303884828047614850840850076531360047218415029278491563113373828057168273633321335889589400341457132460474399194825524039860005114684955850488839076116749666994678670914672)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65824, 65536⟩, ⟨0, 1⟩), (⟨65720, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106231, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨180853, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨41677207, 287585280⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨18944185, 57517056⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨3788837, 71896320⟩, ⟨3788837, 15976960⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66020, 65536⟩, ⟨0, 65536⟩), (⟨66008, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110824, 100000⟩, (some ⟨(.splitA0 ⟨41677207, 287585280⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 38344704⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨87143251, 1150341120⟩ .pruneRho .keep) (.splitA0 ⟨87143251, 1150341120⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨140186969, 1150341120⟩ .keep .keep) (.splitA0 ⟨140186969, 1150341120⟩ .keep .keep))) (.splitA0 ⟨3788837, 38344704⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨87143251, 1150341120⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨109876273, 575170560⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨64410229, 383447040⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨49254881, 230068224⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨87143251, 1150341120⟩, ⟨49254881, 230068224⟩, ⟨0, 1⟩, ⟨662359, 8987040⟩, ⟨205169, 100000⟩⟩), (some ⟨(.splitA0 ⟨41677207, 287585280⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨253852079, 2300682240⟩ .keep (.splitA1 ⟨662359, 35948160⟩ .keep (.splitA0 ⟨117453947, 920272896⟩ (.splitA1 ⟨662359, 23965440⟩ .keep (.splitA0 ⟨1094973893, 9202728960⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨1254105047, 9202728960⟩ .pruneDef .pruneDef) .pruneDef)))) (.splitA0 ⟨253852079, 2300682240⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨428138581, 4601364480⟩ (.splitA1 ⟨662359, 14379264⟩ .keep (.splitA0 ⟨155342317, 1840545792⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 14379264⟩ (.splitA0 ⟨935842739, 9202728960⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨428138581, 4601364480⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨412983233, 2300682240⟩ (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨746400889, 4601364480⟩ (.splitA1 ⟨662359, 71896320⟩ .keep (.splitA0 ⟨1413236201, 9202728960⟩ .pruneDef .pruneDef)) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨87143251, 1150341120⟩, ⟨746400889, 4601364480⟩, ⟨0, 1⟩, ⟨662359, 14379264⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66165, 65536⟩, ⟨0, 65536⟩), (⟨66165, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113243, 100000⟩, (some ⟨(.splitA0 ⟨1094973893, 9202728960⟩ (.splitA1 ⟨662359, 28758528⟩ (.splitA0 ⟨1792119901, 18405457920⟩ (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨3186411917, 36810915840⟩ .keep .keep) (.splitA0 ⟨3186411917, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨3982067687, 36810915840⟩ .keep .keep) (.splitA0 ⟨3982067687, 36810915840⟩ .keep .keep))) (.splitA0 ⟨1792119901, 18405457920⟩ (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨3186411917, 36810915840⟩ .keep .keep) (.splitA0 ⟨3186411917, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨3982067687, 36810915840⟩ .keep .keep) (.splitA0 ⟨3982067687, 36810915840⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨662359, 28758528⟩ (.splitA0 ⟨2587775671, 18405457920⟩ (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨4777723457, 36810915840⟩ .keep .keep) (.splitA0 ⟨4777723457, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨5573379227, 36810915840⟩ .keep .keep) (.splitA0 ⟨5573379227, 36810915840⟩ .pruneDef .pruneDef))) (.splitA0 ⟨2587775671, 18405457920⟩ (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨4777723457, 36810915840⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))), ⟨87143251, 1150341120⟩, ⟨746400889, 4601364480⟩, ⟨0, 1⟩, ⟨662359, 14379264⟩, ⟨211214, 100000⟩⟩), (some ⟨(.splitA0 ⟨1094973893, 9202728960⟩ (.splitA1 ⟨662359, 28758528⟩ .keep (.splitA0 ⟨1792119901, 18405457920⟩ (.splitA1 ⟨662359, 19172352⟩ .keep (.splitA0 ⟨3186411917, 36810915840⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 19172352⟩ (.splitA0 ⟨3982067687, 36810915840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 28758528⟩ (.splitA0 ⟨2587775671, 18405457920⟩ (.splitA1 ⟨662359, 57517056⟩ .keep (.splitA0 ⟨4777723457, 36810915840⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 57517056⟩ (.splitA0 ⟨5573379227, 36810915840⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨2587775671, 18405457920⟩ .pruneDef .pruneDef))), ⟨87143251, 1150341120⟩, ⟨5573379227, 36810915840⟩, ⟨0, 1⟩, ⟨662359, 14379264⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨66165, 65536⟩, ⟨0, 65536⟩) ⟨113693, 100000⟩ 5528048215247063534147543103926380697906990426176019012809751999589568769516609738961009856875094326788886847284523214399725844084458340506901090403499076175498849656493764035272785497695598408890927750903924814772174418930019478754653424483241626513368563286347382975915041480701267249669323940174596161825311830940250735361709698318073265458192872841884042324232232980018689604851295563591465135038955247443745567581685735101898387752423702372733578464857911318759775284712967041713145992684754766590852226473086873189377322099925742730368936801904260817157927302256)

theorem n6Chunk04220_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04220Box n6Chunk04220Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04221Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk04221Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65816, 65536⟩, ⟨0, 1⟩), (⟨65683, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106041, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨161557, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 2246760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65884, 65536⟩, ⟨0, 65536⟩), (⟨65831, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108303, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3788837, 95861760⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 8987040⟩ .keep .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26521859, 95861760⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 95861760⟩, ⟨26521859, 95861760⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 38344704⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨26521859, 383447040⟩ (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep) (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨26521859, 383447040⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep) (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep)) .keep)) .keep) (.splitA0 ⟨3788837, 38344704⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨26521859, 383447040⟩ (.splitA1 ⟨662359, 7189632⟩ (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep) (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨26521859, 383447040⟩ (.splitA1 ⟨4636513, 35948160⟩ (.splitA0 ⟨41677207, 766894080⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨4636513, 35948160⟩ (.splitA0 ⟨64410229, 766894080⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨49254881, 383447040⟩ (.splitA1 ⟨662359, 7189632⟩ .keep .pruneDef) .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨41677207, 191723520⟩ (.splitA1 ⟨662359, 17974080⟩ .keep (.splitA0 ⟨71987903, 383447040⟩ (.splitA1 ⟨662359, 11982720⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨18944185, 76689408⟩ (.splitA1 ⟨662359, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨662359, 35948160⟩ .pruneDef .pruneDef)) .pruneDef)) .pruneDef)), ⟨41677207, 766894080⟩, ⟨18944185, 76689408⟩, ⟨0, 1⟩, ⟨4636513, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65947, 65536⟩, ⟨0, 65536⟩) ⟨109982, 100000⟩ 9436442952940323568850270105593183820657513952118189502620359924595546874216044775116146589115765098922508828716052918507135806419577329940932960706322971794533221161679222408440806618697614602583018390442020282718328035808299393845108141549733677634646693839137067177664750771353889255259070693766659244266151663696812175834209027436562748225537578295054320107448866351301618698248079055858921412459051495939532723376459447595429566553673994605286288020298202807789719891248643618565625242615287640835597122759046804336253760263188508645314792445187332323117351859897689687940920505181604175611010804493211497441424273862557156651430433185048907586785819894511146213045914096264510219676036523895086646333444560799721267097270685510483375213304475731235947723091068254462817962712652573717031831650701181023344

theorem n6Chunk04221_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04221Box n6Chunk04221Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04222Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04222Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨64677, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105058, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨128073, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65879, 65536⟩, ⟨0, 65536⟩), (⟨65825, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107215, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep) (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .keep) (.splitA0 ⟨1944753, 15976960⟩ .keep .keep))) (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 3195392⟩ .keep .keep) (.splitA0 ⟨648251, 3195392⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨4537757, 15976960⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨5198203, 23965440⟩, ⟨155269, 100000⟩⟩), (some ⟨(.splitA0 ⟨5834259, 31953920⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep (.splitA0 ⟨7130761, 63907840⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨3241255, 12781568⟩ (.splitA1 ⟨5198203, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨36950307, 127815680⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨3241255, 12781568⟩, ⟨0, 1⟩, ⟨5198203, 31953920⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65954, 65536⟩, ⟨0, 65536⟩), (⟨65937, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108617, 100000⟩, (some ⟨(.splitA0 ⟨18799279, 127815680⟩ (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨23985287, 255631360⟩ (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨34357303, 511262720⟩ .keep .keep) (.splitA0 ⟨34357303, 511262720⟩ .keep .keep)) (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨12316769, 102252544⟩ .keep .keep) (.splitA0 ⟨12316769, 102252544⟩ .keep .keep))) (.splitA0 ⟨23985287, 255631360⟩ (.splitA1 ⟨15594609, 127815680⟩ (.splitA0 ⟨34357303, 511262720⟩ .keep .keep) (.splitA0 ⟨34357303, 511262720⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 127815680⟩ (.splitA0 ⟨12316769, 102252544⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨648251, 3235840⟩ (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨88810387, 511262720⟩ .keep .keep) (.splitA0 ⟨88810387, 511262720⟩ .keep .keep)) (.splitA1 ⟨5198203, 127815680⟩ (.splitA0 ⟨116036929, 511262720⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨3241255, 12781568⟩, ⟨0, 1⟩, ⟨5198203, 31953920⟩, ⟨161543, 100000⟩⟩), (some ⟨(.splitA0 ⟨18799279, 127815680⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨23985287, 255631360⟩ (.splitA1 ⟨15594609, 127815680⟩ .keep (.splitA0 ⟨34357303, 511262720⟩ .pruneDef .pruneDef)) (.splitA1 ⟨15594609, 127815680⟩ (.splitA0 ⟨12316769, 102252544⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨648251, 3235840⟩ (.splitA1 ⟨5198203, 127815680⟩ .keep (.splitA0 ⟨88810387, 511262720⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨3241255, 12781568⟩, ⟨0, 1⟩, ⟨15594609, 127815680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65946, 65536⟩, ⟨0, 65536⟩) ⟨108653, 100000⟩ 183509777077539813225440610390500965194244759815013844856153223783309517453151844847958984764866312613724984841171342671678330233571088304695706573694208380000616019582294591420274642684342412980507260985292375945708089488716038487866546235293042618970476102118694917490065107273167404968995239157029499713464306589138735038087672644755241678168622448301007483444334518881324619833998542806659312086320587678658726856380407743445419629757433815947509115404956341239766304761235119273128771102568402234602868683519070866694026479019720158585899955608567461862589023167357105238772314820199829843866160350954463418833603991140530969760978787174691346797278745877042215527274766460447330703164533515391984651877856530062746696159572950991625189923845232

theorem n6Chunk04222_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04222Box n6Chunk04222Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04223Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04223Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66116, 65536⟩, ⟨0, 1⟩), (⟨65902, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105781, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨190993, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨27874793, 95861760⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 11982720⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66512, 65536⟩, ⟨0, 65536⟩), (⟨66485, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110963, 100000⟩, (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .keep) (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨23985287, 191723520⟩ .keep .keep) (.splitA0 ⟨23985287, 191723520⟩ .keep .keep))) (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨18799279, 95861760⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨11020267, 63907840⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨8427263, 38344704⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨14909773, 191723520⟩, ⟨8427263, 38344704⟩, ⟨0, 1⟩, ⟨662359, 8987040⟩, ⟨215089, 100000⟩⟩), (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨43432817, 383447040⟩ (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨73252363, 766894080⟩ .pruneRho .keep) (.splitA0 ⟨73252363, 766894080⟩ .pruneRho (.splitA1 ⟨662359, 23965440⟩ .keep .pruneDef))) (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨20095781, 153378816⟩ .keep (.splitA1 ⟨662359, 71896320⟩ .keep (.splitA0 ⟨214571081, 1533788160⟩ .pruneDef .pruneDef))) (.splitA0 ⟨20095781, 153378816⟩ (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨187344539, 1533788160⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))) (.splitA0 ⟨43432817, 383447040⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨73252363, 766894080⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨70659359, 383447040⟩ (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨127705447, 766894080⟩ (.splitA1 ⟨662359, 71896320⟩ (.splitA0 ⟨241797623, 1533788160⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨73252363, 766894080⟩, ⟨7130761, 47930880⟩, ⟨0, 1⟩, ⟨662359, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66805, 65536⟩, ⟨0, 65536⟩), (⟨66805, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114847, 100000⟩, (some ⟨(.splitA0 ⟨187344539, 1533788160⟩ (.splitA1 ⟨662359, 47930880⟩ (.splitA0 ⟨66769853, 613515264⟩ (.splitA1 ⟨662359, 95861760⟩ (.splitA0 ⟨626858717, 6135152640⟩ .keep .keep) (.splitA0 ⟨626858717, 6135152640⟩ .keep .keep)) (.splitA1 ⟨662359, 95861760⟩ (.splitA0 ⟨708538343, 6135152640⟩ .keep .keep) (.splitA0 ⟨708538343, 6135152640⟩ .keep .keep))) (.splitA0 ⟨66769853, 613515264⟩ (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨626858717, 6135152640⟩ .keep .keep) (.splitA0 ⟨626858717, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨708538343, 6135152640⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 47930880⟩ (.splitA0 ⟨415528891, 3067576320⟩ (.splitA1 ⟨662359, 95861760⟩ (.splitA0 ⟨790217969, 6135152640⟩ .keep .keep) (.splitA0 ⟨790217969, 6135152640⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 95861760⟩ (.splitA0 ⟨174379519, 1227030528⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨415528891, 3067576320⟩ .pruneDef .pruneDef))), ⟨73252363, 766894080⟩, ⟨174379519, 1227030528⟩, ⟨0, 1⟩, ⟨662359, 23965440⟩, ⟨230383, 100000⟩⟩), (some ⟨(.splitA0 ⟨1457916499, 12270305280⟩ (.splitA1 ⟨662359, 47930880⟩ (.splitA0 ⟨2629954307, 24540610560⟩ (.splitA1 ⟨662359, 95861760⟩ (.splitA0 ⟨4974029923, 49081221120⟩ .pruneRho .keep) (.splitA0 ⟨4974029923, 49081221120⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 95861760⟩ (.splitA0 ⟨1109157461, 9816244224⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨2629954307, 24540610560⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 47930880⟩ (.splitA0 ⟨3201711689, 24540610560⟩ (.splitA1 ⟨662359, 95861760⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨73252363, 766894080⟩, ⟨1109157461, 9816244224⟩, ⟨0, 1⟩, ⟨662359, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨16050, 65536⟩) ⟨117231, 100000⟩ 5528048215247063534147543103926380697906990426168454124650826951679522513831677284964188685476091103804598548221000479557973850875745994025871199629705983885449543920416735034410873695181482106173293185381214840741522298805270281628016237374923017745906576786345206357329194674529875415318706822119633598689002250524933168268398730970793918826279589138514740960202226185708215749330825494973226471859784828234636862008610599796162273192133011330406896747778456572253017581236608544492020564497048529576817734506360895438969610834234179492655062340516065642920489614448

theorem n6Chunk04223_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04223Box n6Chunk04223Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04224Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk04224Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66134, 65536⟩, ⟨0, 1⟩), (⟨65987, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106648, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨231279, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨4537757, 23965440⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨11020267, 47930880⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨8427263, 23965440⟩ .pruneDef .pruneDef) .pruneDef)), ⟨648251, 5991360⟩, ⟨4537757, 23965440⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨12316769, 95861760⟩ .pruneRho (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨26578291, 191723520⟩ .pruneRho .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3241255, 19172352⟩ .pruneDef .pruneDef) .pruneDef)))

theorem n6Chunk04224_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04224Box n6Chunk04224Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04225Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk04225Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66188, 65536⟩, ⟨0, 1⟩), (⟨66098, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108671, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2995680⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨281062, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 2396544⟩ .pruneDef .pruneDef) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneDef .pruneDef) (.splitA0 ⟨4537757, 11982720⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨648251, 1597696⟩ .pruneDef .keep))))), ⟨648251, 1597696⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15872, 65536⟩), (⟨0, 65536⟩, ⟨15880, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108671, 100000⟩, (some ⟨(.splitA0 ⟨20095781, 47930880⟩ .pruneDef (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨13613271, 31953920⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneDef (.splitA0 ⟨82327877, 191723520⟩ .pruneDef .keep))))), ⟨82327877, 191723520⟩, ⟨648251, 1497840⟩, ⟨662359, 1198272⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)

theorem n6Chunk04225_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04225Box n6Chunk04225Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04226Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩

def n6Chunk04226Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65828, 65536⟩, ⟨0, 1⟩), (⟨65645, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106158, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨163959, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65844, 65536⟩, ⟨0, 65536⟩), (⟨65859, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109115, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 31953920⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨49254881, 575170560⟩ .keep .keep) (.splitA0 ⟨49254881, 575170560⟩ .keep .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨87143251, 575170560⟩ .keep .keep) (.splitA0 ⟨87143251, 575170560⟩ .keep .keep))) (.splitA0 ⟨3788837, 31953920⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨49254881, 575170560⟩ .keep .keep) (.splitA0 ⟨49254881, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨87143251, 575170560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨71987903, 287585280⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨41677207, 191723520⟩ .keep .keep) (.splitA0 ⟨41677207, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨162919991, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨162919991, 575170560⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨172878, 100000⟩⟩), (some ⟨(.splitA0 ⟨64410229, 383447040⟩ (.splitA1 ⟨662359, 8987040⟩ .keep (.splitA0 ⟨253852079, 2300682240⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨41677207, 511262720⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨640313453, 4601364480⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨519070669, 2300682240⟩ (.splitA1 ⟨662359, 17974080⟩ .keep (.splitA0 ⟨905532043, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨390250211, 1533788160⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨390250211, 1533788160⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65927, 65536⟩, ⟨0, 65536⟩), (⟨65931, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110229, 100000⟩, (some ⟨(.splitA0 ⟨1413236201, 9202728960⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨632735779, 6135152640⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨2868149609, 36810915840⟩ .keep .keep) (.splitA0 ⟨2868149609, 36810915840⟩ .keep .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨4724679739, 36810915840⟩ .keep .keep) (.splitA0 ⟨4724679739, 36810915840⟩ .keep .keep))) (.splitA0 ⟨632735779, 6135152640⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨2868149609, 36810915840⟩ .keep .keep) (.splitA0 ⟨2868149609, 36810915840⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨4724679739, 36810915840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3754737467, 18405457920⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨731245541, 4090101760⟩ .keep .keep) (.splitA0 ⟨731245541, 4090101760⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨8437739999, 36810915840⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨390250211, 1533788160⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨175768, 100000⟩⟩), (some ⟨(.splitA0 ⟨1413236201, 9202728960⟩ (.splitA1 ⟨662359, 8987040⟩ .keep (.splitA0 ⟨632735779, 6135152640⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨2868149609, 36810915840⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨4724679739, 36810915840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3754737467, 18405457920⟩ (.splitA1 ⟨662359, 17974080⟩ .keep (.splitA0 ⟨731245541, 4090101760⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨8437739999, 36810915840⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨8437739999, 36810915840⟩, ⟨0, 1⟩, ⟨662359, 5991360⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65956, 65536⟩, ⟨0, 65536⟩) ⟨110904, 100000⟩ 318338718367678861392578941441786353334650258262790989219710030767388764524889897926680128419787198840786282006180091757428861129503996304423092767783846903572952231245602604133882657923809844330196601354703944420348281978013235499264678235613934370644055168502783620268489740515701579290540327352948606284662268520820387577042601246720565472154214180766490813581198310840285897854725110173753900843426638888887763236361085265275452164744613950355001462181436156680591753310933096996968766803774212754968391243525269008808167565344200989925768791689357862856513779749695818792243845994331855564215297375153073331763015224566330779647951830175526395631412324472171993209698773332596691615798417896047774903802602333531880115349582960)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65841, 65536⟩, ⟨0, 1⟩), (⟨65608, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106506, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨168115, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨3788837, 71896320⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65825, 65536⟩, ⟨0, 65536⟩), (⟨65858, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109908, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 31953920⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨49254881, 575170560⟩ .keep .keep) (.splitA0 ⟨49254881, 575170560⟩ .keep .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨87143251, 575170560⟩ .keep .keep) (.splitA0 ⟨87143251, 575170560⟩ .keep .keep))) (.splitA0 ⟨3788837, 31953920⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨49254881, 575170560⟩ .keep .keep) (.splitA0 ⟨49254881, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨87143251, 575170560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨71987903, 287585280⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨41677207, 191723520⟩ .keep .keep) (.splitA0 ⟨41677207, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨162919991, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨71987903, 287585280⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨178408, 100000⟩⟩), (some ⟨(.splitA0 ⟨87143251, 575170560⟩ (.splitA1 ⟨662359, 8987040⟩ .keep (.splitA0 ⟨117453947, 1150341120⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨178075339, 2300682240⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨291740449, 2300682240⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨231119057, 1150341120⟩ (.splitA1 ⟨662359, 17974080⟩ .keep (.splitA0 ⟨405405559, 2300682240⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨519070669, 2300682240⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨519070669, 2300682240⟩, ⟨0, 1⟩, ⟨662359, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65939, 65536⟩, ⟨0, 65536⟩), (⟨65994, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111784, 100000⟩, (some ⟨(.splitA0 ⟨640313453, 4601364480⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨882799021, 9202728960⟩ (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨1367770157, 18405457920⟩ .pruneRho .keep) (.splitA0 ⟨1367770157, 18405457920⟩ .keep .keep)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨2163425927, 18405457920⟩ .keep .keep) (.splitA0 ⟨2163425927, 18405457920⟩ .keep .keep))) (.splitA0 ⟨882799021, 9202728960⟩ (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨1367770157, 18405457920⟩ .keep .keep) (.splitA0 ⟨1367770157, 18405457920⟩ .keep .keep)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨2163425927, 18405457920⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨1678454791, 9202728960⟩ (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨2959081697, 18405457920⟩ .keep .keep) (.splitA0 ⟨2959081697, 18405457920⟩ .keep .keep)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨3754737467, 18405457920⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨1678454791, 9202728960⟩ .pruneDef .pruneDef))), ⟨3788837, 71896320⟩, ⟨519070669, 2300682240⟩, ⟨0, 1⟩, ⟨662359, 5991360⟩, ⟨194927, 100000⟩⟩), (some ⟨(.splitA0 ⟨640313453, 4601364480⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨882799021, 9202728960⟩ (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨1367770157, 18405457920⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨882799021, 9202728960⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨1367770157, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨2163425927, 18405457920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨1678454791, 9202728960⟩ (.splitA1 ⟨662359, 23965440⟩ .keep (.splitA0 ⟨2959081697, 18405457920⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨3754737467, 18405457920⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨3754737467, 18405457920⟩, ⟨0, 1⟩, ⟨662359, 5991360⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65981, 65536⟩, ⟨0, 65536⟩) ⟨112310, 100000⟩ 120390229192789778128200242463758978485512873749223094051451582459216052740248647714538399097259505715327793308429699825080502791695547441550365127322092250491966543340980143719647415794194488537058622575148126627616550790558505253251653182172854486489764680177611922092513913635533772780941300366663607170747473745991931472373652271297591483693854799756795215630004103988656038612743537062657657303787509271476206773405817259181455520362484192037532534731190272426815619454815070082706464891467595289962522056447238114944615002416312683348742545650073157618324759897793317738397390337332217295565316360600688)

theorem n6Chunk04226_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04226Box n6Chunk04226Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04227Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩

def n6Chunk04227Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨64677, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105492, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨133233, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65873, 65536⟩, ⟨0, 65536⟩), (⟨65786, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107900, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep) (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .keep) (.splitA0 ⟨1944753, 15976960⟩ .keep .keep))) (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨648251, 15976960⟩ .pruneRho .keep) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 3195392⟩ .keep .keep) (.splitA0 ⟨648251, 3195392⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨4537757, 15976960⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨4537757, 15976960⟩, ⟨0, 1⟩, ⟨5198203, 23965440⟩, ⟨160923, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨4537757, 63907840⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨7130761, 127815680⟩ .pruneRho .keep) (.splitA0 ⟨7130761, 127815680⟩ .keep .keep)) (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨11020267, 127815680⟩ .keep .keep) (.splitA0 ⟨11020267, 127815680⟩ .keep .keep))) (.splitA0 ⟨4537757, 63907840⟩ (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨7130761, 127815680⟩ .keep .keep) (.splitA0 ⟨7130761, 127815680⟩ .keep .keep)) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨11020267, 127815680⟩ .keep .keep) (.splitA0 ⟨11020267, 127815680⟩ .keep .keep)))) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨8427263, 63907840⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨14909773, 127815680⟩ .keep .keep) (.splitA0 ⟨14909773, 127815680⟩ .keep .keep)) (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨18799279, 127815680⟩ .keep .keep) (.splitA0 ⟨18799279, 127815680⟩ .keep .keep))) (.splitA0 ⟨8427263, 63907840⟩ (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨14909773, 127815680⟩ .keep .keep) (.splitA0 ⟨14909773, 127815680⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨18799279, 127815680⟩ .keep .pruneDef) .pruneDef)))) (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨4537757, 63907840⟩ (.splitA1 ⟨5198203, 38344704⟩ (.splitA0 ⟨7130761, 127815680⟩ .keep .keep) .pruneDef) .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨7130761, 31953920⟩ (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨12316769, 63907840⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨4537757, 25563136⟩ .keep .keep) (.splitA0 ⟨4537757, 25563136⟩ .keep .keep)) (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨26578291, 127815680⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨3241255, 12781568⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨30467797, 127815680⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨30467797, 127815680⟩, ⟨0, 1⟩, ⟨5198203, 38344704⟩, ⟨180552, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65948, 65536⟩, ⟨0, 65536⟩), (⟨65954, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109916, 100000⟩, (some ⟨(.splitA0 ⟨7130761, 51126272⟩ (.splitA1 ⟨5198203, 76689408⟩ (.splitA0 ⟨46025821, 511262720⟩ (.splitA1 ⟨5198203, 153378816⟩ (.splitA0 ⟨66769853, 1022525440⟩ .keep .keep) (.splitA0 ⟨66769853, 1022525440⟩ .keep .keep)) (.splitA1 ⟨5198203, 153378816⟩ (.splitA0 ⟨117333431, 1022525440⟩ .keep .keep) (.splitA0 ⟨117333431, 1022525440⟩ .keep .keep))) (.splitA0 ⟨46025821, 511262720⟩ (.splitA1 ⟨5198203, 51126272⟩ (.splitA0 ⟨66769853, 1022525440⟩ .keep .keep) (.splitA0 ⟨66769853, 1022525440⟩ .keep .keep)) (.splitA1 ⟨5198203, 51126272⟩ (.splitA0 ⟨117333431, 1022525440⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨5198203, 76689408⟩ (.splitA0 ⟨96589399, 511262720⟩ (.splitA1 ⟨5198203, 153378816⟩ (.splitA0 ⟨167897009, 1022525440⟩ .keep .keep) (.splitA0 ⟨167897009, 1022525440⟩ .keep .keep)) (.splitA1 ⟨5198203, 153378816⟩ (.splitA0 ⟨218460587, 1022525440⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨96589399, 511262720⟩ .pruneDef .pruneDef))), ⟨648251, 15976960⟩, ⟨30467797, 127815680⟩, ⟨0, 1⟩, ⟨5198203, 38344704⟩, ⟨168951, 100000⟩⟩), (some ⟨(.splitA0 ⟨7130761, 51126272⟩ (.splitA1 ⟨5198203, 76689408⟩ .keep (.splitA0 ⟨46025821, 511262720⟩ (.splitA1 ⟨5198203, 51126272⟩ .keep (.splitA0 ⟨66769853, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 51126272⟩ (.splitA0 ⟨117333431, 1022525440⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 76689408⟩ (.splitA0 ⟨96589399, 511262720⟩ (.splitA1 ⟨5198203, 153378816⟩ .keep (.splitA0 ⟨167897009, 1022525440⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 153378816⟩ (.splitA0 ⟨218460587, 1022525440⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 15976960⟩, ⟨218460587, 1022525440⟩, ⟨0, 1⟩, ⟨5198203, 38344704⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65997, 65536⟩, ⟨0, 65536⟩) ⟨110422, 100000⟩ 3568700457470070606211946350099333910598282935518720171360130290572065621885604596116776016750100101383637645480299488251863511913485177620720260751949482330437124430256341166807518390780878698512819004164629382774478657194318651126478266308282336805956059748786758915282728982335171981732773708342265707966923707799593276070758841842636639479242633661882953142894519187284176614602165138770010657472147256694825926686785053656645501404225554065255495454180540258084202638192212631837721826967487406976179743084685596644673033383678744921617311836420752380843205345003585310801692835424007732821722962027908745468503188992042189612034884271183981901465389244348508144500967963247989060720

theorem n6Chunk04227_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04227Box n6Chunk04227Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04228Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩

def n6Chunk04228Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66155, 65536⟩, ⟨0, 1⟩), (⟨65780, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106214, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨194884, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 6390784⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨27874793, 95861760⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 6390784⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66483, 65536⟩, ⟨0, 65536⟩), (⟨66461, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111890, 100000⟩, (some ⟨(.splitA0 ⟨11020267, 63907840⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨17502777, 127815680⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨30467797, 255631360⟩ .keep .keep) (.splitA0 ⟨30467797, 255631360⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨39543311, 255631360⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26578291, 127815680⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨9723765, 51126272⟩ .keep .keep) .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 6390784⟩, ⟨26578291, 127815680⟩, ⟨0, 1⟩, ⟨662359, 8987040⟩, ⟨231686, 100000⟩⟩), none⟩] ((.splitA0 ⟨39543311, 255631360⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨65473351, 511262720⟩ (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨117333431, 1022525440⟩ .pruneRho (.splitA1 ⟨662359, 71896320⟩ .pruneOut .pruneDef)) (.splitA0 ⟨117333431, 1022525440⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 35948160⟩ (.splitA0 ⟨144559973, 1022525440⟩ (.splitA1 ⟨662359, 71896320⟩ .pruneOut .pruneDef) .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨92699893, 511262720⟩ .pruneDef .pruneDef) .pruneDef)))

theorem n6Chunk04228_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04228Box n6Chunk04228Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04229Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk04229Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65873, 65536⟩, ⟨0, 1⟩), (⟨65532, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106797, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨171147, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65787, 65536⟩, ⟨0, 65536⟩), (⟨65850, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110707, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨3788837, 31953920⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨49254881, 575170560⟩ .pruneRho .keep) (.splitA0 ⟨49254881, 575170560⟩ .keep .keep)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨87143251, 575170560⟩ .keep .keep) (.splitA0 ⟨87143251, 575170560⟩ .keep .keep))) (.splitA0 ⟨3788837, 31953920⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨49254881, 575170560⟩ .keep .keep) (.splitA0 ⟨49254881, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨87143251, 575170560⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨71987903, 287585280⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨41677207, 191723520⟩ .keep .keep) (.splitA0 ⟨41677207, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨162919991, 575170560⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨71987903, 287585280⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨201768, 100000⟩⟩), (some ⟨(.splitA0 ⟨87143251, 575170560⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨117453947, 1150341120⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨178075339, 2300682240⟩ .pruneRho .keep) (.splitA0 ⟨178075339, 2300682240⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨117453947, 1150341120⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .pruneDef .pruneDef))) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨231119057, 1150341120⟩ (.splitA1 ⟨662359, 17974080⟩ .keep .pruneDef) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨519070669, 2300682240⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨231119057, 1150341120⟩, ⟨0, 1⟩, ⟨662359, 5991360⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65947, 65536⟩, ⟨0, 65536⟩), (⟨66036, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113216, 100000⟩, (some ⟨(.splitA0 ⟨291740449, 2300682240⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨412983233, 4601364480⟩ (.splitA1 ⟨662359, 23965440⟩ .pruneRho (.splitA0 ⟨655468801, 9202728960⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨996464131, 9202728960⟩ .keep .keep) (.splitA0 ⟨996464131, 9202728960⟩ .keep .keep))) (.splitA0 ⟨412983233, 4601364480⟩ (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨655468801, 9202728960⟩ .pruneRho .keep) (.splitA0 ⟨655468801, 9202728960⟩ .pruneRho .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨996464131, 9202728960⟩ .keep .keep) .pruneDef))) (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨753978563, 4601364480⟩ (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨1337459461, 9202728960⟩ .keep .keep) (.splitA0 ⟨1337459461, 9202728960⟩ .keep .keep)) (.splitA1 ⟨662359, 23965440⟩ (.splitA0 ⟨1678454791, 9202728960⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨753978563, 4601364480⟩ .pruneDef .pruneDef))), ⟨655468801, 9202728960⟩, ⟨231119057, 1150341120⟩, ⟨0, 1⟩, ⟨662359, 7988480⟩, ⟨209040, 100000⟩⟩), (some ⟨(.splitA0 ⟨2504421257, 18405457920⟩ (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨3815358859, 36810915840⟩ (.splitA1 ⟨662359, 31953920⟩ .pruneRho (.splitA0 ⟨6437234063, 73621831680⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨3815358859, 36810915840⟩ (.splitA1 ⟨1987077, 31953920⟩ .keep (.splitA0 ⟨6437234063, 73621831680⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 31953920⟩ (.splitA0 ⟨8824201373, 73621831680⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 15976960⟩ (.splitA0 ⟨6202326169, 36810915840⟩ (.splitA1 ⟨662359, 31953920⟩ .keep (.splitA0 ⟨11211168683, 73621831680⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 31953920⟩ (.splitA0 ⟨13598135993, 73621831680⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨6202326169, 36810915840⟩ .pruneDef .pruneDef))), ⟨655468801, 9202728960⟩, ⟨13598135993, 73621831680⟩, ⟨0, 1⟩, ⟨662359, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65952, 65536⟩, ⟨0, 65536⟩) ⟨113934, 100000⟩ 120390229192789778128200242463758978485512873749223094051451582459216052740248647714538399097259505715327793308429699825080502791695547441550365127322092250491966543340980155401856652579630950260374435679207914932200244453020964629090247423519939497459629892265000412285308619110168657769951403750090807727851554180892113170278397956853968905149508835994506198571973971317807353727631602690834250002362801753468416769065286145933799867902780917613957674099127409031636338636498961360374647548439446690775270762653085568182891358585039366624390206084190818135938987723226958412029287469023471725972956815129712)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨64677, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106091, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨171655, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 11982720⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨5198203, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65852, 65536⟩, ⟨0, 65536⟩), (⟨65908, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110843, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨648251, 7988480⟩ .keep .keep) (.splitA0 ⟨648251, 7988480⟩ .keep .keep)) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨648251, 4793088⟩ .keep .keep) (.splitA0 ⟨648251, 4793088⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨648251, 7988480⟩ .keep .keep) (.splitA0 ⟨648251, 7988480⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨648251, 4793088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨4537757, 23965440⟩ .keep .keep) (.splitA0 ⟨4537757, 23965440⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨1944753, 7988480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 11982720⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨5198203, 35948160⟩, ⟨185658, 100000⟩⟩), (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .keep) .keep) .keep) (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨18799279, 95861760⟩ (.splitA1 ⟨5198203, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨8427263, 38344704⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 11982720⟩, ⟨18799279, 95861760⟩, ⟨0, 1⟩, ⟨5198203, 47930880⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65965, 65536⟩, ⟨0, 65536⟩), (⟨66057, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112631, 100000⟩, (some ⟨(.splitA0 ⟨23985287, 191723520⟩ (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨34357303, 383447040⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨11020267, 153378816⟩ .pruneRho .keep) (.splitA0 ⟨11020267, 153378816⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨82327877, 766894080⟩ .keep .keep) (.splitA0 ⟨82327877, 766894080⟩ .keep .keep))) (.splitA0 ⟨34357303, 383447040⟩ (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨11020267, 153378816⟩ .keep .keep) (.splitA0 ⟨11020267, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨82327877, 766894080⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨12316769, 76689408⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨109554419, 766894080⟩ .keep .keep) (.splitA0 ⟨109554419, 766894080⟩ .keep .keep)) (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨136780961, 766894080⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨12316769, 76689408⟩ .pruneDef .pruneDef))), ⟨648251, 11982720⟩, ⟨18799279, 95861760⟩, ⟨0, 1⟩, ⟨5198203, 47930880⟩, ⟨199581, 100000⟩⟩), (some ⟨(.splitA0 ⟨23985287, 191723520⟩ (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨34357303, 383447040⟩ (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨11020267, 153378816⟩ .pruneRho .keep) (.splitA0 ⟨11020267, 153378816⟩ .pruneRho .keep)) .keep) (.splitA0 ⟨34357303, 383447040⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨11020267, 153378816⟩ .pruneDef .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨82327877, 766894080⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨12316769, 76689408⟩ (.splitA1 ⟨5198203, 191723520⟩ .keep (.splitA0 ⟨109554419, 766894080⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 191723520⟩ (.splitA0 ⟨136780961, 766894080⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 11982720⟩, ⟨136780961, 766894080⟩, ⟨0, 1⟩, ⟨5198203, 63907840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65975, 65536⟩, ⟨0, 65536⟩) ⟨113316, 100000⟩ 345503013452941470884221443995398793619186901635528382790676684479970157113871060715467790016615438157952738977448151313895292646253928610675401093078095132482779733241365106473208855359066585732888421837006784876477192740003793227273254296718474189654917887725139235837003396458193083872982990808341056430996597717107894119247568598637393458891423258479969425309805359893243858125641972483290924200627881304833402491574647364962910709762753299089876652779581446610140845785155391503286022338811581750252818265046594173452789574144844685834025004256804291499144346736)

theorem n6Chunk04229_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04229Box n6Chunk04229Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04230Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk04230Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66200, 65536⟩, ⟨0, 1⟩), (⟨65665, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106658, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨227507, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 6390784⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨18799279, 95861760⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ .pruneDef .pruneDef) .pruneDef)), ⟨648251, 6390784⟩, ⟨18799279, 95861760⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66677, 65536⟩, ⟨0, 65536⟩), (⟨66657, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨114827, 100000⟩, (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨23985287, 191723520⟩ .pruneRho (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨17502777, 127815680⟩ .pruneRho .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨11020267, 63907840⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨12316769, 76689408⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨17502777, 127815680⟩, ⟨12316769, 76689408⟩, ⟨0, 1⟩, ⟨662359, 17974080⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)

theorem n6Chunk04230_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04230Box n6Chunk04230Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04231Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩

def n6Chunk04231Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66190, 65536⟩, ⟨0, 1⟩), (⟨65820, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107226, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨237182, 100000⟩⟩), none⟩] ((.splitA0 ⟨648251, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨4537757, 23965440⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨7130761, 47930880⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ .pruneDef .pruneDef)))

theorem n6Chunk04231_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04231Box n6Chunk04231Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04232Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk04232Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩
    (.split 1 ⟨11, 256⟩
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨64654, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107472, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨177151, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨41677207, 287585280⟩ (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨3788837, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨18944185, 57517056⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨162919991, 575170560⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨3788837, 71896320⟩, ⟨162919991, 575170560⟩, ⟨0, 1⟩, ⟨662359, 2246760⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65902, 65536⟩, ⟨0, 65536⟩), (⟨65720, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111600, 100000⟩, (some ⟨(.splitA0 ⟨64410229, 383447040⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨253852079, 2300682240⟩ (.splitA1 ⟨662359, 8987040⟩ .pruneRho (.splitA0 ⟨41677207, 511262720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨640313453, 4601364480⟩ .keep .keep) (.splitA0 ⟨640313453, 4601364480⟩ .keep .pruneDef))) (.splitA0 ⟨253852079, 2300682240⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨41677207, 511262720⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨519070669, 2300682240⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨905532043, 4601364480⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨390250211, 1533788160⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨41677207, 511262720⟩, ⟨162919991, 575170560⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨220835, 100000⟩⟩), (some ⟨(.splitA0 ⟨1678454791, 9202728960⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨2428644517, 18405457920⟩ (.splitA1 ⟨662359, 17974080⟩ .pruneRho (.splitA0 ⟨3929023969, 36810915840⟩ .pruneRho (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨2928771001, 24540610560⟩ .pruneRho .keep) (.splitA0 ⟨2928771001, 24540610560⟩ .pruneDef .pruneDef)))) (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨1928518033, 12270305280⟩ .pruneRho (.splitA1 ⟨662359, 35948160⟩ .pruneOut .pruneDef)) (.splitA0 ⟨1928518033, 12270305280⟩ (.splitA1 ⟨662359, 11982720⟩ (.splitA0 ⟨10642843133, 73621831680⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef))) (.splitA0 ⟨2428644517, 18405457920⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3929023969, 36810915840⟩ (.splitA1 ⟨662359, 7189632⟩ (.splitA0 ⟨6929782873, 73621831680⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨1428391549, 6135152640⟩ (.splitA1 ⟨662359, 17974080⟩ (.splitA0 ⟨7642084229, 36810915840⟩ (.splitA1 ⟨662359, 35948160⟩ .pruneOut .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨2928771001, 24540610560⟩, ⟨2428644517, 18405457920⟩, ⟨662359, 17974080⟩, ⟨662359, 11982720⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨18500891071, 147243663360⟩ .pruneRho .pruneDef)))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨64677, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106648, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨177577, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 11982720⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨5198203, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65737, 65536⟩, ⟨0, 65536⟩), (⟨65902, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112515, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 143792640⟩ .pruneRho (.splitA0 ⟨648251, 7988480⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨648251, 4793088⟩ .pruneRho .keep) (.splitA0 ⟨648251, 4793088⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨648251, 7988480⟩ .pruneRho .keep) (.splitA0 ⟨648251, 7988480⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨648251, 4793088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨4537757, 23965440⟩ .keep .keep) (.splitA0 ⟨4537757, 23965440⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨1944753, 7988480⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨648251, 11982720⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨5198203, 35948160⟩, ⟨235880, 100000⟩⟩), (some ⟨(.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 143792640⟩ .pruneRho (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨23985287, 191723520⟩ .pruneRho .keep) (.splitA0 ⟨23985287, 191723520⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨14909773, 191723520⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨18799279, 95861760⟩ (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨11020267, 63907840⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨14909773, 191723520⟩, ⟨11020267, 63907840⟩, ⟨0, 1⟩, ⟨5198203, 71896320⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨23985287, 191723520⟩ (.splitA1 ⟨5198203, 143792640⟩ .pruneRho (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨5198203, 95861760⟩ .pruneRho (.splitA0 ⟨34357303, 383447040⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5198203, 95861760⟩ (.splitA0 ⟨43432817, 383447040⟩ .pruneDef .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 143792640⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨5198203, 287585280⟩ .pruneOut (.splitA0 ⟨17502777, 127815680⟩ .pruneRho .pruneDef)) (.splitA1 ⟨5198203, 287585280⟩ .pruneOut .pruneDef)) .pruneDef)))))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66323, 65536⟩, ⟨0, 1⟩), (⟨65433, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107226, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨231378, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 6390784⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨648251, 6390784⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨11020267, 63907840⟩ (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨17502777, 127815680⟩ .pruneRho (.splitA1 ⟨662359, 17974080⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 8987040⟩ (.splitA0 ⟨26578291, 127815680⟩ (.splitA1 ⟨662359, 17974080⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)))))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66252, 65536⟩, ⟨0, 1⟩), (⟨65667, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108238, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep) (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep))) (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨266692, 100000⟩⟩), none⟩] ((.splitA0 ⟨648251, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨4537757, 23965440⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) .pruneDef)))

theorem n6Chunk04232_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04232Box n6Chunk04232Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04233Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩

def n6Chunk04233Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66260, 65536⟩, ⟨0, 1⟩), (⟨65897, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109250, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2995680⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨272233, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 2396544⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨1944753, 7988480⟩ .pruneRho .pruneDef) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨7130761, 23965440⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨4537757, 11982720⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 1597696⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨4537757, 11982720⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨648251, 1597696⟩ .pruneDef .keep))))), ⟨648251, 1597696⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15799, 65536⟩), (⟨0, 65536⟩, ⟨15832, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109250, 100000⟩, (some ⟨(.splitA0 ⟨20095781, 47930880⟩ (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨39543311, 95861760⟩ (.splitA1 ⟨662359, 1198272⟩ .pruneDef (.splitA0 ⟨78438371, 191723520⟩ .pruneDef .keep)) (.splitA1 ⟨662359, 1198272⟩ .pruneDef .keep))) (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨13613271, 31953920⟩ (.splitA1 ⟨662359, 1198272⟩ .pruneDef .keep) (.splitA1 ⟨662359, 1198272⟩ .pruneDef .keep)))), ⟨78438371, 191723520⟩, ⟨648251, 1497840⟩, ⟨662359, 1198272⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)

theorem n6Chunk04233_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04233Box n6Chunk04233Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04234Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩

def n6Chunk04234Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩
    (.split 1 ⟨11, 256⟩
      (.split 2 ⟨11, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨63795, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨107515, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨220556, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨648251, 5991360⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) (.splitA0 ⟨648251, 1997120⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨4537757, 11982720⟩ .pruneDef .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨63795, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107515, 100000⟩, (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 6390784⟩ .pruneRho .keep) (.splitA0 ⟨648251, 6390784⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨18799279, 95861760⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨27874793, 95861760⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) (.splitA0 ⟨3241255, 9586176⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨12316769, 31953920⟩ .pruneDef .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨217966, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 6390784⟩ .pruneRho (.splitA1 ⟨662359, 8987040⟩ .pruneRho (.splitA0 ⟨23985287, 191723520⟩ .pruneRho .keep))) (.splitA0 ⟨648251, 6390784⟩ (.splitA1 ⟨662359, 2995680⟩ .pruneRho .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨18799279, 95861760⟩ (.splitA1 ⟨662359, 8987040⟩ .pruneRho .pruneDef) (.splitA1 ⟨662359, 8987040⟩ .pruneRho .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨27874793, 95861760⟩ (.splitA1 ⟨662359, 8987040⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) (.splitA0 ⟨3241255, 9586176⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨12316769, 31953920⟩ .pruneDef (.splitA1 ⟨4636513, 8987040⟩ .pruneDef .keep)))))), ⟨23985287, 191723520⟩, ⟨648251, 1497840⟩, ⟨662359, 8987040⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨63795, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨107515, 100000⟩, (some ⟨(.splitA0 ⟨7130761, 25563136⟩ (.splitA1 ⟨662359, 1997120⟩ (.splitA0 ⟨154931989, 766894080⟩ (.splitA1 ⟨7285949, 35948160⟩ (.splitA0 ⟨83624379, 511262720⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨662359, 1997120⟩ .pruneDef (.splitA0 ⟨272913671, 766894080⟩ .pruneDef (.splitA1 ⟨3311795, 7189632⟩ .pruneDef (.splitA0 ⟨201606061, 511262720⟩ .pruneDef .keep))))), ⟨23985287, 191723520⟩, ⟨648251, 1497840⟩, ⟨662359, 8987040⟩, ⟨662359, 1123380⟩, ⟨277609, 100000⟩⟩), none⟩] ((.splitA0 ⟨7130761, 25563136⟩ (.splitA1 ⟨662359, 1997120⟩ (.splitA0 ⟨154931989, 766894080⟩ (.splitA1 ⟨7285949, 35948160⟩ (.splitA0 ⟨83624379, 511262720⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨63855, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108858, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨278167, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneRho .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef) .pruneDef) (.splitA0 ⟨3241255, 9586176⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨12316769, 31953920⟩ .pruneDef .keep))))), ⟨12316769, 31953920⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30820, 65536⟩), (⟨0, 65536⟩, ⟨15555, 65536⟩), (⟨0, 65536⟩, ⟨30067, 65536⟩), ⟨108858, 100000⟩, (some ⟨(.splitA0 ⟨78438371, 191723520⟩ .pruneDef (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨53804833, 127815680⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneDef .keep)))), ⟨53804833, 127815680⟩, ⟨648251, 1497840⟩, ⟨662359, 1198272⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨63795, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108238, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨277008, 100000⟩⟩), (some ⟨(.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨7130761, 47930880⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨18799279, 95861760⟩ .pruneRho .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3241255, 9586176⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨18799279, 95861760⟩, ⟨1944753, 7988480⟩, ⟨0, 1⟩, ⟨662359, 4493520⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨8427263, 38344704⟩ .pruneRho .pruneDef))))
    (.split 1 ⟨11, 256⟩
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65227, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65410, 65536⟩, ⟨0, 1⟩), ⟨111481, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 71896320⟩ .pruneRho .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 23965440⟩ .pruneRho .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 71896320⟩, ⟨3788837, 8987040⟩, ⟨662359, 4493520⟩, ⟨662359, 1123380⟩, ⟨283802, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨662359, 1797408⟩ .pruneRho .pruneDef) (.splitA1 ⟨662359, 1797408⟩ .pruneDef (.splitA0 ⟨18944185, 57517056⟩ .pruneDef (.splitA1 ⟨8610667, 17974080⟩ .pruneDef (.splitA0 ⟨71987903, 191723520⟩ .pruneDef .keep))))), ⟨71987903, 191723520⟩, ⟨3788837, 8987040⟩, ⟨8610667, 17974080⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30510, 65536⟩), (⟨0, 65536⟩, ⟨15594, 65536⟩), (⟨0, 65536⟩, ⟨30251, 65536⟩), ⟨111481, 100000⟩, (some ⟨(.splitA0 ⟨458449277, 1150341120⟩ .pruneDef (.splitA1 ⟨19208411, 35948160⟩ .pruneDef (.splitA0 ⟨314473471, 766894080⟩ .pruneDef (.splitA1 ⟨40403899, 71896320⟩ .pruneDef .keep)))), ⟨314473471, 766894080⟩, ⟨3788837, 8987040⟩, ⟨40403899, 71896320⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65391, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65424, 65536⟩, ⟨0, 1⟩), ⟨110604, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 11982720⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 3994240⟩ .keep .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 35948160⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 35948160⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 11982720⟩, ⟨648251, 1497840⟩, ⟨5198203, 35948160⟩, ⟨5198203, 8987040⟩, ⟨284609, 100000⟩⟩), none⟩] ((.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨5198203, 14379264⟩ (.splitA0 ⟨7130761, 47930880⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef))))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66805, 65536⟩, ⟨0, 1⟩), (⟨64658, 65536⟩, ⟨0, 1⟩), (⟨65217, 65536⟩, ⟨0, 1⟩), ⟨110695, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep) (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨662359, 4493520⟩, ⟨662359, 1123380⟩, ⟨277981, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2396544⟩ (.splitA1 ⟨662359, 1797408⟩ .pruneDef .pruneDef) (.splitA1 ⟨662359, 1797408⟩ .pruneDef (.splitA0 ⟨8427263, 23965440⟩ .pruneDef (.splitA1 ⟨8610667, 17974080⟩ .pruneDef (.splitA0 ⟨18799279, 47930880⟩ .pruneDef .keep))))), ⟨18799279, 47930880⟩, ⟨648251, 1497840⟩, ⟨8610667, 17974080⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66255, 65536⟩, ⟨132, 65536⟩), (⟨0, 65536⟩, ⟨15534, 65536⟩), (⟨65217, 65536⟩, ⟨0, 65536⟩), ⟨110695, 100000⟩, (some ⟨(.splitA0 ⟨39543311, 95861760⟩ .pruneDef (.splitA1 ⟨19208411, 35948160⟩ .pruneDef (.splitA0 ⟨16206275, 38344704⟩ (.splitA1 ⟨40403899, 71896320⟩ .pruneDef .keep) (.splitA1 ⟨40403899, 71896320⟩ .pruneDef .keep)))), ⟨39543311, 95861760⟩, ⟨648251, 1497840⟩, ⟨40403899, 71896320⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04234_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04234Box n6Chunk04234Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04235Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩

def n6Chunk04235Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66452, 65536⟩, ⟨0, 1⟩), (⟨65367, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109105, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep) (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨648251, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 3994240⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨274619, 100000⟩⟩), none⟩] ((.splitA0 ⟨7130761, 23965440⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨11020267, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨662359, 2246760⟩ .pruneDef .pruneDef))))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66797, 65536⟩, ⟨0, 1⟩), (⟨65137, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111417, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 3994240⟩, ⟨648251, 1497840⟩, ⟨662359, 4493520⟩, ⟨662359, 1123380⟩, ⟨275363, 100000⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk04235_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04235Box n6Chunk04235Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04236Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk04236Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩
    (.split 1 ⟨19, 512⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64907, 65536⟩, ⟨0, 1⟩), (⟨65526, 65536⟩, ⟨0, 1⟩), ⟨114329, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .pruneRho .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 23965440⟩, ⟨3788837, 8987040⟩, ⟨662359, 2246760⟩, ⟨662359, 1123380⟩, ⟨291299, 100000⟩⟩), (some ⟨(.splitA0 ⟨41677207, 143792640⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨11366511, 31953920⟩ .pruneDef (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨223541383, 575170560⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneDef (.splitA0 ⟨155342317, 383447040⟩ .pruneDef .keep))))))), ⟨155342317, 383447040⟩, ⟨3788837, 8987040⟩, ⟨662359, 1198272⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30479, 65536⟩), (⟨0, 65536⟩, ⟨15594, 65536⟩), (⟨0, 65536⟩, ⟨30304, 65536⟩), ⟨114329, 100000⟩, (some ⟨(.splitA0 ⟨950998087, 2300682240⟩ .pruneDef (.splitA1 ⟨20533129, 35948160⟩ .pruneDef (.splitA0 ⟨640313453, 1533788160⟩ (.splitA1 ⟨4636513, 7988480⟩ .pruneDef (.splitA0 ⟨3822936533, 9202728960⟩ .pruneDef .keep)) (.splitA1 ⟨4636513, 7988480⟩ .pruneDef .keep)))), ⟨3822936533, 9202728960⟩, ⟨3788837, 8987040⟩, ⟨4636513, 7988480⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64907, 65536⟩, ⟨0, 1⟩), (⟨65511, 65536⟩, ⟨0, 1⟩), ⟨114470, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 35948160⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 23965440⟩ .pruneRho .keep)))) (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨26521859, 71896320⟩ .pruneRho .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 23965440⟩, ⟨3788837, 8987040⟩, ⟨662359, 2246760⟩, ⟨662359, 1123380⟩, ⟨294239, 100000⟩⟩), none⟩] (.pruneDef)))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65615, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65512, 65536⟩, ⟨0, 1⟩), ⟨113466, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 5991360⟩, ⟨648251, 1497840⟩, ⟨5198203, 17974080⟩, ⟨5198203, 8987040⟩, ⟨287060, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 2396544⟩ .pruneDef (.splitA1 ⟨5198203, 11982720⟩ .pruneDef (.splitA0 ⟨8427263, 23965440⟩ .pruneDef (.splitA1 ⟨36387421, 71896320⟩ .pruneDef (.splitA0 ⟨18799279, 47930880⟩ .pruneDef (.splitA1 ⟨5198203, 9586176⟩ .pruneDef (.splitA0 ⟨39543311, 95861760⟩ .pruneDef .keep))))))), ⟨39543311, 95861760⟩, ⟨648251, 1497840⟩, ⟨5198203, 9586176⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨30505, 65536⟩), (⟨0, 65536⟩, ⟨15591, 65536⟩), (⟨0, 65536⟩, ⟨30298, 65536⟩), ⟨113466, 100000⟩, (some ⟨(.splitA0 ⟨16206275, 38344704⟩ .pruneDef (.splitA1 ⟨161144293, 287585280⟩ .pruneDef (.splitA0 ⟨164007503, 383447040⟩ .pruneDef (.splitA1 ⟨36387421, 63907840⟩ .pruneDef .keep)))), ⟨164007503, 383447040⟩, ⟨648251, 1497840⟩, ⟨36387421, 63907840⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk04236_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04236Box n6Chunk04236Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04237Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk04237Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩
    (.split 1 ⟨19, 512⟩
      (.split 0 ⟨498467, 1198272⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65849, 65536⟩, ⟨0, 1⟩), (⟨65223, 65536⟩, ⟨0, 1⟩), (⟨65560, 65536⟩, ⟨0, 1⟩), ⟨118180, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨498467, 1597696⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3489269, 9586176⟩ .pruneRho .keep))))), ⟨3489269, 9586176⟩, ⟨498467, 1198272⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨301213, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65852, 65536⟩, ⟨0, 1⟩), (⟨65220, 65536⟩, ⟨0, 1⟩), (⟨65565, 65536⟩, ⟨0, 1⟩), ⟨117687, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨699805, 2396544⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨699805, 1597696⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨699805, 1597696⟩, ⟨699805, 1198272⟩, ⟨301266, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64907, 65536⟩, ⟨0, 1⟩), (⟨65576, 65536⟩, ⟨0, 1⟩), ⟨117387, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨297045, 100000⟩⟩), none⟩] (.pruneDef)))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66177, 65536⟩, ⟨0, 1⟩), (⟨64895, 65536⟩, ⟨0, 1⟩), (⟨65581, 65536⟩, ⟨0, 1⟩), ⟨116319, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .pruneRho .keep)) (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2396544⟩, ⟨648251, 1497840⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨290009, 100000⟩⟩), (some ⟨(.splitA0 ⟨8427263, 23965440⟩ .pruneDef (.splitA1 ⟨36387421, 71896320⟩ .pruneRho (.splitA0 ⟨18799279, 47930880⟩ .pruneDef (.splitA1 ⟨5198203, 9586176⟩ .pruneDef (.splitA0 ⟨39543311, 95861760⟩ .pruneDef (.splitA1 ⟨161144293, 287585280⟩ .pruneDef (.splitA0 ⟨16206275, 38344704⟩ .pruneDef .keep))))))), ⟨16206275, 38344704⟩, ⟨648251, 1497840⟩, ⟨161144293, 287585280⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65719, 65536⟩, ⟨110, 65536⟩), (⟨0, 65536⟩, ⟨15591, 65536⟩), (⟨65581, 65536⟩, ⟨0, 65536⟩), ⟨116319, 100000⟩, (some ⟨(.splitA0 ⟨164007503, 383447040⟩ (.splitA1 ⟨36387421, 63907840⟩ .pruneDef (.splitA0 ⟨326070253, 766894080⟩ (.splitA1 ⟨660171781, 1150341120⟩ .pruneDef (.splitA0 ⟨650195753, 1533788160⟩ .keep .keep)) (.splitA1 ⟨660171781, 1150341120⟩ .pruneDef (.splitA0 ⟨654085259, 1533788160⟩ .keep .keep)))) (.splitA1 ⟨36387421, 63907840⟩ .pruneDef (.splitA0 ⟨329959759, 766894080⟩ (.splitA1 ⟨660171781, 1150341120⟩ .pruneDef (.splitA0 ⟨131594953, 306757632⟩ .keep .keep)) (.splitA1 ⟨660171781, 1150341120⟩ (.splitA0 ⟨661864271, 1533788160⟩ .keep .keep) (.splitA0 ⟨661864271, 1533788160⟩ .keep .keep))))), ⟨16206275, 38344704⟩, ⟨648251, 1497840⟩, ⟨36387421, 63907840⟩, ⟨5198203, 8987040⟩, ⟨290009, 100000⟩⟩), (some ⟨(.splitA0 ⟨164007503, 383447040⟩ .pruneDef (.splitA1 ⟨660171781, 1150341120⟩ .pruneDef (.splitA0 ⟨329959759, 766894080⟩ .pruneDef (.splitA1 ⟨88369451, 153378816⟩ .pruneDef (.splitA0 ⟨661864271, 1533788160⟩ .pruneDef (.splitA1 ⟨2656281733, 4601364480⟩ .pruneDef .keep)))))), ⟨661864271, 1533788160⟩, ⟨648251, 1497840⟩, ⟨2656281733, 4601364480⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65719, 65536⟩, ⟨110, 65536⟩), (⟨0, 65536⟩, ⟨15591, 65536⟩), (⟨65581, 65536⟩, ⟨0, 65536⟩), ⟨116319, 100000⟩, (some ⟨(.splitA0 ⟨265134659, 613515264⟩ (.splitA1 ⟨1772587223, 3067576320⟩ .pruneDef (.splitA0 ⟨2649401837, 6135152640⟩ (.splitA1 ⟨10640721541, 18405457920⟩ .pruneDef (.splitA0 ⟨5296858921, 12270305280⟩ .pruneDef .keep)) (.splitA1 ⟨10640721541, 18405457920⟩ .pruneDef (.splitA0 ⟨5300748427, 12270305280⟩ .keep .keep)))) (.splitA1 ⟨1772587223, 3067576320⟩ (.splitA0 ⟨2653291343, 6135152640⟩ .pruneDef (.splitA1 ⟨2126065027, 3681091584⟩ .pruneDef (.splitA0 ⟨5308527439, 12270305280⟩ .pruneDef .keep))) (.splitA0 ⟨2653291343, 6135152640⟩ (.splitA1 ⟨10640721541, 18405457920⟩ (.splitA0 ⟨5304637933, 12270305280⟩ .keep .keep) (.splitA0 ⟨5304637933, 12270305280⟩ .keep .keep)) (.splitA1 ⟨10640721541, 18405457920⟩ (.splitA0 ⟨5308527439, 12270305280⟩ .keep .keep) (.splitA0 ⟨5308527439, 12270305280⟩ .keep .keep))))), ⟨5296858921, 12270305280⟩, ⟨648251, 1497840⟩, ⟨2126065027, 3681091584⟩, ⟨5198203, 8987040⟩, ⟨290009, 100000⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk04237_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04237Box n6Chunk04237Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04238Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk04238Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.split 0 ⟨3788837, 8987040⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64967, 65536⟩, ⟨0, 1⟩), (⟨65469, 65536⟩, ⟨0, 1⟩), ⟨114717, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 17974080⟩, ⟨3788837, 8987040⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨292492, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66177, 65536⟩, ⟨0, 1⟩), (⟨64973, 65536⟩, ⟨0, 1⟩), (⟨65483, 65536⟩, ⟨0, 1⟩), ⟨113830, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 5991360⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 3994240⟩ .pruneRho .keep)))) (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 3994240⟩, ⟨648251, 1497840⟩, ⟨5198203, 17974080⟩, ⟨5198203, 8987040⟩, ⟨293091, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨3788837, 8987040⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66165, 65536⟩, ⟨0, 1⟩), (⟨64907, 65536⟩, ⟨0, 1⟩), (⟨65543, 65536⟩, ⟨0, 1⟩), ⟨117457, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨3788837, 11982720⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨3788837, 11982720⟩, ⟨3788837, 8987040⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨295147, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66177, 65536⟩, ⟨0, 1⟩), (⟨64895, 65536⟩, ⟨0, 1⟩), (⟨65558, 65536⟩, ⟨0, 1⟩), ⟨116550, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨5198203, 17974080⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨5198203, 11982720⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 1997120⟩, ⟨648251, 1497840⟩, ⟨5198203, 11982720⟩, ⟨5198203, 8987040⟩, ⟨295540, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04238_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04238Box n6Chunk04238Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04239Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk04239Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66805, 65536⟩, ⟨0, 1⟩), (⟨64959, 65536⟩, ⟨0, 1⟩), (⟨65262, 65536⟩, ⟨0, 1⟩), ⟨113730, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2995680⟩, ⟨648251, 1497840⟩, ⟨662359, 2246760⟩, ⟨662359, 1123380⟩, ⟨276700, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 1997120⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨4537757, 11982720⟩ .pruneDef (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨648251, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneDef (.splitA0 ⟨20095781, 47930880⟩ .pruneDef .keep))))))), ⟨20095781, 47930880⟩, ⟨648251, 1497840⟩, ⟨662359, 1198272⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66546, 65536⟩, ⟨62, 65536⟩), (⟨0, 65536⟩, ⟨15607, 65536⟩), (⟨65262, 65536⟩, ⟨0, 65536⟩), ⟨113730, 100000⟩, (some ⟨(.splitA0 ⟨13613271, 31953920⟩ .pruneDef (.splitA1 ⟨20533129, 35948160⟩ .pruneDef (.splitA0 ⟨82327877, 191723520⟩ (.splitA1 ⟨4636513, 7988480⟩ .pruneDef (.splitA0 ⟨164007503, 383447040⟩ .pruneDef .keep)) (.splitA1 ⟨4636513, 7988480⟩ .pruneDef .keep)))), ⟨164007503, 383447040⟩, ⟨648251, 1497840⟩, ⟨4636513, 7988480⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66805, 65536⟩, ⟨0, 1⟩), (⟨64831, 65536⟩, ⟨0, 1⟩), (⟨65441, 65536⟩, ⟨0, 1⟩), ⟨116166, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 1997120⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨278556, 100000⟩⟩), (some ⟨(.splitA0 ⟨4537757, 11982720⟩ .pruneDef (.splitA1 ⟨4636513, 8987040⟩ .pruneRho (.splitA0 ⟨648251, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneDef (.splitA0 ⟨20095781, 47930880⟩ .pruneDef (.splitA1 ⟨20533129, 35948160⟩ .pruneDef .keep)))))), ⟨20095781, 47930880⟩, ⟨648251, 1497840⟩, ⟨20533129, 35948160⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66440, 65536⟩, ⟨88, 65536⟩), (⟨0, 65536⟩, ⟨15576, 65536⟩), (⟨65441, 65536⟩, ⟨0, 65536⟩), ⟨116166, 100000⟩, (some ⟨(.splitA0 ⟨13613271, 31953920⟩ (.splitA1 ⟨4636513, 7988480⟩ .pruneDef (.splitA0 ⟨16206275, 38344704⟩ .pruneDef (.splitA1 ⟨84119593, 143792640⟩ .pruneDef (.splitA0 ⟨162711001, 383447040⟩ .pruneDef .keep)))) (.splitA1 ⟨4636513, 7988480⟩ .pruneDef (.splitA0 ⟨82327877, 191723520⟩ (.splitA1 ⟨84119593, 143792640⟩ .pruneDef .keep) (.splitA1 ⟨84119593, 143792640⟩ (.splitA0 ⟨11020267, 25563136⟩ .pruneDef .keep) .keep)))), ⟨162711001, 383447040⟩, ⟨648251, 1497840⟩, ⟨4636513, 7988480⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk04239_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04239Box n6Chunk04239Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04240Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk04240Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66470, 65536⟩, ⟨0, 1⟩), (⟨65535, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111128, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨648251, 2396544⟩ .pruneRho .keep) (.splitA0 ⟨648251, 2396544⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 2995680⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨260332, 100000⟩⟩), (some ⟨(.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨662359, 2246760⟩ .pruneRho .pruneDef) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneDef .pruneDef) (.splitA0 ⟨4537757, 11982720⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef .keep)))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15650, 65536⟩), (⟨0, 65536⟩, ⟨15745, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨111128, 100000⟩, (some ⟨(.splitA0 ⟨648251, 1597696⟩ (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨18799279, 47930880⟩ .pruneDef (.splitA1 ⟨662359, 1198272⟩ .pruneDef (.splitA0 ⟨38246809, 95861760⟩ .pruneDef .keep)))) (.splitA1 ⟨4636513, 8987040⟩ .pruneDef (.splitA0 ⟨20095781, 47930880⟩ (.splitA1 ⟨662359, 1198272⟩ .pruneDef .keep) (.splitA1 ⟨662359, 1198272⟩ .pruneDef .keep)))), ⟨38246809, 95861760⟩, ⟨648251, 1497840⟩, ⟨662359, 1198272⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.split 1 ⟨13, 128⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66805, 65536⟩, ⟨0, 1⟩), (⟨65050, 65536⟩, ⟨0, 1⟩), (⟨65404, 65536⟩, ⟨0, 1⟩), ⟨115031, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 1997120⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨277231, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66805, 65536⟩, ⟨0, 1⟩), (⟨65326, 65536⟩, ⟨0, 1⟩), (⟨65436, 65536⟩, ⟨0, 1⟩), ⟨116910, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk04240_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04240Box n6Chunk04240Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04241Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩

def n6Chunk04241Tree : CellTree5To9 :=
  .split 2 ⟨7, 32⟩
    (.split 2 ⟨11, 64⟩
      (.split 1 ⟨1, 256⟩
        (.pruneTangent [])
        (.split 0 ⟨3788837, 8987040⟩
          (.pruneTangent [])
          (.pruneTangent [])))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk04241_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04241Box n6Chunk04241Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04242Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 8⟩, ⟨7, 32⟩⟩

def n6Chunk04242Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩
    (.split 2 ⟨11, 64⟩
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneTangent []))
    (.split 2 ⟨11, 64⟩
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneTangent []))

theorem n6Chunk04242_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04242Box n6Chunk04242Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04243Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨7, 32⟩, ⟨5, 16⟩⟩

def n6Chunk04243Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk04243_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04243Box n6Chunk04243Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04244Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩

def n6Chunk04244Tree : CellTree5To9 :=
  .split 2 ⟨7, 32⟩
    (.split 2 ⟨11, 64⟩
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk04244_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04244Box n6Chunk04244Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04245Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨5, 16⟩, ⟨1, 2⟩⟩

def n6Chunk04245Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk04245_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04245Box n6Chunk04245Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04246Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 8⟩, ⟨7, 32⟩⟩

def n6Chunk04246Tree : CellTree5To9 :=
  .split 2 ⟨11, 64⟩
    (.split 1 ⟨11, 256⟩
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.split 0 ⟨3788837, 8987040⟩
        (.pruneTangent [])
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk04246_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04246Box n6Chunk04246Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04247Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨7, 32⟩⟩

def n6Chunk04247Tree : CellTree5To9 :=
  .split 2 ⟨11, 64⟩
    (.pruneTangent [])
    (.pruneTangent [])

theorem n6Chunk04247_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04247Box n6Chunk04247Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04248Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨7, 32⟩, ⟨5, 16⟩⟩

def n6Chunk04248Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk04248_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04248Box n6Chunk04248Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04249Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩

def n6Chunk04249Tree : CellTree5To9 :=
  .split 2 ⟨7, 32⟩
    (.pruneTangent [])
    (.pruneTangent [])

theorem n6Chunk04249_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04249Box n6Chunk04249Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04250Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 2⟩⟩

def n6Chunk04250Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk04250_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04250Box n6Chunk04250Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04251Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk04251Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 1 ⟨11, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66355, 65536⟩, ⟨0, 1⟩), (⟨66280, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨114164, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))) (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 1997120⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨314643, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk04251_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04251Box n6Chunk04251Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04252Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩

def n6Chunk04252Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 2 ⟨7, 512⟩
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66371, 65536⟩, ⟨0, 1⟩), (⟨66242, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨114597, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))) (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .keep .keep))))), ⟨648251, 1997120⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨314794, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66387, 65536⟩, ⟨0, 1⟩), (⟨66205, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨114886, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))) (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk04252_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04252Box n6Chunk04252Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04253Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk04253Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 1 ⟨11, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66422, 65536⟩, ⟨0, 1⟩), (⟨66132, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨115175, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))) (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk04253_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04253Box n6Chunk04253Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04254Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 16⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩

def n6Chunk04254Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk04254_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04254Box n6Chunk04254Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04255Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩

def n6Chunk04255Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 2 ⟨7, 128⟩
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66499, 65536⟩, ⟨0, 1⟩), (⟨65993, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨115898, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 4493520⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))) (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep) (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨662359, 4493520⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66567, 65536⟩, ⟨0, 1⟩), (⟨65887, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨117488, 100000⟩, (some ⟨(.splitA0 ⟨648251, 2995680⟩ .pruneRho (.splitA1 ⟨662359, 2246760⟩ .pruneRho (.splitA0 ⟨648251, 1997120⟩ .pruneRho (.splitA1 ⟨662359, 1497840⟩ .pruneRho (.splitA0 ⟨4537757, 11982720⟩ .pruneRho .keep))))), ⟨4537757, 11982720⟩, ⟨648251, 1497840⟩, ⟨662359, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk04255_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04255Box n6Chunk04255Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04256Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk04256Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.pruneTangent [])
    (.pruneTangent [])

theorem n6Chunk04256_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04256Box n6Chunk04256Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04257Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 16⟩, ⟨1, 2⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk04257Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk04257_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04257Box n6Chunk04257Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04258Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n6Chunk04258Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩
    (.pruneTangent [])
    (.pruneTangent [])

theorem n6Chunk04258_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04258Box n6Chunk04258Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04259Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk04259Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102165, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨7879681, 28758528⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7879681, 28758528⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102165, 100000⟩ 195994947722744587251090739228502302397871181770451277402578486256634813234464648170479074436890758316323929039074304552217110911106214818972521970243628284129850360403104826990904295707644253115448574195517773289863455318084278218547668742986092916979654248905288978277618305597346499236963631684726030121003426035387975099210389097161817113269301201656484359516526694162841685537075772898661755309219344117083820966255531620454120361807017848)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101798, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ (.splitA0 ⟨3990175, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3990175, 14379264⟩, ⟨0, 1⟩, ⟨10094399, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨101798, 100000⟩ 195994947722744587251090739228502302397871181770451277402578486256634813234464648170479074436890758316323929039074304552217110911106214818972521970243628284129850360403104826990904295707644253115448574195517773289863455318084278218547668742986092915519673251266186508312443391773253275271130509365186852335661820307619921592433625415269717491710453272490945295966316354742456174696935613457810132998110803876445525170970747593934378842893809528)

theorem n6Chunk04259_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04259Box n6Chunk04259Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04260Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk04260Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101992, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨3990175, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3990175, 14379264⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102175, 100000⟩ 28923749123052416752411187187902622969656018496541663359570775769617232363588413843353501903547802234248032197827436767474819277181872044121382277415192262718954779686804252660436425138911238500028474097222012721146477708189433433398353412521203321448727932902504880734032004684993541262665718772090041459279119500099442979123481006817039141449583710700794526247356167301899697966977780848805779977883374586368499195572699717875798994093891767260212068975086368632

theorem n6Chunk04260_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04260Box n6Chunk04260Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04261Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk04261Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102248, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨7879681, 28758528⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7879681, 28758528⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102520, 100000⟩ 28923749123052416752411187187902622969656018496541663359570775769617232363588413843353501903547802234248032197827436767474819277181872044121382277415192262718954779686804252660436425138911238500028474097222012721146477708189433433398353412521203321448725220644930644854015332599467136319821792445426307839592349365183280347631640571841451987670345051187404291050832326605692751066395217237454094429015613602844187900627639947961454236274081230030199430025632511864)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101890, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ (.splitA0 ⟨3990175, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3990175, 14379264⟩, ⟨0, 1⟩, ⟨10094399, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102028, 100000⟩ 28923749123052416752411187187902622969656018496541663359570775769617232363588413843353501903547802234248032197827436767474819277181872044121382277415192262718954779686804252660436425138911238500028474097222012721146477708189433433398353412521203321448725302834554106547278384190052101198320082421312028436578224228554886959164505636252719292505913637558350379057388421100186735395668050607412486885748041823802875655702070054884649536304337732732730460895547193208)

theorem n6Chunk04261_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04261Box n6Chunk04261Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04262Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk04262Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102062, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨3990175, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3990175, 14379264⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102381, 100000⟩ 629903475956460453728802331450800964804094116967116331450545331755939577869301107527749355035530460470496724073993997571261744435348100153790238163381431442929029015480738643089551337631606633919736491111318363508536326668359370611242038204160979101469559833111545464223692537995332912887858203767201036739939016623096071410246746229509936975562168708123536595740019101225176377833511689996267323854364359089220794417066754923793305607950302781360497360375972300228209045676668166316975489013431525668728

theorem n6Chunk04262_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04262Box n6Chunk04262Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04263Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04263Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101011, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ (.splitA0 ⟨1022711, 3594816⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 3594816⟩, ⟨0, 1⟩, ⟨999373, 3594816⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨101011, 100000⟩ 39368967247278778358050145715675060300255882310444770715659083234746223616831319220484334689720653779406045254624624848203859027209256259611889885211339465183064313467546178776082249095833908866168030366334375525756735583638829869907779868167816775274116548586362997124314366830861215803645967303247378466758965484487340081556594732407387971775500240885227708147168316581250034229948847939106615113483385074033091285770878867548623112624567259631158856334816448981265402628632163983613092173104239048568

theorem n6Chunk04263_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04263Box n6Chunk04263Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04264Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04264Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102133, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102448, 100000⟩ 629903475956460453728802331450800964804094116967116331450545331755939577869301107527749355035530460470496724073993997571261744435348100153790238163381431442929029015480738643089551337631606633919736491111318363508536326668359370611242038204160979101469559833111545464223692537995332912887858203767201036739939016622539132858290912841556009224706343606762865241315039015849792446023244983063838694160804725241424412233129702340602852949967952070359329619565032705977895816709433755242153875401106766919544)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102340, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102601, 100000⟩ 92957345696871071281356790541296072869024705658947408217575688024219385238682681752122932285345188366428116894575442072197260190763097153014565730498132304975672563645502760970555925334103202805707018165656563324654516996464612719657670088442013765432799083184693076970642460442827119675389575102271154001649336700800957171542072578812617512406237929686285203221639253727881477209895390649404970798839397603688944817676068781629140369981117132730710025314930834741035014720206995696095280567644435499843986432278885981189752)

theorem n6Chunk04264_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04264Box n6Chunk04264Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04265Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04265Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101445, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨101734, 100000⟩, (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 4793088⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ (.splitA1 ⟨999373, 3195392⟩ .keep (.splitA0 ⟨1022711, 23965440⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨999373, 4793088⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef) (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 4793088⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ (.splitA1 ⟨999373, 3195392⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 4793088⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef) (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨101878, 100000⟩ 39368967247278778358050145715675060300255882310444770715659083234746223616831319220484334689720653779406045254624624848203859027209256258485663580928061245066854330462137513877264024726313776096977059110632912920453180547715565984493814995435689791400229999944568885566334953280377896428937682546659936225544959918969212410328700798343836014400640767369024473767333724376209191065225633016139014128389139269403693486567165711099223575740753123956606206930628262665889791010526457887155178023223909906040

theorem n6Chunk04265_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04265Box n6Chunk04265Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04266Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04266Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101933, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨3990175, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3990175, 14379264⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102211, 100000⟩ 92957345696871071281356790541296072869024705658947408217575688024219385238682681752122932285345188366428116894575442072197260190763097153014565730498132304975672563645502760970555925334103199328462783799228789174634860396741659494713421943175966409222444579983175626111509735862453818539877946666235837816719167090887218103399999962992241755445285112091005266799442273644285886082969120932352572930864706691640854626468390256344625285491628964018634778236415519706652461727476220064900357259451726251683410248966307101243000)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102137, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102634, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 11982720⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 11982720⟩ (.splitA0 ⟨5586245, 19172352⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 19172352⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨5586245, 38344704⟩ (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨5586245, 76689408⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 51126272⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 25563136⟩ (.splitA1 ⟨849589, 11982720⟩ .keep (.splitA0 ⟨27931225, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 11982720⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 19172352⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102703, 100000⟩ 629903475956460453728802331450800964804094116967116331450545331755939577869301107527749355035530460470496724073993997571261744435348100153790238163381431442929029015480738643089551337631606633919736491111318363508536326668359370611242038204160979101469502555303708514301283722032331593764297986781971578961537930414455019857843509030582292887322321937067079884915537161942911032703943102264942016258114020565964619814390665580262618175459656224635383214230686406069590038098285685128844024719866190067320)

theorem n6Chunk04266_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04266Box n6Chunk04266Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04267Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04267Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102095, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102363, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨7646301, 31953920⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102363, 100000⟩ 13718082926732212189302515248698349562688061901147423185604050366795668273146161294986822390804033890329613352230273379096340432536319731148984306638574574559943892276749493098082140626808147890925449403067149523396822851081810414537011748280034864077846340456753268086474775105810122599520743590880506102566221734156723289801011356739870887291137558784076595966958655368306178198435612139817193269784109184348463857879753252217771203784158287670026190223496375984094329380542163768860917400915572979389106977349513067983860864215636706237838968

theorem n6Chunk04267_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04267Box n6Chunk04267Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04268Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04268Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101300, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨101445, 100000⟩, (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 4793088⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ (.splitA1 ⟨999373, 3195392⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 4793088⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef) (.splitA1 ⟨999373, 9586176⟩ (.splitA0 ⟨7158977, 23965440⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7158977, 23965440⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7158977, 47930880⟩ (.splitA1 ⟨999373, 6390784⟩ .keep (.splitA0 ⟨7158977, 95861760⟩ (.splitA1 ⟨2998119, 12781568⟩ .keep (.splitA0 ⟨7158977, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨2998119, 12781568⟩ (.splitA0 ⟨7158977, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨999373, 6390784⟩ (.splitA0 ⟨7158977, 31953920⟩ (.splitA1 ⟨999373, 12781568⟩ .keep (.splitA0 ⟨7158977, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨999373, 12781568⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7158977, 23965440⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨101589, 100000⟩ 629903475956460453728802331450800964804094116967116331450545331755939577869301107527749355035530460470496724073993997571261744435348285035805618225024593970863851580224980105394010945751756380111866609222913078625748482026544595370156423876611108591992800574703073181651290578663034867014963297068693038373006467684997902454573191695456164220476036671020775289507249378226097741495515988784192041785768842891999504034026945635414872171844405896157480160442311155709792581148007600756828934172423235270264

theorem n6Chunk04268_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04268Box n6Chunk04268Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04269Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04269Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102411, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102760, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 7988480⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 7988480⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103026, 100000⟩ 857380182920763261831407203043646847668003868821713949100253147924729267071635080936676399425252118145600834514392086193521277033519983172284482204262245600236963431426128152433539796522424983599175147420031083213038398594651045805473103273576107768652272175954849076049403904880844750050917408829477651220935945637850029697641562238996002971347995296981852387535862763420883047025291021103896238386712261234986230386517273876248520908284719355621616405319799597771156361945037637787102247877207429157305676286150131979864058589877430906222200)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102487, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102926, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨5586245, 115034112⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ (.splitA0 ⟨39103715, 115034112⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨39103715, 115034112⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨39103715, 230068224⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨39103715, 460136448⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨39103715, 153378816⟩ (.splitA1 ⟨849589, 7988480⟩ .keep (.splitA0 ⟨195518575, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨39103715, 115034112⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103171, 100000⟩ 126526982465676808185139688963046449183988351825793274087065740702031345796819177548005479350861277198514456453918800356872633825069600662079330401596286520988792408220917590551545241464735852584144033485687422782838457291690660613665994058240963404544770994608122393389955737939925920809008511546451990687301754211811026962948449209265386104842022182320938520408281038644705781130758252040422809479314314942565661508618905391043796656290501030301751318904161583614270419208606507744039318174177825891617779408028235349123591472001819326232298383573990722801989240)

theorem n6Chunk04269_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04269Box n6Chunk04269Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04270Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04270Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101734, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102167, 100000⟩, (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 4793088⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ (.splitA1 ⟨999373, 3195392⟩ .keep (.splitA0 ⟨1022711, 23965440⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨999373, 4793088⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef) (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 6390784⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ .keep (.splitA1 ⟨2998119, 12781568⟩ (.splitA0 ⟨1022711, 7988480⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨999373, 6390784⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 12781568⟩ .keep (.splitA0 ⟨1022711, 4793088⟩ .keep .pruneDef)) (.splitA1 ⟨999373, 12781568⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102312, 100000⟩ 39368967247278778358050145715675060300255882310444770715659083234746223616831319220484334689720653779406045254624624848203859027209256258485663580928061245066854330462137527460249315220172268870491342703300698955391649865161063469690512273566617333818717205336652093126926863729117775099949185746487147801888973385244987329968486669505214180079414823479221610130197136004216996609495026867141293972871265953095489032377601316935276103789414893725614760517440602707024088085208313917842761565834841650808

theorem n6Chunk04270_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04270Box n6Chunk04270Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04271Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk04271Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102741, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103082, 100000⟩ 857380182920763261831407203043646847668003868821713949100253147924729267071635080936676399425252118145600834514392086193521277033519983172284482204262245600236963431426128152433539796522424983599175147420031083213038398594651045805473103273576107768652272175954849076049403904880844750050917523385093325120780763264469574012598370902547082639504908211002973596895115076942144239848262048168120257984798861338664092021218717884409284995527009235352149115293961625803983392552437727651254601473381855354456634539294497898070470887960708329731704

theorem n6Chunk04271_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04271Box n6Chunk04271Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04272Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk04272Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103104, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103596, 100000⟩ 39368967247278778358050145715675060300255882310444770715659083234746223616831319220484334689720655315345737506595433620632814100433218562370922792083556372840280085258136298726062609974219403694760336775914852671112808006383584879975567107616503910870941132552603299246399660862999001572923809444827884420821638465286222484579602957124392372604693880039317698643195783352936863248335504968781697837747745020417310790459813315180019682040534266232552330186762929823663761693806792209367789571611913844600

theorem n6Chunk04272_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04272Box n6Chunk04272Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04273Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk04273Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103631, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104288, 100000⟩ 10078455615303367259660837303212815436865505871473861303208725308095033245908819987090902930513689374131322355961024902577930848044132655331454630947303233789096130486072787450355298561684268423593263518355286448595747016279319084576120316406923776350010362434423907822689335195135793832055576260178522705888237319009503383950099376676096972672580046620182550177222302358911760065081725717538894586780936294342061321348079740640069412307009130534594627629162236469307649388932200152583269280938300739647096)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103262, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 71896320⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103964, 100000⟩ 5809834106054441955084799408831004554314044103684213013598480501513711577417667609507683267834074499566448630905485369574319156801744363482555018987355704081910854219814200031444272877369672935362856726574268165473990844822914449234934517805866847133891246184452927500594348728061855409217719647075253052164601190899402828948748592429826037479906818747947893353437338025798491594634926185116128805219328173479767607114465140332278644520742206031651789154093815163441162589305455201518462371302384559565031600791391770736248)

theorem n6Chunk04273_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04273Box n6Chunk04273Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04274Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩

def n6Chunk04274Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102023, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102340, 100000⟩ 39368967247278778358050145715675060300255882310444770715659083234746223616831319220484334689720653779406045254624624848203859027209256258485663580928061245066854330462137513877264024726313776096977059110632912920453180547715565984493814995435689791400229999944568885566334565150854821251703895448188087391057995133498816632705539991824075367538122393932548063294268195717896903318360394970643253965175057547794839882297911216723170540430966969975812751915916419024813399893750480128733778929383430911608)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102294, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) (.splitA1 ⟨999373, 7189632⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102908, 100000⟩ 5809834106054441955084799408831004554314044103684213013598480501513711577417667609507683267834074499566448630905485369574319156801744363482555018987355704081910854219814206044928754734207990314035288899374036410761025080027224279643297329495838994157762111120325504181853420544840259102651031153573610385638354721295277604214096035311777025910977127652075292809818637495742040349858277685233197172774157335007034010328107574228124372950411857273020413557684986751738211692448535812906393227290267056456068693341618962921080)

theorem n6Chunk04274_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04274Box n6Chunk04274Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04275Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk04275Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102915, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103354, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨5586245, 115034112⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨5586245, 115034112⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ (.splitA0 ⟨39103715, 115034112⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨39103715, 115034112⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103431, 100000⟩ 18672086911704608097591264702701027967983198302760412989216100850935680065208407532633540834208018864457318753793384907861202057236018630899545283229665129599971391284380926982262834714616068569854871959666221174880380065755126000918483200109306024528953995153062586147042495649060644510331405905193746849890610222248524498242341384888806051952909757837536531310726531582063393923892183934565151944172855808422294866497428346370498599877827703479162611440647690974316529831782128039387569901824643962588367854286172531265662761036399913666153909688159194946761095411121640574912263800

theorem n6Chunk04275_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04275Box n6Chunk04275Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04276Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk04276Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103451, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104175, 100000⟩ 219489326827715395028840243979173593003008990418358770969664805868730692370338630082987661595611947785141767196843329084454729057156830531515626897060135049477130681853559886581167756390342915017925507160472468847266758442818003623660338171500792669536836219765839626168967172699644209404485492350218121208791758888550806416146378617247815217335902806422607243789778694937805534824249691259352151335685383072832022455460735843626522317287824474950751751677650049729307154385818673950920689205430326405070689257107254951672455909481329039599171192)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103104, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103847, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨10094399, 47930880⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨10094399, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 47930880⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨10094399, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨10094399, 63907840⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨30283197, 127815680⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨30283197, 127815680⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10094399, 63907840⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨10094399, 127815680⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨10094399, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104114, 100000⟩ 39368967247278778358050145715675060300255882310444770715659083234746223616831319220484334689720655315345737506595433620632814100433218562370922792083556372840280085258136298726062609974219403694760336775914852671112808006383584879975567107616503910870941132552603299246399272733475926396551837459529285971083831339979771207061042986034412247229893797031040648084860626646242256434750453867925722987157954531789091323362271097459774883133056613065554677241117691018559937232808576617754401789298735543928)

theorem n6Chunk04276_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04276Box n6Chunk04276Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04277Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk04277Tree : CellTree5To9 :=
  .split 2 ⟨25, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103809, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104395, 100000⟩, (some ⟨(.splitA0 ⟨55157767, 287585280⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨55157767, 575170560⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨55157767, 1150341120⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨55157767, 191723520⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ (.splitA0 ⟨386104369, 1150341120⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨386104369, 1150341120⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨386104369, 2300682240⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨386104369, 4601364480⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨386104369, 9202728960⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨386104369, 1533788160⟩ (.splitA1 ⟨849589, 7988480⟩ .keep (.splitA0 ⟨386104369, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨386104369, 1150341120⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104474, 100000⟩ 1487317531149937140501708648660737165904395290543158531481211008387510163818923242532011030049321436966921393592106725716191365955219048810617818630434983618016679979586214108097361578527350602470925084093487037280109236858415816496068018622839461384514362446590108056638272054046446100442363491543686198770976434444198743831307468565504117392601566776681323834162923763677902323759068591127747104760275369684650292644321851342920043534008015742060990906649536604370901097306685972650685331508482529672935552806232537093863032)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103978, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104749, 100000⟩, (some ⟨(.splitA0 ⟨55157767, 287585280⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨55157767, 575170560⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨55157767, 1150341120⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨55157767, 191723520⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ (.splitA0 ⟨386104369, 1150341120⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨386104369, 1150341120⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨386104369, 2300682240⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨386104369, 4601364480⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨386104369, 9202728960⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨386104369, 1533788160⟩ (.splitA1 ⟨849589, 7988480⟩ .keep (.splitA0 ⟨386104369, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨386104369, 1150341120⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104826, 100000⟩ 1487317531149937140501708648660737165904395290543158531481211008387510163818923242532011030049321436966921393592106725716191365955219076094387591011477312940118683744894608455690427053357995458204804926127798987413728858063377951279979131940555145694919427091126014061702120848323218487198104251373747292048759658097958880692890020400229661086258185656563347820470162549853641561984051842737416191835698332117306117681099883188864956923267355039337734350837402878100781502166740499471816325349216820419949750087967028215772792)

theorem n6Chunk04277_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04277Box n6Chunk04277Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04278Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk04278Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103341, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 71896320⟩ (.splitA0 ⟨5586245, 14379264⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104127, 100000⟩ 5809834106054441955084799408831004554314044103684213013598480501513711577417667609507683267834074499566448630905485369574319156801744363482555018987355704081910854219814204040433927448595217854477811508440780328998680334959121002840509725599181611816471822808367978621433729939247457871633775490603052533426707025519393026924159669736865274198600542045790192394437055732496066327233375508522959384904314463848598952265494564714853935068310020715479174430495592371841816839262350063244687720030160150519088110220849798674040

theorem n6Chunk04278_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04278Box n6Chunk04278Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04279Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk04279Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103903, 100000⟩ 2755513668658213305546575373771334898693492568036140170708811568032493079788758133290341333370986819331517967247994564562536364233450747312382247627118357295191452924278678010746370335312641246608133745716678579139957209736704032421294022229417702815296058312526652143097213647963372229345827769181191505164769988090742399009420993133669547545079031551080537031471732287839698397181981219831492660897582868671372954449627809980483398291458463207114423350719917169920595416071372279711201553493990797498454097133840221085950235744651255504347159893036363048176261022263728978160803618005842421177156204152)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103426, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 71896320⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104164, 100000⟩ 857380182920763261831407203043646847668003868821713949100253147924729267071635080936676399425252151595405245862771934318586089007910006903531316321034756779312528398100812935244596025723968786092823668397588357226908163259766994112878320758511458023451366175656472642839251335998703411903769416935894802558237901875497942538676594671883866373156688274764749773548565098424251280207280527386659263060726607265499816307791018357697545907866981970846191271784065866434260114456356362266704763165188783343138142977851619006300203174109959772010104)

theorem n6Chunk04279_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04279Box n6Chunk04279Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04280Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩

def n6Chunk04280Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102156, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) (.splitA1 ⟨999373, 7189632⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102805, 100000⟩ 126526982465676808185139688963046449183988351825793274087065740702031345796819177548005479350861282134834306788193541768951442971056903906046302194367262931977019270874412649922755106332092147071917268793705490824613212513497180786268787455089552734851257079125956547577573441960803462252356787286379928418785786058114847892128405795497689652236657106417506709744962847009711420225815743148354844289666636943086694438979378117387428785446777669181439520288518713057494791755453668662170020316660436798249013894548889826200914471133936647388870826393281776173151864)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102588, 100000⟩ 234413178313503848252622722451956924519837170308339103673047512396262176683927654101836082101069518980386354051966468969498862548617743609783049755637653995045153733812754064932832820210996340574880773403899395296090424084905496685840498463117799614155725862943390776063662766346868047897249420464500212577140776488565216102726855742605731529244279412792136030850529769790784878637964291694507256374860892440074373957802200339410006994633636697155260371506113747287286997886527011852244007323738149229881271381070794296394998470020263620075372370892635701185836104447680554240438527381812937844562079731565013846073842305689294178017521530488)

theorem n6Chunk04280_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04280Box n6Chunk04280Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04281Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04281Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104031, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104031, 100000⟩ 18672086911704608097591264702701027967983198302215305349317951678264151405212186680552733919272903013475107317311877948121672005403672567780952302633540050856389071161806557868740030851389228938298774506035576024151875700351809882842132855784695583328444036591136464784446803174151204417157477874235364466861858216486545868348095877915456709342511138290383106277425739563149390058066901272534258422441302244234755642462120804716717102579362880511338825430088945210544872394169295248724477292884162914167015640324525984815967829905056080530954605619993844049669296209085396456373581688)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103523, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 71896320⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104276, 100000⟩ 266774498862564504663453700438357538666155309914308223232035251700155063797696952500692010142246453743788427047271849154233772926885746872817067107009472856303772403118576070528911986185970326023345007440188888456444893165317233727989591440336467762366897195069904004524009638679177703290679221068108231278664966768515968910903548736509275079361527114509665251714060252589137410556725780423366216284164573621365223853365183849297348789749671045807918648902649791042875862575387998072)

theorem n6Chunk04281_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04281Box n6Chunk04281Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04282Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04282Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104318, 100000⟩ 32390907511213262895395760374539890991101018066457467146423198650648726185790759234071860851163279706949327205050337231994003631606324461709639543597087410712526080875985904482632889774578279057876423135305888298178924683362105340560694814635448227870926975366804511635947732214210121987362892891066085321544040789095191938608633737195638964328648018335554653291820703645663446950352135110388971661374533441788877581979746905832637448209352148639907707378321061047897721904912553658354525831520635329953699917980601872089105792522299593256101562033744036082705332088)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104465, 100000⟩ 705411499176502606219923295685461734065534097417251883701455761845008319886303490924199885666202019744249899904876400667337511698368246370686461184537914437441119276274182890206397020066756470547344823172644176032811651648586565705431488817349069043555452699057511918778180975068041387604666624600193780032225365606259464415768695025135980694352725916717742629607746101729707240326984055322004525178996766082360153708590832234590183746304212834787790604335796710313927064527138034127208516142008228983513961874218450741602403846386975190933481912912420821088149216174112113809337611224025889255657270245240)

theorem n6Chunk04282_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04282Box n6Chunk04282Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04283Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04283Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103987, 100000⟩ 18672086911704608097591264702701027967983198302215305349317951678264151405212186680552733919272903022011891280913934515164900305983006516418245328964005200184687905162513713706615255707677656777039847844878405505880738931544992031609332459615888513239182860056331056074767582078415076176045641141435573330081852441876264267433961796646099155062188880926082453680543281897788589324145349470824851608494920819814894284239968017369387884562595842751969592212886778946764561802209810690874509880930384938019739887049234465394017514049371180144048538150222179995240296197822159405153351544

theorem n6Chunk04283_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04283Box n6Chunk04283Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04284Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04284Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104031, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨7879681, 23965440⟩ .pruneDef (.splitA1 ⟨849589, 1997120⟩ .pruneDef (.splitA0 ⟨55157767, 143792640⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104031, 100000⟩, (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) (.splitA0 ⟨7879681, 23965440⟩ .pruneDef (.splitA1 ⟨849589, 1997120⟩ .pruneDef (.splitA0 ⟨55157767, 143792640⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104830, 100000⟩ 10078455615303367259660837303212815436865505871473861303208725308095033245908819987090902930513689374131322355961024902577930848044132655331454630947303233789096130486072787450355298561684268423593263518355286448595747016279319084576120316406923776350010362434423907822689335971394839982410043834997025430986288291655073809978412987984510024479333156573902144816389987330168898643142589096920508266358224720594793383032756967656652953796711082405699420571428396900208157718440196318774544972068006812678008)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104064, 100000⟩ 18672086911704608097591264702701027967983198302215305349317951678264151405212186680552733919272903022011891280913934515164900305983006516418245328964005200184687905162513707264417260736467483564212473346570796626963611396596982747599432634955041287901587281132073379273548464896342544813736186001456372284829657556488508346706632334140712681769758005838574170949912220860258873987293810775062890264838006373023628722410262487996206337608522454272482269088887086091382575033507244640707086459648963222339543778096904654431195620139473947884015744534299360504977706400451427959696094840)

theorem n6Chunk04284_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04284Box n6Chunk04284Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04285Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04285Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103594, 100000⟩ 18672086911704608097591264702701027967983198302215305349317951678264151405212186680552733919272903022011891280913934515164900305983006516418245328964005200184687905162513713706615255707677656777039847844878405505880738931544992031609332459615888513218319394650132489429867464138816738456695975652563977045944590314857055162728807000298616915255375811155466241783433700880129106889736497035129893709885829929598215794231785339935609557411491465346974619359146994537150284806595201631288050835518724522626986229400428766374974671727414278365997861280678200725434777441233705723731211896

theorem n6Chunk04285_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04285Box n6Chunk04285Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04286Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04286Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104494, 100000⟩ 4780054249396379672983363763891463159803698765367118169425395632540539812761539262662035746117436609731829753016206924395142740857446027299786759163539217236488184115370722098695037346395160972115583254438037364834750517221314090007543305524868993271660264663542656428587901591184556607416223328485824939140339896888729275237451800538096400046131298518870981049493029451712793761475083142250539744040285716648389661012646401785970393179678246880477574935661008568961039138610142125765550355679369356360603616564206176403295482346476368332994003603353227684863371170174657449108443068024)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104525, 100000⟩ 4780054249396379672983363763891463159803698765367118169425395632540539812761539262662035746117436609731829753016206924395142740857446027299786759163539218187188805598560538319668003907597943223465167699625411988519531949622606815509648221873126520142818687111695503261382148938184614675900828377642456226176844449337942299459273121950875423578632131473523046283095454905402381029088243010084239068612269636499822369700756700124135668051769462724656227361471933124173505041656489705797943328331916814657804925080719667921719420724034936199287589119414203572392020460235972913861530318456)

theorem n6Chunk04286_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04286Box n6Chunk04286Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04287Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04287Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104053, 100000⟩ 18672086911704608097591264702701027967983198302215305349317951678264151405212186680552733919272903022011891280913934515164900305983006516418245328964005200184687905162513810339585180275830223538547687536531775614374271290647153047996520902962081756755593672831753371889847402359892837727341194734555419980597603246999018740423800163328287432660285311651360109933735346284445382763355501223729460992717246762467582915004536878384758965176970752603341845667726185198897549115482517867035394864882311934774845323173956267582433941111488130028629223625687521443396204043715518224817550968

theorem n6Chunk04287_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04287Box n6Chunk04287Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04288Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk04288Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102747, 100000⟩ 1588445482417080041667735972005856438109296692654230683879812850187693159516991862268033695363046040935930603424885327136688535337966899113120996571354274215061872948921134773403240562828644297944268141304246197728686877415100125825063132368672467953990800673282257247418302609144111858526421695440113040293580124162182674297055659943678860070033920111896682912405192216320592967351362777074390148397283406094530646668083715787091166017319066484011109228976681865449923398421936168227151643295090878993313116864144921958460405529842304120061180444074813554112367929981641896099741298638982029742135086142944747956872247160

theorem n6Chunk04288_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04288Box n6Chunk04288Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04289Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk04289Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102831, 100000⟩ 1588445482417080041667735972005856438109296692654230683879812850187693159516991862268033695363046040935930603424885327136688535337966899113120996571354274215061872948921134773403240562828644297944268141304246197728686877415100125126598626195717784323344989376890362352119920132988447350198770906077836087725259343919737305927237869953873742267550288329977354613970402890839625354443602743852124372512262574551332274662067575837673156570047480738235466214328285911225810830548301052875581959157002742649770143771782015115757081846151199684936959801878107308840827291189262208494553019513324462912952075278812547130528200312)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103138, 100000⟩ 1588445482417080041667735972005856438109296692654230683879812850187693159516991862268033695363046040935930603424885327136688535337966899113120996571354274215061872948921134773403240562828645248645116289185387395608400635809728871728411629216025559571005641233160941190279293777701211669158840131142829457954222853637272790978677144887723440215851138452675124730011004326611156911366246184812915192274316614947540565708506886697013374253503308389553844280446775651220670639373879934691343805454951445403466806212663425792618171781280487069200093038929843949384692185027899741431395350985199843226188480483935087412301887096)

theorem n6Chunk04289_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04289Box n6Chunk04289Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04290Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04290Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104097, 100000⟩ 2755513668658213305546575373771334898693492568036140170708811568032493079788758133290341333370986819331517967247994564562536364233450747312382247627118357295191452924278678010746370335312641246608133745716678579139957209736704032421294022229417702815296058312526652143138940578775769362635628005060388180603469319068485591577695517387707965754489341143775501511085358427380930820976200381866811625766400573540572827462252687709168701390898754470402632318112909272900545290983913566948870641646164791603261558895265465971439703263305515969909191412646117625753230670724585993467042453179965348580075337336)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104253, 100000⟩ 18672086911704608097591264702701027967983198302215305349317951678264151405212186680552733919272903022011891280913934515164900305983006516418245328964005200184687905162513810322284355582304024348535047786586980600072613732199701379279869037879268743095069072707208220134522926702266101821290031151427576820815560116176718676872635699199134058239599955830084859603271210628923681611895450147349075864254629726035156041184562308862498963486582438799387210959333678438507020744654621853631055828295913522492233249722455121978459264194388859310451506538449804232875964207104905911511905912)

theorem n6Chunk04290_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04290Box n6Chunk04290Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04291Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04291Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103796, 100000⟩ 126526982465676808185139688963046449183988351822099481040715619652204072508403829117241129590120843044730777747618981169992223266989662963583706423625975025957774450122618421033347912973586286824083779773481352475389487609669861832593897777609985452257196298611837039471140009715638314495503009146600796630405177820937509727768584923754336769128660640310146696579378903364274807777455009312909264362513723933011711942735528454299193996663770767928872059985550521431881344279102232016910767146561649276840413766160648738806550835197984783499368943434943744890992248

theorem n6Chunk04291_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04291Box n6Chunk04291Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04292Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04292Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104556, 100000⟩ 4780054249396379672983363763891463159803698765367118169425395632540539812761539262662035746117436609731829753016206924395142740857446027299786759163539232447698127846407781634262502325639677038410662772505131096152585358611078971340318445570951951741829425301225932289482309924978270405599594809332825542446196448599373122163541864280192243825624144536618840078739814420068704748164729088507739835513008034059022477439990509102568040480360722765561152669848673835098545956901986558398143765757859292666195738173065925635533491025367548755829459502023496077447646890965554603146386175608)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104589, 100000⟩ 4780054249396379672983363763891463159803698765367118169425395632540539812761539262662035746117436609731829753016206924395142740857446027299786759163539232445144976763323043358278444065831759410294245431465809533442494392850235655915386034906930752328845357269910506580894760875098818486598150198800600007561267297757009416839040541144497053211690976478652953157536940096593910606982774870384685277749757895715951116009401079571311888556392382335802769326579972984873285378136758088015062921370389496638794722657706868385514613135533251134706548540037990438666248067123096463970729293432)

theorem n6Chunk04292_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04292Box n6Chunk04292Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04293Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04293Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104124, 100000⟩ 172219604291138331596660960860708431168343285502258760669300723002030817486797383330646333335686676208219872952999660285158522764590671707023890476694897330949465807767418267113052729140288907997549591524189080618172958461663368641797780184347694549560290658339473205758418897790659292603798969473494107587202855815419461241000643471098110704610340315782628762317213555908651167904571000903673972332469955453644601583210400960094413988196751376267641627144285583019816306239591935101159863225753630487980843246429192948950412122985300498903821608951299351088604682547627908720263628876559642499168958072

theorem n6Chunk04293_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04293Box n6Chunk04293Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04294Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04294Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104289, 100000⟩ 2755513668658213305546575373771334898693492568036140170708811568032493079788758133290341333370986819331517967247994564562536364233450747312382247627118357295191452924278692271255692583159884561202632163758412349383723887547323387693015508248808585346869803536389555210515289186180601035831031378177795632618960400947032555103038788428222637994844652857010030987548838290743869641635462684519601796832531718505232186199321439086604530915036192456243264401202144010587002706890432050757518986274367200285961555843353947909438418422862227512348204096561311001230828850600745630431807461347355472614794294904)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104326, 100000⟩ 406642043498772490666940408833499248155979953319483055073232089648049448836349916740616626012939786479598234476770643746992265046519526172981739879502978816944825931786119751254293817290806777298473368764675502317871322381572688003831632974933931753523111322756526181565250249489600793037304317281038984501732014543944923785166632030831843140276250620055944776008999966952746738882945625809662578589361985678960637044616184667218831538055095121133395018405488242881194631666776380111984199742800307150695662764938573588444237510121120781650404420165603014573338531213940912043612174202947912303055839759493903175605085369976)

theorem n6Chunk04294_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04294Box n6Chunk04294Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04295Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩

def n6Chunk04295Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103875, 100000⟩ 172219604291138331596660960860708431168343285502258760669300723002030817486797383330646333335686676208219872952999660285158522764590671707023890476694897330949465807767418266953480786447492765748545950286194228860896874646705770972417094824294987335502014991838148242426051180427246619172177035916430024930262902168283769026555309416431170017123852823454197109139577482515167023432281774668839856074188964385258769468465501596863745833862420741027497885271367554619071530606127858542827518877916965124206715755381921814629368278243270158451984058544585710377403630266008087864678732913601397729351530104

theorem n6Chunk04295_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04295Box n6Chunk04295Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04296Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩

def n6Chunk04296Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104678, 100000⟩ 34593279262832379984806419377965021228733761683727091451232567688465666779756531306562893937104190026958253589269881345607665707888504318678497718963126183153919978656614797661245691177359664783258784750993828390538549515453830013929708027374738864510718152119355984594523049042569786908196624864121731368042780212124316048023570303953300555162344677303168236631995680795837487044562239372684306860192099817183482390663089696600897311953137668690891914950186200523412037530105111181348441817842462185563740646634884782189878620328267463002089550569903336430226654614585323763003307787850613612644841577646044369893609630346240573912954859976874077440854867146360)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104199, 100000⟩ 234413178313503848252622722451956924519837170308339103673047512396262176683927654101836082101069518980386354051966469155413553942359721046882984871725060241566463159206436897235357124260280867192859129749274329373909884456104785006490434372302082148605458625915152851970046040428767085132289833405557113487075350920443892949134563268002004714561116710283165285483620762930557442704695016906005234241886152833955602150910227664266850681214767381672230914359458111105773280698120044132858531976836028810037641860806567992444059467015522827444959972725474161294151862387101957558481722982394997101788323988632405359060429175842560828486312621688)

theorem n6Chunk04296_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04296Box n6Chunk04296Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04297Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩

def n6Chunk04297Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102891, 100000⟩ 19941667788494772871277926583380439139664765351206549094187524212692910308528590658684164135846600669894922592928395738019801298633098287424053924780697245796457720925169045235111654602145587428010688389056698692010262156993755656624160128369920450598985829837904009410682605608768519028517673635842624860736617722702866402043422407174822293363964251015667440418971902837672055303091707823117493699417297340741508167165450182422989694571125291512747657745321249374509027994355334411310301203502664317129185262415616814501750863035714949052150166972836101312708869563227477632254151982771199815420753496730995089495264060826703021379572726039618565757499074420135765794831789291128)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102969, 100000⟩ 2942870736778404893278311171488563750368921430269151654841573163844808228921006106442278326687674406726249535258610407691790733806252111073708415434143299957678292751886036628452266917621871212273427578639524813066597075147234356344868047259614743212639047485172958191096473907882371836972819482006080896836971990956864622854245430196688786263590507682041238599475530762929955219187987773439770131366633016935481817861138684090315229776881761207461103972074277350538144868914805186851667618192746072768294744772346441955478729337675281902527918902829330751148576135762851818854148777112311205166101255083246171253571696811068410032639083987763071467641710763338327216000831603150797187436428165740152)

theorem n6Chunk04297_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04297Box n6Chunk04297Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04298Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨5, 256⟩, ⟨23, 1024⟩⟩

def n6Chunk04298Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104786, 100000⟩ 32390907511213262895395760374539890991101018066457467146423198650648726185790759234427560182980032063909461717574476146520557507703427176264985328347116875270679298787864167187929734316562102662617041507013028968110361316337832073685004277707222209619217289704470810654729095628896229276804344991325440104112851962661201523563686054321330018961783797967145454499961701238790237863162499175319692928297007663295746636785607247642667351984428781266915319007943470856403848490083644790372223076687481545240174970252585902921720159228973651730203579778525586280182282104)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104812, 100000⟩ 4780054249396379672983363763891463159803698765367118169425395632540539812761539262714527702447141600920340460751729133050424631424007691698921148678210209527071311838141142289773063096534087199957790445774051281150289741266261683525235800994486793142036541006264284575238217180727796193682675146396992914024107081039882138527730736394909146912460609346360133376189575008669185690895980475720892634408706215316829993214666365103558799628690048953739635476854723793009893380692522276103787298846414402563954648469994602555071866467412315650941968341091443002221709155707324412028319004536)

theorem n6Chunk04298_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04298Box n6Chunk04298Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04299Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨23, 1024⟩, ⟨13, 512⟩⟩

def n6Chunk04299Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105176, 100000⟩ 44088218698531412888745205980341358379095881088578242731340985115313019992893968183246645696308829320415490339120668201786073250942643745361542996917441755939001160061753644093854100810399651556178547469843680819232300650935143430351896980067655269496781909064517687342619221020397852719303735358477907645769044870953976681491490126903834193948392686874935098476379359734103050196601369674447627817862190131272312414926146022693476904619880485864659298896735778616545654614695216389540896976793411208650170329354901560892343545764150832355621609741961702897271943796873452026390254759110429550148096718712

theorem n6Chunk04299_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04299Box n6Chunk04299Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04300Box : CellBox5To9 :=
  ⟨⟨7879681, 17974080⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩

def n6Chunk04300Tree : CellTree5To9 :=
  .pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104266, 100000⟩ 14650823644593990515788920153247307782489823144271193979565469533669930903444460388127554852806060872901566250249634016850936777389841904820242532538757992765233688127916449164111854609591431593660925604917084505230550602177145491826569030404734551113401657616329160096625403767896117982195652509077731269589964490869890853844777117535341041939909266612879800170898971353092879168490861608982845173629037470636049377150187390394700192662384583763850982279769796935980603294997889729593420648899858827730384392097561206735631646179726715169992003163393530977918711366545410836881105573760065072789147615437496494898074292889477492473922942840

theorem n6Chunk04300_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04300Box n6Chunk04300Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04301Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩

def n6Chunk04301Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104820, 100000⟩ 34593279262832379984806419377965021228733761683727091451232567688465666779756531306562893937104190026958253589269881345607665707888504318647511937064169186914370515331227498897178981407368438865465261442823892878264032243128300079563089194493198478570067823393239581957864933136419550893255957556914532236815783165319821753808231413471228839079634711539286917146507673755533297679132720790533245817592335706897301290724022830355818928475353241261919187663073654379707450002650414144734291357533542312414256336772695837594789627241306447845451829297109859302851761247653395593708613833729845885570830929578908399660372072227292830099065879311495971508788456683128)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104455, 100000⟩ 2162079953927023749050401211122813826795860105232943215702035480529104173734783206660180871069011876684890849329367584100479106743031519917285069224652519394386077866664488771888714316367167082759538185289869866978611933407461897038039991260292405753189520906367551899602272964192651453061109676262985604713296567872772199860492639175827285789935591047520752051540859910783841031940096073056890480753236964480290482142591431508579219135875204782289699264477688185608253057501916590820722621033809934184770758072809928567613826750317829419546738979324319478736528931249549447398757507394307886157455838516770873965027814416012666512011497901597032211750858880632)

theorem n6Chunk04301_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04301Box n6Chunk04301Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04302Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩

def n6Chunk04302Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105545, 100000⟩ 54454047507783083969624522392819869421254340279124306516062166299549329235874937249812695699572185483577964107193082409737187084408323433753855832773386601287362268899613862916589609641695331855345513487952917919600273457467065860413712459892687370524842155325399866762873045411038015309188402401530823567644083986305145136136803236967640585658617120005312081164027284498408214287457958209810198524224348967710112507532970964341736070710146137809714126119513323682161278694398805757454449402947530229003815850832995869438179441028603879074619130526930051833913988106127096445437827556232265678872304931057493154483519250196404258952338459999878261222928668833366253286745232794548080)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105045, 100000⟩ 212711123077277671756345790596952614926774766715329322328367837107614567327636401873912387935546109915099382450562321560891551328797944422059248213895697559349963828145903357943543964545954339954731029090293134318803136573533346875393377906595953764014209147713765449336127055354895958098283061254454320626047275194115578546294454283548053743415235908519042426468082531567264024189096057628950315201114807381042808043766302813077492512866214893367587776700674239732086001317243528114676533042563972262486071084657794745333004005850520257520303121624547924629981796625714997583360845315188467286904681617464256293944639807454540667955758900034418827172572766800425030248081858590576)

theorem n6Chunk04302_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04302Box n6Chunk04302Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04303Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩

def n6Chunk04303Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105589, 100000⟩ 502249939076847991496610365146658239390105483457110734373735794119551585853653792156630185827869498027150349582849417519156059210316952784964657941750121806682678960665180205204994687676980374804745541130372078561167717086686017942769839318305344021322626953221774088377315282953041872030745976408307541888648389354269937225272160437186664966757059827661229875685818980784446518255018337053959265730383701424807407305218567849312060815782685601427977544168878672656216188426238277117000032191815202487292860550173307318704951869963274316810831738631419065805161150013747453732683604918909702775012276753625954927701952198849374517477567060741325268358094060288147080240335783600697990419889054986106480)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105220, 100000⟩ 13294445192329854484771611912309538432923422919708082645522989819225910457977275117119524245971631881850017986301155218543694922069263656384252181763361924896441802624864569935421441021178060185258959000566925789680920908481122438559853136432177576080908529047543869545407110710580698768572900743160025507282666190259275418621451106628553665239520655847579074929941076936259793520473077635064938693686046845766617209838283319892845476479014651789694779149146934426597180934136111406926064113243666794538677736930675279603856770875100356237423176189241812004901115397276353823538030038020921028713803797133251103645286693819260126558190651586285751143076816564754676992849011897968)

theorem n6Chunk04303_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04303Box n6Chunk04303Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04304Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk04304Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103358, 100000⟩ 2942870736778404893278311171488563750368921430269151654841573165633238849598981875881185576753049430593859959282269596070770114907812208368764180027311002613556593015099449028061847250648763379928821434765118437457458193873045999892100033400102759118037573625035017477543378985825162531732157755142880523654404807386551817371952278209600521033836051097994383109425791211845450048205221441497946984240761434861901688320114366665343170335554930574790188299060009415532834023709829260466543482823971056981986343035276110334804367899095745274446992736324267088832367697744537680597973973627311916240253054222583681671274527617683187282893104240625224947674347338578708471374608261963498410169945389102712)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104219, 100000⟩ 6305347928354274431666704907110246304287342314416271229792810250372176537180625802087313023365339824594856925514415687466515785740997715993314621075849536553363965609355277548175134508739833406647936882141280336218761407622483699311780296540425727694571907968326911235280208087484052428610988892615651398646843161711528382738930492965588204662329768689809557698693745249482348041223125842278066378407545697434634895822706675378511640056181610760351273663869987301419398515935145927388852541910238581650138723151960437313749586888774021066919007173683348133286589426763139642562517411525028138202275618744815292490878404831160901580985137668937825325628302477474302408516927040759409535494256523865925347476087339911413718560464759217386768945250065941595518576)

theorem n6Chunk04304_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04304Box n6Chunk04304Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04305Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩

def n6Chunk04305Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104877, 100000⟩ 4632438043593414517284965346706128898169102446283110594605421163284725271904056046648317653763554759299595068094686817988557873511636280342872523611356288364499046224066023173512009546701002777985394378093336472573764657156688194521686802869062952103564879944905075552244087930527777813118520969256040726358620165316612437384487747295758969558249719031135572769927801481588995915720584567125685592077805391568505165943531408817451156464277055644795948595293134455459539752241890200653294654830952213067286439129342693533028885675293737875447731069984525400318952874051733776240234303371314389251783368814399385239064686091332887912751014631519053640160354716826560699010139397481368918760320332343329180943903398081427056)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104521, 100000⟩ 1441386635951349806137853055489326650862234057706981411430662816232927270474002469659493694775364762728470679636254068242431614145980612108781913284549848720315296030183321703088716223599056620501653131882348607605245359211402150090838388589926131961268675591479676638728451450894287720684445173254225106710694764009695142478211951563061610483460640513863394953373572657358933843560197091352711112415735777512510451572157242481271799071434866983175094677952707317867184938016320252640867715257394686343594876847370383480806833538076634527192432238331361214586275571414179228751284492260136948485298410991091251794345108209594895719367654114559309146071530042992)

theorem n6Chunk04305_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04305Box n6Chunk04305Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04306Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩

def n6Chunk04306Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104939, 100000⟩ 4632438043593414517284965346706128898169102446283110594605421163284725271904056046648317653763554759299595068094686817988557873511636281537886085960450145225082659761381362689036186605527974462376461401689392419799538591417584464789634131602381005901822222734188726326554141999189024632078398398322099477638356179862181279151076983074151796422926829032642856480471365452083027869803336391954505620867776115309681300719584977275935402315554986230603028028851768219045613811947385703266676639030022108428635010371085260931923599619958234263296024108988039941159087637914988083748782325556580084706296152359209109007063010353893022712728048187724806168589216462784523525595361016415420113366731489456717660121889408137655920)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104591, 100000⟩ 212711123077277671756345790596952614926774766715329322328367837366150615898124460279631401444905725793153109138542355753741882173305459558218830346862602069737176277824638952461112019852234489843603265267240385768483553041162722407300642700359357021465334842251479460092278275587357387786016440003211518465353883291917818983579159290774741943287456794182878388568559876081980476938849006713606792942537767084806578374566230288046217815465681092952322538095922075802917515888096152834611631043232232655511959764637070892854936500301118118313638874787848980997640079574559903454713779023209360884635790350364977785534006652083626832413605142848545627113826563920166436240410776794736)

theorem n6Chunk04306_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04306Box n6Chunk04306Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04307Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩

def n6Chunk04307Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105638, 100000⟩ 25826705114539096602745755953295429111310570441061666960388340554241565939680530518758908413348178608066842321947940214016483707026355823816530253744764936300291736147416321430143240614238120647205545120319341788063025720266660603057519099726789786866404902953690927982250734975826428648681279102213499094034270292942442717739932076917518255378392020798451538281078812581541276486637645079560666723229340741879683796195757352400734548638463319598678593231383325886940919426349367956453831498203852945874429926248952979706707471516898726018155346191987800211475026643652790949183335095616405655816278908905759612144580551146248657279587917335757871899328829722822135476227778216523657503751488196754403628635187448943704678394944612231463684892151652018345798891120)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105277, 100000⟩ 31390621192302985528301985829215215863390767650387861954338724230600064366127727563756406141411182221509441425950850971435285393892898013005596784454683653415610708993900470829760411897371807156558408444226381613480196651518318671693775793406202198637056607961540882776437121392253632753059410991775345964910844765465401097240508773208826272261918094646999545476001441263065864165326163509485351468134448549626865242708917553323511312393563522258687482250700740927897747028454040628604787649644521141230603650971199878255158484552425716073103226602758801237695997201535673581900843244301052429530390333877411816207612908844877870125727063593198445842296052251401721862705715529398699164122288236623472)

theorem n6Chunk04307_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04307Box n6Chunk04307Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04308Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩

def n6Chunk04308Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65211, 65536⟩, ⟨0, 65536⟩) ⟨105809, 100000⟩ 3811348956120545973867611121976122263606898518377977279707045483557267972286887524955477861961018481526657553849229940328093604075982214708351946730175224602726121646120091414118191694237867552914735649006273695415112024188465557344307667007184359271384307214600213442612134830147430843000870561343671905026085509148129623215174231345525048721329756799324015814615287811562439570990126904572436620031719516334624698570098330545788452282751587713896093559831953919698576003562083517745108251060931381479756279946198151353570539839836613293828895554239932956765530835567771483118497191545585733431997885128943986495147194994627631175333087703783208557330723719703859592272346324398489836756881824818931942086711169429247176082144411817965294543565491774149928529964777641681620685387376)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105339, 100000⟩ 683627192219867606555821785294863303641451196685486302150032477539774712528685003813985684081985677576158914816789028538487492358010715416646727116488654315157745317562981408808061707887603404148205840950224563859333326881821181475772850495197794737327051553900222595205953984507816382865541276877158440086958096562196719140412016788083518604195175376536895075006247595986363519990443850393074823896954914367717913967193372841466618403222656251556123768719256346098319019430666974004859907327944758368212686891892669927448112274124384987220433765647188576867421880929217937634960730540482896173438444651608324721845642397025317076692505078163809453534114117028833550793159179729698936469320074694884643608942488768891705281997637777652282992)

theorem n6Chunk04308_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04308Box n6Chunk04308Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04309Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk04309Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103625, 100000⟩ 394084245522142151979169056694390394017958894651016951862050641127243900887982191973561034973239014178444106244017663824482204057057012628669168599863732255716719037933862384857513167573325102149703724792892747811576619289990284591625693794341504559623726705884542914619162590392319291580104883241132857080467752992596585753434701684676790547227163264607512721628183694426429430775196809338178227479178265198464612544443913451187261954370733817860556219547199650077305178569983461625336492759881785797512656823645669559570482873794294082348166143259651103860736973857644322682328493684162831661352492494188890473227130678458185748731643417394076777580360133364787038943949456619442460198114158222131579744465210067372668895481545540207803396887364591796713072)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104330, 100000⟩ 20264606936724178383934957212129109200078500235114459923292338165234672377916610804020257087293245912312602189279029208529374830302196953052295575609074600560571045629598046515666511564681723040409808321249218642001884113431309701049110148930455239177319236590142512640115638213379033472698898056260193316851513246013157019415486651530712144174238812131725709164455522162899290664907928064890473067849853212705716088440655309493693502360036198858702070698714417979513295770876697955543581889631996242778499116782996088296456160651263656246083864578908990639043028199006479573833524437765515635234581156951074947066051163196466520246615408101063782147936485690262731822285059469359760373694472642349161182118233345688113601430163921284735019756218281860140370144834116545168786669518571264666258711893727522379965841372784)

theorem n6Chunk04309_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04309Box n6Chunk04309Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04310Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04310Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102210, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ .pruneDef .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102573, 100000⟩ 13718082926732212189302515248698349562688061901147423185604050366795668273146161294986822390804033890329613352230273379096340432536319731148984306638574574559943892276749493098082140626808147890925449403067149523396822851081810414537011748280034864077846340456753268086474775105810122599520743590880506102566221734150658766002961712459227791738628675281421293512797939995701324820246157037151833540135245437149553916658545362307156707951516465798487631948281817397860277227933643620588326765797961090865544351242899070116124489791457771656803960)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102404, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102985, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨7646301, 31953920⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103049, 100000⟩ 2024431719450828930962235023408743186943813629212692385393051851232501532749106840768087669613780435176231303262700805709962141201113610651182115059076699503729453563073598921176789258637205891180219668150907782809581184448513546925768963476451741207715652398145037452955420644441912468192639315272150756244091512796551069774054076728222258376947835029844633567236355447950339743277722450360056458292020036072627454538656971760868900949172078693877406988163099398040985358538962571010607547261330936961417463500950506503714876321847507457357731664764512239579788920)

theorem n6Chunk04310_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04310Box n6Chunk04310Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04311Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04311Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102485, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .pruneDef .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ .pruneDef .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102984, 100000⟩ 2024431719450828930962235023408743186943813629212692385393051851232501532749106840768087669613780435176231303262700805709962141201114204839070542052711837611833554314812506014667067500746345694168614918958861221625153902109467841399783524157343921582767260706955277789155689962384576597158653538098117185642930365495457585129529385152814829227699480072844763185672573177011055554219009572064803907637096915635636288696279439539675398233749060669927124142344742077918589675938885099174732676889960962523420963882852273667271628016693789334985690616867258019433903736)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102674, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103254, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨7646301, 31953920⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103318, 100000⟩ 126526982465676808185139688963046449183988351825793274087065740702031345796819177548005479350861277198514456453918800356872633825069600662079330401596290547362539265227274538947705228616959594481117939977151854697532692692080112906671514675557456173903396717065219247046339767474072602150701138812935234224223833886222023447081873971392570344710985317353029720629045165848005614908400548631092012798445689233083941090026371708977883564943317509472538399415236935580789822198886009932136081855331138215003853511683624820398763227355426029272968045932686559810123384)

theorem n6Chunk04311_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04311Box n6Chunk04311Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04312Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩

def n6Chunk04312Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨101589, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) (.splitA1 ⟨999373, 7189632⟩ (.splitA0 ⟨7158977, 17974080⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7158977, 17974080⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨101734, 100000⟩ 172219604291138331596660960860708431168343285507286491232213214792746843839553916032351967202998474635857261474222022400238741273728430232539051562386405707766720986914039350575671738708620191880912470643160031857128501378540718297099614194680656105890421327009360825102302457947454237960720071081083076266473725071059861404155978964028849854940431917872016783120921846346347806072477164514518665599077244869345396489183694288580172655692387645558519018556483785401521727787313223548328940206232265279300371595084592865925722173862129863149334566394692017265040417512927372232919060184264423911070332536

theorem n6Chunk04312_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04312Box n6Chunk04312Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04313Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk04313Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102736, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103263, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨849589, 7988480⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .pruneDef .pruneDef)) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨7646301, 31953920⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103392, 100000⟩ 18672086911704608097591264702701027967983198302760412989216100850935680065208407532633540834208018864457318753793384907861202057236018630899545283229665129599971391284380926982262834714616068569854871959666221174880380065755126000918483200109306024528953995153062586147042495649060644510331405905193746849890610223305113560513671877593485621785942970874842295794419642845367883557008124517725977477776070590295608891445744698718011212448834046393898365028337451459302665453998050401928442467176109224487011412533803209036581028310351185224139402411347360395219606911653680964663998072

theorem n6Chunk04313_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04313Box n6Chunk04313Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04314Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk04314Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103384, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103818, 100000⟩ 18672086911704608097591264702701027967983198302760412989216100850935680065208407532633540834208018864457318753793384907861202057236018630899545283229665129541945230305182329788224547214598886701745285299721789505003066436823628460365740447350470729922718624916691978730148498810054058832630897647550872303217573095461868889822167523033137014143192966312618609328128047831884127893070152089798685882746893875014529022985888805126451815441407580867536887114826679459468017681125222974613043352482277545778537191612996495644541897497766966708097112682202895958471159225671168954052998776)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103058, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103671, 100000⟩, (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨10094399, 47930880⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨10094399, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 47930880⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨10094399, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 4793088⟩ (.splitA1 ⟨10094399, 63907840⟩ .keep (.splitA0 ⟨798035, 9586176⟩ (.splitA1 ⟨30283197, 127815680⟩ .keep (.splitA0 ⟨798035, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨30283197, 127815680⟩ (.splitA0 ⟨798035, 6390784⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10094399, 63907840⟩ (.splitA0 ⟨798035, 3195392⟩ (.splitA1 ⟨10094399, 127815680⟩ .keep (.splitA0 ⟨3990175, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨10094399, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨798035, 2396544⟩, ⟨0, 1⟩, ⟨10094399, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103868, 100000⟩ 5809834106054441955084799408831004554314044103684213013598480501513711577417667609507683267834074272901757305910965129512328761922693571897208690922586287347982785963127816425939064778896713686067044287349684661607775479104526753794184292998912400673561803503016020140746769209667802325789498257940665266571211650223112818379320303528355512575568939125989929465953226291635982459461202183527517600019644315462648171739353003928349610568115077440418296604353260238534523406840836773631689023871835040442047552315624634414712)

theorem n6Chunk04314_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04314Box n6Chunk04314Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04315Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk04315Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102863, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103408, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep (.splitA0 ⟨5586245, 115034112⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ .keep (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨5586245, 38344704⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨27931225, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103536, 100000⟩ 2755513668658213305546575373771334898693492568116583859715411436683949501432862656517631475247975594173716183587552358403819860379654883720624824998182491324267535790624632463173076055302926473403929902598085748574760970553536567098703879862675091972138911445563770558285065552501824316512521713507702374276483480272648671686945887997435418940876230780827862727607572732523390929693952375953008591073011236131184382515532566479035307148218652739159208716680335099462622157900277737366871190583085748922997032933130797508642167811486012542048054311607085349881046197333557713517646403138074612340947908216

theorem n6Chunk04315_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04315Box n6Chunk04315Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04316Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk04316Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103522, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7879681, 35948160⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 71896320⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨7879681, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7879681, 71896320⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨7879681, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨7879681, 23965440⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨55157767, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨55157767, 143792640⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104147, 100000⟩ 18672086911704608097591264702701027967983198302760412989216100850935680065208407532633540834208018864457318753793384907861202057236018630899545283229665129541945230305182349114818532128229400054558423921284608009783330600553257265950290147249993175520190134126849287372134907645745716770208739322689483542738517801303073507036988452600835802047115121864774124670062978885455239799533333845559080242005796301986017105079535931739341098932175796500272325633382575282921668881269089674867645292965275190389021309477465485383278578746209559697370608135795207471933683585758434922963236472)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103208, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨10094399, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨10094399, 71896320⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨10094399, 23965440⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 35948160⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨10094399, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 71896320⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨10094399, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103708, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨10094399, 47930880⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨10094399, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10094399, 47930880⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨10094399, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10094399, 95861760⟩ (.splitA0 ⟨39103715, 115034112⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨39103715, 115034112⟩, ⟨0, 1⟩, ⟨10094399, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨39103715, 230068224⟩ (.splitA1 ⟨10094399, 63907840⟩ .keep (.splitA0 ⟨39103715, 460136448⟩ .keep (.splitA1 ⟨30283197, 127815680⟩ (.splitA0 ⟨39103715, 306757632⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10094399, 63907840⟩ (.splitA0 ⟨39103715, 153378816⟩ (.splitA1 ⟨10094399, 127815680⟩ .keep (.splitA0 ⟨195518575, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨10094399, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨39103715, 115034112⟩, ⟨0, 1⟩, ⟨10094399, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104244, 100000⟩ 5809834106054441955084799408831004554314044103684213013598480501513711577417667609507683267834074499566448630905485369574319156801744363482555018987355704063855969905355061200923107139649690432305971123068207949109896622383528375607349266668153428143641052126415902059668253104716307227856169617052822467815951561114537685411750483978691568869064608958663051280437990850951825852250577510180387663152745634401033396820545159211251426086314693223522825708183986481173100186508657098132127892076032107924525987459435738265208)

theorem n6Chunk04316_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04316Box n6Chunk04316Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04317Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩

def n6Chunk04317Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102023, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102666, 100000⟩, (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 4793088⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ (.splitA1 ⟨999373, 3195392⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 4793088⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef) (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 5991360⟩ (.splitA1 ⟨999373, 6390784⟩ .keep (.splitA0 ⟨1022711, 11982720⟩ (.splitA1 ⟨2998119, 12781568⟩ .keep (.splitA0 ⟨1022711, 23965440⟩ .keep .pruneDef)) (.splitA1 ⟨2998119, 12781568⟩ (.splitA0 ⟨1022711, 7988480⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨999373, 6390784⟩ (.splitA0 ⟨1022711, 3994240⟩ (.splitA1 ⟨999373, 12781568⟩ .keep (.splitA0 ⟨1022711, 4793088⟩ .keep .pruneDef)) (.splitA1 ⟨999373, 12781568⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨1022711, 2995680⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102792, 100000⟩ 857380182920763261831407203043646847668003868821713949100253147924729267071635080936676399425252118145600834514392086193521277033519983172284482204262272884006735812468458361969217386126706511326327770561448297965979646747939714607713876450590631269336168655182278520605027880360027968001514354452644304397686390387176884647177933972024910422448818072746482143691683663566353608414351931428583138364414724589357017591190050640220403748080674702769462440650733296338160579635259063055760179421890300452110092266550986478259473877900858387560056)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102306, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨999373, 1797408⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨1022711, 4493520⟩ (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 8987040⟩ .keep (.splitA1 ⟨999373, 7189632⟩ .keep (.splitA0 ⟨1022711, 5991360⟩ .keep .pruneDef))) (.splitA0 ⟨1022711, 8987040⟩ (.splitA1 ⟨999373, 2396544⟩ (.splitA0 ⟨1022711, 17974080⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨999373, 3594816⟩ (.splitA0 ⟨1022711, 2995680⟩ (.splitA1 ⟨999373, 7189632⟩ .keep .pruneDef) (.splitA1 ⟨999373, 7189632⟩ (.splitA0 ⟨7158977, 17974080⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7158977, 17974080⟩, ⟨0, 1⟩, ⟨999373, 2396544⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102706, 100000⟩, (some ⟨(.splitA0 ⟨7158977, 35948160⟩ (.splitA1 ⟨999373, 4793088⟩ .keep (.splitA0 ⟨7158977, 71896320⟩ (.splitA1 ⟨999373, 3195392⟩ .keep (.splitA0 ⟨7158977, 143792640⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨999373, 4793088⟩ (.splitA0 ⟨7158977, 23965440⟩ (.splitA1 ⟨999373, 9586176⟩ .keep .pruneDef) (.splitA1 ⟨999373, 9586176⟩ (.splitA0 ⟨50112839, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50112839, 143792640⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨50112839, 287585280⟩ (.splitA1 ⟨999373, 6390784⟩ .keep (.splitA0 ⟨50112839, 575170560⟩ .keep (.splitA1 ⟨2998119, 12781568⟩ (.splitA0 ⟨50112839, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨999373, 6390784⟩ (.splitA0 ⟨50112839, 191723520⟩ (.splitA1 ⟨999373, 12781568⟩ .keep (.splitA0 ⟨50112839, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨999373, 12781568⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨50112839, 143792640⟩, ⟨0, 1⟩, ⟨999373, 3195392⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103178, 100000⟩ 7907936404104800511571230560190403073999271989112079630441608793876959112301198596750342459428830133427144174262096360559465185691056494127893887147953933223988669353619298605467989436147669778284542369921043146949710882641410256616093143309436033464081179978391917351100041281005204594197431892668375430808372691502133861396181764750434844304828675260532598616853911974852994784919265105005184845851132361443963628331307107014005381676471416334534270555222756052465335541677760155208944609029891183514038413016371662469767892276743974053835243805000009342875256)

theorem n6Chunk04317_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04317Box n6Chunk04317Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04318Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk04318Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102630, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨102947, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ .keep (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 38344704⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 11982720⟩ .keep (.splitA0 ⟨27931225, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 11982720⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ .keep (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 38344704⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 11982720⟩ .keep (.splitA0 ⟨27931225, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨849589, 11982720⟩ (.splitA0 ⟨39103715, 115034112⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨39103715, 115034112⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103361, 100000⟩ 2755513668658213305546575373771334898693492568116583859715411436683949501432862656517631475247975594173716183587552358403819860379654883720624824998182491324267535790624632461316238903968571363597342077283236564490093813434029976036819541127516317117642612780821080076114834256999696528448849677231737342275432854586955125043942854488643206001787372383432920236985638778965853097102641638624850227887034499692874433515957364676882766893843799420716808208246549416157815897891098865385434017209039081551591995299355799424140465919882546609829108661994278253402747890343117628601889397937895783936208369272)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102920, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 2995680⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103303, 100000⟩ 3750610853016061572041963559231310792317394725042919934364830919416476679777322941803010721229563876942818549616352574683457932355055490250703448031291504941107376008286534064615717758183809091922034578578308907195243302713720047584882394947736267763703917198215343514750567216782656289563418184109131934930829560448821076670095897429797053805321212487661657080140947930954883580003954199212598545866686549646360663698083540461191045585127045444915212985229428940031296795071214743093000804288522829074136500963077838259696994208720839432417144089804666772263333675348506394667196312297123539010052474656673633264003489452403742443952248682104)

theorem n6Chunk04318_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04318Box n6Chunk04318Tree = true := by
  prawitz_kernel_rfl

def n6Chunk04319Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk04319Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102815, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103345, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨7646301, 31953920⟩ .keep (.splitA0 ⟨5586245, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨5586245, 38344704⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨27931225, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103407, 100000⟩ 2755513668658213305546575373771334898693492568116583859715411436683949501432862656517631475247975594173716183587552358403819860379654883720624824998182491324267535790624646721825561151815814781267008414864333072612802186915746259101103559153088689106232530430933953122192124192207830416479513296793442065256106122034073862658730948984040673252718725712513229071907301200934728520337193941848838111619217884916158759923229816281557786669589891282319640996655497529599760687126971233818146265127837113579184241127194763065681339943622657108601771674330230862294362682310081316670087232344257001409222112888)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103099, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨798035, 3594816⟩ (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 7189632⟩ .keep (.splitA1 ⟨849589, 5991360⟩ .keep (.splitA0 ⟨798035, 4793088⟩ .keep .pruneDef))) (.splitA0 ⟨798035, 7189632⟩ (.splitA1 ⟨849589, 1997120⟩ (.splitA0 ⟨798035, 14379264⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 2995680⟩ (.splitA0 ⟨798035, 2396544⟩ (.splitA1 ⟨849589, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨849589, 5991360⟩ (.splitA0 ⟨5586245, 14379264⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨849589, 1997120⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103562, 100000⟩, (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨849589, 3994240⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨2548767, 7988480⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨849589, 3994240⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef) (.splitA1 ⟨849589, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨5586245, 28758528⟩ (.splitA1 ⟨2548767, 15976960⟩ .keep (.splitA0 ⟨5586245, 57517056⟩ (.splitA1 ⟨7646301, 31953920⟩ .keep (.splitA0 ⟨5586245, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨7646301, 31953920⟩ (.splitA0 ⟨5586245, 38344704⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2548767, 15976960⟩ (.splitA0 ⟨5586245, 19172352⟩ (.splitA1 ⟨2548767, 31953920⟩ .keep (.splitA0 ⟨27931225, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2548767, 31953920⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨5586245, 14379264⟩, ⟨0, 1⟩, ⟨2548767, 7988480⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103624, 100000⟩ 553492468205318079756902710047440339659740186955791966255376586329441692189310221933391407751256903442268815967279282579163412913662904485910571383431591711959980866683813956946895441720041268522364180053593958251240636126198712132156381531106519900260448924890333004542585888234723594025784223181061446704193804911879104095349847612198107734008464960669906179347664494132082305122505463122360219162532606202910472249318081950481349290324467582521984171498733822402639301560845742805088482817157210587016420036004184545781864236309048555586761402432860299579018249450661659121580745798347300092698624551146993840130693948768302402855130845577412274610356062877304)

theorem n6Chunk04319_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk04319Box n6Chunk04319Tree = true := by
  prawitz_kernel_rfl

def n6Spine04192Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04192Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Chunk04201Tree n6Chunk04202Tree
theorem n6Spine04192_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04192Box n6Spine04192Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04201_ok n6Chunk04202_ok

def n6Spine04195Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine04195Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Chunk04203Tree n6Chunk04204Tree
theorem n6Spine04195_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04195Box n6Spine04195Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04203_ok n6Chunk04204_ok

def n6Spine04196Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine04196Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04195Tree n6Chunk04205Tree
theorem n6Spine04196_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04196Box n6Spine04196Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04195_ok n6Chunk04205_ok

def n6Spine04197Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04197Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Chunk04206Tree n6Chunk04207Tree
theorem n6Spine04197_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04197Box n6Spine04197Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04206_ok n6Chunk04207_ok

def n6Spine04198Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04198Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Chunk04208Tree n6Chunk04209Tree
theorem n6Spine04198_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04198Box n6Spine04198Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04208_ok n6Chunk04209_ok

def n6Spine04199Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04199Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04197Tree n6Spine04198Tree
theorem n6Spine04199_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04199Box n6Spine04199Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04197_ok n6Spine04198_ok

def n6Spine04200Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04200Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine04196Tree n6Spine04199Tree
theorem n6Spine04200_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04200Box n6Spine04200Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04196_ok n6Spine04199_ok

def n6Spine04202Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine04202Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Chunk04210Tree n6Chunk04211Tree
theorem n6Spine04202_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04202Box n6Spine04202Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04210_ok n6Chunk04211_ok

def n6Spine04203Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04203Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Chunk04212Tree n6Chunk04213Tree
theorem n6Spine04203_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04203Box n6Spine04203Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04212_ok n6Chunk04213_ok

def n6Spine04204Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04204Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Chunk04214Tree n6Chunk04215Tree
theorem n6Spine04204_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04204Box n6Spine04204Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04214_ok n6Chunk04215_ok

def n6Spine04205Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04205Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04203Tree n6Spine04204Tree
theorem n6Spine04205_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04205Box n6Spine04205Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04203_ok n6Spine04204_ok

def n6Spine04206Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04206Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine04202Tree n6Spine04205Tree
theorem n6Spine04206_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04206Box n6Spine04206Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04202_ok n6Spine04205_ok

def n6Spine04211Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04211Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Chunk04216Tree n6Chunk04217Tree
theorem n6Spine04211_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04211Box n6Spine04211Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04216_ok n6Chunk04217_ok

def n6Spine04212Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04212Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04211Tree n6Chunk04218Tree
theorem n6Spine04212_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04212Box n6Spine04212Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04211_ok n6Chunk04218_ok

def n6Spine04213Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04213Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine04212Tree n6Chunk04219Tree
theorem n6Spine04213_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04213Box n6Spine04213Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04212_ok n6Chunk04219_ok

def n6Spine04214Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04214Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk04220Tree n6Chunk04221Tree
theorem n6Spine04214_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04214Box n6Spine04214Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04220_ok n6Chunk04221_ok

def n6Spine04215Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04215Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04214Tree n6Chunk04222Tree
theorem n6Spine04215_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04215Box n6Spine04215Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04214_ok n6Chunk04222_ok

def n6Spine04216Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04216Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine04215Tree n6Chunk04223Tree
theorem n6Spine04216_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04216Box n6Spine04216Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04215_ok n6Chunk04223_ok

def n6Spine04217Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04217Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine04213Tree n6Spine04216Tree
theorem n6Spine04217_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04217Box n6Spine04217Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04213_ok n6Spine04216_ok

def n6Spine04218Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04218Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine04217Tree n6Chunk04224Tree
theorem n6Spine04218_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04218Box n6Spine04218Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04217_ok n6Chunk04224_ok

def n6Spine04219Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04219Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine04218Tree n6Chunk04225Tree
theorem n6Spine04219_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04219Box n6Spine04219Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04218_ok n6Chunk04225_ok

def n6Spine04220Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04220Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Chunk04226Tree n6Chunk04227Tree
theorem n6Spine04220_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04220Box n6Spine04220Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04226_ok n6Chunk04227_ok

def n6Spine04221Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04221Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine04220Tree n6Chunk04228Tree
theorem n6Spine04221_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04221Box n6Spine04221Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04220_ok n6Chunk04228_ok

def n6Spine04222Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04222Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Chunk04229Tree n6Chunk04230Tree
theorem n6Spine04222_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04222Box n6Spine04222Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04229_ok n6Chunk04230_ok

def n6Spine04223Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine04223Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine04221Tree n6Spine04222Tree
theorem n6Spine04223_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04223Box n6Spine04223Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04221_ok n6Spine04222_ok

def n6Spine04224Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine04224Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine04223Tree n6Chunk04231Tree
theorem n6Spine04224_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04224Box n6Spine04224Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04223_ok n6Chunk04231_ok

def n6Spine04225Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine04225Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine04224Tree n6Chunk04232Tree
theorem n6Spine04225_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04225Box n6Spine04225Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04224_ok n6Chunk04232_ok

def n6Spine04226Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine04226Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine04225Tree n6Chunk04233Tree
theorem n6Spine04226_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04226Box n6Spine04226Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04225_ok n6Chunk04233_ok

def n6Spine04227Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04227Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine04219Tree n6Spine04226Tree
theorem n6Spine04227_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04227Box n6Spine04227Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04219_ok n6Spine04226_ok

def n6Spine04228Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine04228Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Chunk04234Tree n6Chunk04235Tree
theorem n6Spine04228_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04228Box n6Spine04228Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04234_ok n6Chunk04235_ok

def n6Spine04229Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04229Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Chunk04236Tree n6Chunk04237Tree
theorem n6Spine04229_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04229Box n6Spine04229Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04236_ok n6Chunk04237_ok

def n6Spine04230Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04230Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine04229Tree n6Chunk04238Tree
theorem n6Spine04230_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04230Box n6Spine04230Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04229_ok n6Chunk04238_ok

def n6Spine04231Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04231Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine04230Tree n6Chunk04239Tree
theorem n6Spine04231_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04231Box n6Spine04231Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04230_ok n6Chunk04239_ok

def n6Spine04232Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04232Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine04228Tree n6Spine04231Tree
theorem n6Spine04232_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04232Box n6Spine04232Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04228_ok n6Spine04231_ok

def n6Spine04233Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04233Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine04232Tree n6Chunk04240Tree
theorem n6Spine04233_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04233Box n6Spine04233Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04232_ok n6Chunk04240_ok

def n6Spine04234Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04234Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine04227Tree n6Spine04233Tree
theorem n6Spine04234_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04234Box n6Spine04234Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04227_ok n6Spine04233_ok

def n6Spine04236Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n6Spine04236Tree : CellTree5To9 :=
  .split 2 ⟨7, 32⟩ n6Chunk04242Tree n6Chunk04243Tree
theorem n6Spine04236_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04236Box n6Spine04236Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04242_ok n6Chunk04243_ok

def n6Spine04237Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n6Spine04237Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine04236Tree n6Chunk04244Tree
theorem n6Spine04237_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04237Box n6Spine04237Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04236_ok n6Chunk04244_ok

def n6Spine04238Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n6Spine04238Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Chunk04241Tree n6Spine04237Tree
theorem n6Spine04238_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04238Box n6Spine04238Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04241_ok n6Spine04237_ok

def n6Spine04239Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n6Spine04239Tree : CellTree5To9 :=
  .split 2 ⟨5, 16⟩ n6Spine04238Tree n6Chunk04245Tree
theorem n6Spine04239_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04239Box n6Spine04239Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04238_ok n6Chunk04245_ok

def n6Spine04240Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨7, 32⟩⟩
def n6Spine04240Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Chunk04246Tree n6Chunk04247Tree
theorem n6Spine04240_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04240Box n6Spine04240Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04246_ok n6Chunk04247_ok

def n6Spine04241Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n6Spine04241Tree : CellTree5To9 :=
  .split 2 ⟨7, 32⟩ n6Spine04240Tree n6Chunk04248Tree
theorem n6Spine04241_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04241Box n6Spine04241Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04240_ok n6Chunk04248_ok

def n6Spine04242Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n6Spine04242Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine04241Tree n6Chunk04249Tree
theorem n6Spine04242_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04242Box n6Spine04242Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04241_ok n6Chunk04249_ok

def n6Spine04243Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n6Spine04243Tree : CellTree5To9 :=
  .split 2 ⟨5, 16⟩ n6Spine04242Tree n6Chunk04250Tree
theorem n6Spine04243_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04243Box n6Spine04243Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04242_ok n6Chunk04250_ok

def n6Spine04244Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n6Spine04244Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04239Tree n6Spine04243Tree
theorem n6Spine04244_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04244Box n6Spine04244Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04239_ok n6Spine04243_ok

def n6Spine04246Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine04246Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Chunk04252Tree n6Chunk04253Tree
theorem n6Spine04246_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04246Box n6Spine04246Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04252_ok n6Chunk04253_ok

def n6Spine04247Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04247Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Chunk04251Tree n6Spine04246Tree
theorem n6Spine04247_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04247Box n6Spine04247Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04251_ok n6Spine04246_ok

def n6Spine04248Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04248Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n6Spine04247Tree n6Chunk04254Tree
theorem n6Spine04248_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04248Box n6Spine04248Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04247_ok n6Chunk04254_ok

def n6Spine04249Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04249Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Chunk04255Tree n6Chunk04256Tree
theorem n6Spine04249_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04249Box n6Spine04249Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04255_ok n6Chunk04256_ok

def n6Spine04250Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04250Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n6Spine04249Tree n6Chunk04257Tree
theorem n6Spine04250_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04250Box n6Spine04250Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04249_ok n6Chunk04257_ok

def n6Spine04251Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04251Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine04248Tree n6Spine04250Tree
theorem n6Spine04251_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04251Box n6Spine04251Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04248_ok n6Spine04250_ok

def n6Spine04252Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04252Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04251Tree n6Chunk04258Tree
theorem n6Spine04252_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04252Box n6Spine04252Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04251_ok n6Chunk04258_ok

def n6Spine04254Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04254Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Chunk04259Tree n6Chunk04260Tree
theorem n6Spine04254_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04254Box n6Spine04254Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04259_ok n6Chunk04260_ok

def n6Spine04255Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04255Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Chunk04261Tree n6Chunk04262Tree
theorem n6Spine04255_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04255Box n6Spine04255Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04261_ok n6Chunk04262_ok

def n6Spine04256Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04256Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine04254Tree n6Spine04255Tree
theorem n6Spine04256_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04256Box n6Spine04256Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04254_ok n6Spine04255_ok

def n6Spine04257Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04257Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04256Tree n6Chunk04263Tree
theorem n6Spine04257_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04257Box n6Spine04257Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04256_ok n6Chunk04263_ok

def n6Spine04258Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04258Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Chunk04264Tree n6Chunk04265Tree
theorem n6Spine04258_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04258Box n6Spine04258Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04264_ok n6Chunk04265_ok

def n6Spine04259Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04259Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine04257Tree n6Spine04258Tree
theorem n6Spine04259_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04259Box n6Spine04259Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04257_ok n6Spine04258_ok

def n6Spine04260Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04260Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Chunk04266Tree n6Chunk04267Tree
theorem n6Spine04260_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04260Box n6Spine04260Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04266_ok n6Chunk04267_ok

def n6Spine04261Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04261Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04260Tree n6Chunk04268Tree
theorem n6Spine04261_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04261Box n6Spine04261Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04260_ok n6Chunk04268_ok

def n6Spine04262Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04262Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Chunk04269Tree n6Chunk04270Tree
theorem n6Spine04262_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04262Box n6Spine04262Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04269_ok n6Chunk04270_ok

def n6Spine04263Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04263Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine04261Tree n6Spine04262Tree
theorem n6Spine04263_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04263Box n6Spine04263Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04261_ok n6Spine04262_ok

def n6Spine04264Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04264Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine04259Tree n6Spine04263Tree
theorem n6Spine04264_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04264Box n6Spine04264Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04259_ok n6Spine04263_ok

def n6Spine04265Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine04265Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Chunk04272Tree n6Chunk04273Tree
theorem n6Spine04265_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04265Box n6Spine04265Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04272_ok n6Chunk04273_ok

def n6Spine04266Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04266Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Chunk04271Tree n6Spine04265Tree
theorem n6Spine04266_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04266Box n6Spine04266Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04271_ok n6Spine04265_ok

def n6Spine04267Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04267Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04266Tree n6Chunk04274Tree
theorem n6Spine04267_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04267Box n6Spine04267Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04266_ok n6Chunk04274_ok

def n6Spine04268Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine04268Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Chunk04275Tree n6Chunk04276Tree
theorem n6Spine04268_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04268Box n6Spine04268Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04275_ok n6Chunk04276_ok

def n6Spine04269Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine04269Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04277Tree n6Chunk04278Tree
theorem n6Spine04269_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04269Box n6Spine04269Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04277_ok n6Chunk04278_ok

def n6Spine04270Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine04270Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine04269Tree n6Chunk04279Tree
theorem n6Spine04270_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04270Box n6Spine04270Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04269_ok n6Chunk04279_ok

def n6Spine04271Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04271Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine04268Tree n6Spine04270Tree
theorem n6Spine04271_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04271Box n6Spine04271Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04268_ok n6Spine04270_ok

def n6Spine04272Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04272Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04271Tree n6Chunk04280Tree
theorem n6Spine04272_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04272Box n6Spine04272Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04271_ok n6Chunk04280_ok

def n6Spine04273Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine04273Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine04267Tree n6Spine04272Tree
theorem n6Spine04273_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04273Box n6Spine04273Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04267_ok n6Spine04272_ok

def n6Spine04274Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩
def n6Spine04274Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04282Tree n6Chunk04283Tree
theorem n6Spine04274_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04274Box n6Spine04274Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04282_ok n6Chunk04283_ok

def n6Spine04275Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04275Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Chunk04281Tree n6Spine04274Tree
theorem n6Spine04275_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04275Box n6Spine04275Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04281_ok n6Spine04274_ok

def n6Spine04276Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine04276Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04284Tree n6Chunk04285Tree
theorem n6Spine04276_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04276Box n6Spine04276Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04284_ok n6Chunk04285_ok

def n6Spine04277Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩
def n6Spine04277Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04286Tree n6Chunk04287Tree
theorem n6Spine04277_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04277Box n6Spine04277Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04286_ok n6Chunk04287_ok

def n6Spine04278Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04278Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine04276Tree n6Spine04277Tree
theorem n6Spine04278_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04278Box n6Spine04278Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04276_ok n6Spine04277_ok

def n6Spine04279Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04279Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine04275Tree n6Spine04278Tree
theorem n6Spine04279_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04279Box n6Spine04279Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04275_ok n6Spine04278_ok

def n6Spine04280Box : CellBox5To9 :=
  ⟨⟨798035, 1797408⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04280Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Chunk04288Tree n6Chunk04289Tree
theorem n6Spine04280_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04280Box n6Spine04280Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04288_ok n6Chunk04289_ok

def n6Spine04281Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04281Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04279Tree n6Spine04280Tree
theorem n6Spine04281_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04281Box n6Spine04281Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04279_ok n6Spine04280_ok

def n6Spine04282Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine04282Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04290Tree n6Chunk04291Tree
theorem n6Spine04282_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04282Box n6Spine04282Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04290_ok n6Chunk04291_ok

def n6Spine04283Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩
def n6Spine04283Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04292Tree n6Chunk04293Tree
theorem n6Spine04283_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04283Box n6Spine04283Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04292_ok n6Chunk04293_ok

def n6Spine04284Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04284Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine04282Tree n6Spine04283Tree
theorem n6Spine04284_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04284Box n6Spine04284Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04282_ok n6Spine04283_ok

def n6Spine04285Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine04285Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Chunk04294Tree n6Chunk04295Tree
theorem n6Spine04285_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04285Box n6Spine04285Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Chunk04294_ok n6Chunk04295_ok

def n6Spine04286Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04286Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine04285Tree n6Chunk04296Tree
theorem n6Spine04286_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04286Box n6Spine04286Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04285_ok n6Chunk04296_ok

def n6Spine04287Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04287Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine04284Tree n6Spine04286Tree
theorem n6Spine04287_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04287Box n6Spine04287Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04284_ok n6Spine04286_ok

def n6Spine04288Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04288Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04287Tree n6Chunk04297Tree
theorem n6Spine04288_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04288Box n6Spine04288Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04287_ok n6Chunk04297_ok

def n6Spine04289Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine04289Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine04281Tree n6Spine04288Tree
theorem n6Spine04289_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04289Box n6Spine04289Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04281_ok n6Spine04288_ok

def n6Spine04290Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine04290Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine04273Tree n6Spine04289Tree
theorem n6Spine04290_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04290Box n6Spine04290Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04273_ok n6Spine04289_ok

def n6Spine04291Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨7879681, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine04291Tree : CellTree5To9 :=
  .split 2 ⟨23, 1024⟩ n6Chunk04298Tree n6Chunk04299Tree
theorem n6Spine04291_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04291Box n6Spine04291Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04298_ok n6Chunk04299_ok

def n6Spine04292Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine04292Tree : CellTree5To9 :=
  .split 0 ⟨7879681, 17974080⟩ n6Spine04291Tree n6Chunk04300Tree
theorem n6Spine04292_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04292Box n6Spine04292Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04291_ok n6Chunk04300_ok

def n6Spine04293Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine04293Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine04292Tree n6Chunk04301Tree
theorem n6Spine04293_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04293Box n6Spine04293Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04292_ok n6Chunk04301_ok

def n6Spine04294Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩
def n6Spine04294Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Chunk04302Tree n6Chunk04303Tree
theorem n6Spine04294_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04294Box n6Spine04294Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04302_ok n6Chunk04303_ok

def n6Spine04295Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine04295Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n6Spine04293Tree n6Spine04294Tree
theorem n6Spine04295_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04295Box n6Spine04295Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04293_ok n6Spine04294_ok

def n6Spine04296Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine04296Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04295Tree n6Chunk04304Tree
theorem n6Spine04296_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04296Box n6Spine04296Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04295_ok n6Chunk04304_ok

def n6Spine04297Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine04297Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Chunk04305Tree n6Chunk04306Tree
theorem n6Spine04297_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04297Box n6Spine04297Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04305_ok n6Chunk04306_ok

def n6Spine04298Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩
def n6Spine04298Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Chunk04307Tree n6Chunk04308Tree
theorem n6Spine04298_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04298Box n6Spine04298Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04307_ok n6Chunk04308_ok

def n6Spine04299Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine04299Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n6Spine04297Tree n6Spine04298Tree
theorem n6Spine04299_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04299Box n6Spine04299Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04297_ok n6Spine04298_ok

def n6Spine04300Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine04300Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04299Tree n6Chunk04309Tree
theorem n6Spine04300_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04300Box n6Spine04300Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04299_ok n6Chunk04309_ok

def n6Spine04301Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine04301Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine04296Tree n6Spine04300Tree
theorem n6Spine04301_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04301Box n6Spine04301Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04296_ok n6Spine04300_ok

def n6Spine04302Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine04302Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine04290Tree n6Spine04301Tree
theorem n6Spine04302_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04302Box n6Spine04302Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04290_ok n6Spine04301_ok

def n6Spine04303Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04303Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine04264Tree n6Spine04302Tree
theorem n6Spine04303_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04303Box n6Spine04303Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04264_ok n6Spine04302_ok

def n6Spine04304Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04304Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Chunk04310Tree n6Chunk04311Tree
theorem n6Spine04304_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04304Box n6Spine04304Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Chunk04310_ok n6Chunk04311_ok

def n6Spine04305Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04305Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04304Tree n6Chunk04312Tree
theorem n6Spine04305_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04305Box n6Spine04305Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04304_ok n6Chunk04312_ok

def n6Spine04306Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04306Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk04313Tree n6Chunk04314Tree
theorem n6Spine04306_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04306Box n6Spine04306Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04313_ok n6Chunk04314_ok

def n6Spine04307Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04307Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk04315Tree n6Chunk04316Tree
theorem n6Spine04307_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04307Box n6Spine04307Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04315_ok n6Chunk04316_ok

def n6Spine04308Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04308Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Spine04306Tree n6Spine04307Tree
theorem n6Spine04308_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04308Box n6Spine04308Tree = true :=
  n6f035_split_ax1 rfl rfl rfl rfl rfl n6Spine04306_ok n6Spine04307_ok

def n6Spine04309Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine04309Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04308Tree n6Chunk04317Tree
theorem n6Spine04309_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04309Box n6Spine04309Tree = true :=
  n6f035_split_ax0 rfl rfl rfl rfl rfl n6Spine04308_ok n6Chunk04317_ok

def n6Spine04310Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04310Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine04305Tree n6Spine04309Tree
theorem n6Spine04310_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04310Box n6Spine04310Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Spine04305_ok n6Spine04309_ok

def n6Spine04311Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04311Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Chunk04318Tree n6Chunk04319Tree
theorem n6Spine04311_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04311Box n6Spine04311Tree = true :=
  n6f035_split_ax2 rfl rfl rfl rfl rfl n6Chunk04318_ok n6Chunk04319_ok

end BerryEsseen
