module

public import BerryEsseen.Certificates.FiveToNineCellDefs

/-! # Whole-Cell Count Certificate Chunks for `n = 9` (Slice 020) -/

@[expose] public section

namespace BerryEsseen

def n9Chunk02400Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n9Chunk02400Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩
    (.split 2 ⟨5, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66635, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨65066, 65536⟩, ⟨0, 1⟩), ⟨117054, 100000⟩, (some ⟨(.splitA0 ⟨190757, 561690⟩ .pruneRho (.splitA1 ⟨1542077, 8987040⟩ .pruneRho (.splitA0 ⟨190757, 374460⟩ .pruneRho (.splitA1 ⟨1542077, 5991360⟩ .pruneRho .keep)))), ⟨190757, 374460⟩, ⟨190757, 280845⟩, ⟨1542077, 5991360⟩, ⟨1542077, 4493520⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n9Chunk02400_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Chunk02400Box n9Chunk02400Tree = true := by
  prawitz_kernel_rfl

def n9Chunk02401Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n9Chunk02401Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩
    (.split 2 ⟨5, 16⟩
      (.pruneTangent [])
      (.pruneTangent []))
    (.split 2 ⟨5, 16⟩
      (.pruneTangent [])
      (.pruneTangent []))

theorem n9Chunk02401_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Chunk02401Box n9Chunk02401Tree = true := by
  prawitz_kernel_rfl

def n9Chunk02402Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩

def n9Chunk02402Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩
    (.pruneTangent [])
    (.pruneTangent [])

theorem n9Chunk02402_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Chunk02402Box n9Chunk02402Tree = true := by
  prawitz_kernel_rfl

end BerryEsseen
