module

public import SmallMoments.Partition

/-! The 29 conditioning rectangles in archive order. Index zero corresponds
to rectangle-001.json. The proof checks each leaf of the partition. -/

@[expose] public section
namespace Sharp.SmallMoments.Compact.Catalog

def entries : Array Box := #[
  ⟨-16729, -10000, 16000, 18403⟩,
  ⟨-13711, -10000, 14200, 16000⟩,
  ⟨-10000, -3000, 14200, 16000⟩,
  ⟨-10000, -3000, 16000, 18403⟩,
  ⟨-3000, 0, 14200, 16000⟩,
  ⟨-3000, 0, 16000, 18403⟩,
  ⟨0, 2500, 14200, 14750⟩,
  ⟨0, 2500, 14750, 16000⟩,
  ⟨0, 2500, 16000, 18403⟩,
  ⟨2500, 3750, 14200, 14750⟩,
  ⟨2500, 5000, 14750, 16000⟩,
  ⟨2500, 5000, 16000, 18403⟩,
  ⟨3750, 5000, 14200, 14750⟩,
  ⟨5000, 6250, 14200, 14750⟩,
  ⟨5000, 7500, 14750, 16000⟩,
  ⟨5000, 7500, 16000, 18403⟩,
  ⟨6250, 7500, 14200, 14750⟩,
  ⟨7500, 9750, 14200, 14750⟩,
  ⟨7500, 9750, 14750, 16000⟩,
  ⟨7500, 9750, 16000, 18000⟩,
  ⟨7500, 12000, 18000, 18403⟩,
  ⟨9750, 12000, 14200, 14750⟩,
  ⟨9750, 12000, 14750, 16000⟩,
  ⟨9750, 12000, 16000, 18000⟩,
  ⟨12000, 13711, 14748, 16000⟩,
  ⟨12000, 14125, 16000, 18000⟩,
  ⟨12000, 16250, 18000, 18403⟩,
  ⟨14125, 16240, 16316, 18000⟩,
  ⟨16250, 16729, 18008, 18403⟩]

def box (i : ℕ) : Box := entries[i]?.getD ⟨0,0,0,0⟩

def band : Box := ⟨-18403,18403,14200,18403⟩

def tree : Cover :=
  
  (.skew (6250) 
  (.skew (0) (.moment 16316 
  (.skew (-10000) (.moment 14750 
  (.skew (-13711) .empty (.useBox 1)) 
  (.skew (-13711) 
  (.skew (-16729) .empty (.moment 16000 .empty (.useBox 0))) (.moment 16000 (.useBox 1) (.useBox 0)))) (.moment 14750 
  (.skew (-3000) (.useBox 2) (.useBox 4)) 
  (.skew (-3000) (.moment 16000 (.useBox 2) (.useBox 3)) (.moment 16000 (.useBox 4) (.useBox 5))))) 
  (.skew (-10000) 
  (.skew (-13711) (.moment 18008 
  (.skew (-16729) .empty (.useBox 0)) 
  (.skew (-16729) .empty (.useBox 0))) (.useBox 0)) (.moment 18008 
  (.skew (-3000) (.useBox 3) (.useBox 5)) 
  (.skew (-3000) (.useBox 3) (.useBox 5))))) (.moment 16316 
  (.skew (3750) (.moment 14750 
  (.skew (2500) (.useBox 6) (.useBox 9)) 
  (.skew (2500) (.moment 16000 (.useBox 7) (.useBox 8)) (.moment 16000 (.useBox 10) (.useBox 11)))) (.moment 14750 
  (.skew (5000) (.useBox 12) (.useBox 13)) 
  (.skew (5000) (.moment 16000 (.useBox 10) (.useBox 11)) (.moment 16000 (.useBox 14) (.useBox 15))))) 
  (.skew (3750) (.moment 18008 
  (.skew (2500) (.useBox 8) (.useBox 11)) 
  (.skew (2500) (.useBox 8) (.useBox 11))) (.moment 18008 
  (.skew (5000) (.useBox 11) (.useBox 15)) 
  (.skew (5000) (.useBox 11) (.useBox 15)))))) 
  (.skew (14125) (.moment 16316 
  (.skew (12000) (.moment 14750 
  (.skew (9750) 
  (.skew (7500) (.useBox 16) (.useBox 17)) (.useBox 21)) 
  (.skew (9750) 
  (.skew (7500) (.moment 16000 (.useBox 14) (.useBox 15)) (.moment 16000 (.useBox 18) (.useBox 19))) (.moment 16000 (.useBox 22) (.useBox 23)))) (.moment 14750 
  (.skew (13711) (.moment 14748 .empty (.useBox 24)) .empty) 
  (.skew (13711) (.moment 16000 (.useBox 24) (.useBox 25)) (.moment 16000 .empty (.useBox 25))))) 
  (.skew (12000) 
  (.skew (9750) (.moment 18008 
  (.skew (7500) (.useBox 15) (.moment 18000 (.useBox 19) (.useBox 20))) 
  (.skew (7500) (.useBox 15) (.useBox 20))) (.moment 18008 (.moment 18000 (.useBox 23) (.useBox 20)) (.useBox 20))) (.moment 18008 
  (.skew (13711) (.moment 18000 (.useBox 25) (.useBox 26)) (.moment 18000 (.useBox 25) (.useBox 26))) (.useBox 26)))) (.moment 16316 .empty 
  (.skew (16250) (.moment 18008 
  (.skew (16240) (.moment 18000 (.useBox 27) (.useBox 26)) (.moment 18000 .empty (.useBox 26))) (.useBox 26)) (.moment 18008 .empty 
  (.skew (16729) (.useBox 28) .empty))))))

theorem inventory : entries.size = 29 := by decide +kernel

theorem checked : tree.check box 29 band = true := by decide +kernel

end Sharp.SmallMoments.Compact.Catalog
