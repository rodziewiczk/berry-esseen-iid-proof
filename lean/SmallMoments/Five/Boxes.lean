module
public import SmallMoments.Partition
@[expose] public section
namespace Sharp.SmallMoments.Five.Boxes
def entries : Array Box := #[
  ⟨(-10000),(-5000),10000,11000⟩,
  ⟨(-5000),0,10000,11000⟩,
  ⟨0,1250,10000,11000⟩,
  ⟨1250,1875,10000,10500⟩,
  ⟨1875,2500,10000,10250⟩,
  ⟨2500,3125,10000,10500⟩,
  ⟨3125,3750,10000,10500⟩,
  ⟨3750,5000,10000,11000⟩,
  ⟨5000,10000,10000,11000⟩,
  ⟨1875,2500,10250,10500⟩,
  ⟨1250,2500,10500,11000⟩,
  ⟨2500,3750,10500,11000⟩,
  ⟨(-10000),(-5000),11000,12000⟩,
  ⟨(-5000),0,11000,12000⟩,
  ⟨0,2500,11000,12000⟩,
  ⟨2500,5000,11000,12000⟩,
  ⟨5000,10000,11000,12000⟩,
  ⟨(-60000),(-10000),12000,14000⟩,
  ⟨(-10000),(-5000),12000,14000⟩,
  ⟨(-5000),0,12000,14000⟩,
  ⟨0,5000,12000,14000⟩,
  ⟨5000,7500,12000,14000⟩,
  ⟨7500,10000,12000,14000⟩,
  ⟨10000,60000,12000,14000⟩,
  ⟨(-60000),(-10000),14000,17000⟩,
  ⟨(-10000),(-5000),14000,17000⟩,
  ⟨(-5000),0,14000,17000⟩,
  ⟨0,5000,14000,17000⟩,
  ⟨5000,10000,14000,17000⟩,
  ⟨10000,60000,14000,17000⟩,
  ⟨(-60000),(-10000),17000,20000⟩,
  ⟨(-10000),(-5000),17000,20000⟩,
  ⟨(-5000),0,17000,20000⟩,
  ⟨0,5000,17000,20000⟩,
  ⟨5000,10000,17000,20000⟩,
  ⟨10000,60000,17000,20000⟩,
  ⟨(-60000),60000,20000,60000⟩]
def boxes (i : ℕ) := entries.getD i ⟨0,0,0,0⟩
def partition : Cover := (.skew 2500 (.moment 12000 (.skew 0 (.moment 10500 (.skew (-5000) .empty (.useBox 1)) (.skew (-5000) (.skew (-10000) .empty (.moment 11000 (.useBox 0) (.useBox 12))) (.moment 11000 (.useBox 1) (.useBox 13)))) (.moment 10500 (.skew 1875 (.skew 1250 (.useBox 2) (.useBox 3)) (.moment 10250 (.useBox 4) (.useBox 9))) (.skew 1875 (.skew 1250 (.moment 11000 (.useBox 2) (.useBox 14)) (.moment 11000 (.useBox 10) (.useBox 14))) (.moment 11000 (.useBox 10) (.useBox 14))))) (.skew 0 (.moment 17000 (.skew (-5000) (.skew (-10000) (.moment 14000 (.useBox 17) (.useBox 24)) (.moment 14000 (.useBox 18) (.useBox 25))) (.moment 14000 (.useBox 19) (.useBox 26))) (.skew (-5000) (.skew (-10000) (.moment 20000 (.useBox 30) (.useBox 36)) (.moment 20000 (.useBox 31) (.useBox 36))) (.moment 20000 (.useBox 32) (.useBox 36)))) (.moment 17000 (.skew 1875 (.skew 1250 (.moment 14000 (.useBox 20) (.useBox 27)) (.moment 14000 (.useBox 20) (.useBox 27))) (.moment 14000 (.useBox 20) (.useBox 27))) (.skew 1875 (.skew 1250 (.moment 20000 (.useBox 33) (.useBox 36)) (.moment 20000 (.useBox 33) (.useBox 36))) (.moment 20000 (.useBox 33) (.useBox 36)))))) (.moment 12000 (.skew 5000 (.moment 10500 (.skew 3750 (.skew 3125 (.useBox 5) (.useBox 6)) (.useBox 7)) (.skew 3750 (.skew 3125 (.moment 11000 (.useBox 11) (.useBox 15)) (.moment 11000 (.useBox 11) (.useBox 15))) (.moment 11000 (.useBox 7) (.useBox 15)))) (.moment 10500 .empty (.skew 10000 (.skew 7500 (.moment 11000 (.useBox 8) (.useBox 16)) (.moment 11000 (.useBox 8) (.useBox 16))) .empty))) (.skew 5000 (.moment 17000 (.skew 3750 (.skew 3125 (.moment 14000 (.useBox 20) (.useBox 27)) (.moment 14000 (.useBox 20) (.useBox 27))) (.moment 14000 (.useBox 20) (.useBox 27))) (.skew 3750 (.skew 3125 (.moment 20000 (.useBox 33) (.useBox 36)) (.moment 20000 (.useBox 33) (.useBox 36))) (.moment 20000 (.useBox 33) (.useBox 36)))) (.moment 17000 (.skew 10000 (.skew 7500 (.moment 14000 (.useBox 21) (.useBox 28)) (.moment 14000 (.useBox 22) (.useBox 28))) (.moment 14000 (.useBox 23) (.useBox 29))) (.skew 10000 (.skew 7500 (.moment 20000 (.useBox 34) (.useBox 36)) (.moment 20000 (.useBox 34) (.useBox 36))) (.moment 20000 (.useBox 35) (.useBox 36)))))))
theorem covers_all : partition.check boxes 37 ⟨-60000,60000,10000,60000⟩ = true := by decide +kernel
end Sharp.SmallMoments.Five.Boxes
