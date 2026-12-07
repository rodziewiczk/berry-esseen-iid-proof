module
public import SmallMoments.Partition
@[expose] public section
namespace Sharp.SmallMoments.Boxes
def entries : Array Box := #[
  ⟨(-10000),(-5000),10000,11000⟩,
  ⟨(-5000),0,10000,11000⟩,
  ⟨0,1250,10000,11000⟩,
  ⟨1250,2500,10000,11000⟩,
  ⟨2500,3125,10000,10250⟩,
  ⟨5000,10000,10000,11000⟩,
  ⟨2500,3125,10250,10500⟩,
  ⟨3125,3750,10250,10500⟩,
  ⟨2500,3750,10500,11000⟩,
  ⟨3750,5000,10500,11000⟩,
  ⟨(-10000),(-5000),11000,12000⟩,
  ⟨(-5000),0,11000,12000⟩,
  ⟨0,2500,11000,12000⟩,
  ⟨2500,5000,11000,12000⟩,
  ⟨5000,6250,11000,12000⟩,
  ⟨6250,7500,11000,12000⟩,
  ⟨7500,10000,11000,12000⟩,
  ⟨(-30000),(-10000),12000,14000⟩,
  ⟨(-10000),(-5000),12000,14000⟩,
  ⟨(-5000),0,12000,14000⟩,
  ⟨0,5000,12000,14000⟩,
  ⟨5000,7500,12000,13000⟩,
  ⟨7500,10000,12000,13000⟩,
  ⟨10000,15000,12000,14000⟩,
  ⟨5000,7500,13000,14000⟩,
  ⟨7500,10000,13000,14000⟩,
  ⟨(-30000),(-10000),14000,17000⟩,
  ⟨(-10000),(-5000),14000,17000⟩,
  ⟨(-5000),0,14000,17000⟩,
  ⟨0,5000,14000,17000⟩,
  ⟨5000,10000,14000,17000⟩,
  ⟨10000,15000,14000,17000⟩,
  ⟨15000,20000,14000,17000⟩,
  ⟨(-30000),(-10000),17000,20000⟩,
  ⟨(-10000),(-5000),17000,20000⟩,
  ⟨(-5000),0,17000,20000⟩,
  ⟨0,5000,17000,20000⟩,
  ⟨5000,10000,17000,20000⟩,
  ⟨10000,15000,17000,20000⟩,
  ⟨15000,20000,17000,20000⟩,
  ⟨(-50000),50000,20000,50000⟩]
def boxes (i : ℕ) := entries.getD i ⟨0,0,0,0⟩
def partition : Cover := (.skew 3750 (.moment 13000 (.skew 0 (.moment 11000 (.skew (-10000) .empty (.moment 10500 (.skew (-5000) (.useBox 0) (.useBox 1)) (.skew (-5000) (.useBox 0) (.useBox 1)))) (.skew (-10000) .empty (.skew (-5000) (.moment 12000 (.useBox 10) (.useBox 18)) (.moment 12000 (.useBox 11) (.useBox 19))))) (.moment 11000 (.skew 2500 (.moment 10500 (.skew 1250 (.useBox 2) (.useBox 3)) (.skew 1250 (.useBox 2) (.useBox 3))) (.moment 10500 (.skew 3125 (.moment 10250 (.useBox 4) (.useBox 6)) (.moment 10250 .empty (.useBox 7))) (.useBox 8))) (.skew 2500 (.skew 1250 (.moment 12000 (.useBox 12) (.useBox 20)) (.moment 12000 (.useBox 12) (.useBox 20))) (.skew 3125 (.moment 12000 (.useBox 13) (.useBox 20)) (.moment 12000 (.useBox 13) (.useBox 20)))))) (.skew 0 (.skew (-10000) (.moment 17000 (.skew (-30000) .empty (.moment 14000 (.useBox 17) (.useBox 26))) (.skew (-30000) (.moment 20000 .empty (.useBox 40)) (.moment 20000 (.useBox 33) (.useBox 40)))) (.moment 17000 (.skew (-5000) (.moment 14000 (.useBox 18) (.useBox 27)) (.moment 14000 (.useBox 19) (.useBox 28))) (.skew (-5000) (.moment 20000 (.useBox 34) (.useBox 40)) (.moment 20000 (.useBox 35) (.useBox 40))))) (.skew 2500 (.moment 17000 (.skew 1250 (.moment 14000 (.useBox 20) (.useBox 29)) (.moment 14000 (.useBox 20) (.useBox 29))) (.skew 1250 (.moment 20000 (.useBox 36) (.useBox 40)) (.moment 20000 (.useBox 36) (.useBox 40)))) (.moment 17000 (.skew 3125 (.moment 14000 (.useBox 20) (.useBox 29)) (.moment 14000 (.useBox 20) (.useBox 29))) (.skew 3125 (.moment 20000 (.useBox 36) (.useBox 40)) (.moment 20000 (.useBox 36) (.useBox 40))))))) (.moment 13000 (.skew 10000 (.moment 11000 (.skew 6250 (.moment 10500 .empty (.skew 5000 (.useBox 9) (.useBox 5))) (.useBox 5)) (.skew 6250 (.skew 5000 (.moment 12000 (.useBox 13) (.useBox 20)) (.moment 12000 (.useBox 14) (.useBox 21))) (.skew 7500 (.moment 12000 (.useBox 15) (.useBox 21)) (.moment 12000 (.useBox 16) (.useBox 22))))) .empty) (.skew 10000 (.skew 6250 (.moment 17000 (.skew 5000 (.moment 14000 (.useBox 20) (.useBox 29)) (.moment 14000 (.useBox 24) (.useBox 30))) (.skew 5000 (.moment 20000 (.useBox 36) (.useBox 40)) (.moment 20000 (.useBox 37) (.useBox 40)))) (.moment 17000 (.skew 7500 (.moment 14000 (.useBox 24) (.useBox 30)) (.moment 14000 (.useBox 25) (.useBox 30))) (.skew 7500 (.moment 20000 (.useBox 37) (.useBox 40)) (.moment 20000 (.useBox 37) (.useBox 40))))) (.moment 17000 (.skew 20000 (.skew 15000 (.moment 14000 (.useBox 23) (.useBox 31)) (.moment 14000 .empty (.useBox 32))) .empty) (.skew 20000 (.skew 15000 (.moment 20000 (.useBox 38) (.useBox 40)) (.moment 20000 (.useBox 39) (.useBox 40))) (.moment 20000 .empty (.useBox 40)))))))
theorem covers_all : partition.check boxes 41 ⟨-50000,50000,10000,50000⟩ = true := by decide +kernel
end Sharp.SmallMoments.Boxes
