module

public import Seventeen.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip294

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [(-1/4), (10431/8192)],
   [⟨5, (7/20), (59/168), 0, (6254771/250000000), (615041549/312500000), (-12734375000000000000000/25831745056259063698161), 3⟩],
   [⟨5, (7/20), (59/168), (1/4), (343570037/1250000000), (615041549/312500000), (-859375000000000000000/2348340459659914881651), 3⟩],
   (-62721692810474682197202082494598808037/55854062676485741687500000000000000000)⟩

theorem checked0 : input0.check 17 strip294Cell0 strip294Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨5, (7/20), (59/168), (1/4), (343570037/1250000000), (615041549/312500000), (-859375000000000000000/2348340459659914881651), 3⟩],
   [⟨5, (7/20), (59/168), (1/2), (670705379/1250000000), (615041549/312500000), (-6171875000000000000000/25831745056259063698161), 2⟩],
   (-4570467978465000000/6255655019766403069)⟩

theorem checked1 : input1.check 17 strip294Cell1 strip294Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (7/20), (59/168), (-1/2), (-1003523437/2000000000), (615041549/312500000), (-6171875000000000000000/25831745056259063698161), 2⟩],
   [⟨6, (7/20), (59/168), 0, (70121/25000000), (615041549/312500000), (3125000000000000000000/206653960493415239601741), 2⟩],
   (39895000000/434042336637)⟩

theorem checked2 : input2.check 17 strip294Cell2 strip294Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (7/20), (59/168), 0, (70121/25000000), (615041549/312500000), (3125000000000000000000/206653960493415239601741), 2⟩],
   [⟨6, (7/20), (59/168), (1/4), (25633919/100000000), (615041549/312500000), (29375000000000000000000/206653960493415239601741), 2⟩],
   (79790000000/144680778879)⟩

theorem checked3 : input3.check 17 strip294Cell3 strip294Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨6, (7/20), (59/168), (1/4), (25633919/100000000), (615041549/312500000), (29375000000000000000000/206653960493415239601741), 2⟩],
   [⟨6, (7/20), (59/168), (1/2), (5053428651/10000000000), (615041549/312500000), (55625000000000000000000/206653960493415239601741), 3⟩],
   (438845000000/434042336637)⟩

theorem checked4 : input4.check 17 strip294Cell4 strip294Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (7/20), (59/168), (-1/2), (-4026520547/10000000000), (615041549/312500000), (55625000000000000000000/206653960493415239601741), 3⟩],
   [⟨7, (7/20), (59/168), 0, (757473283/5000000000), (615041549/312500000), (108125000000000000000000/206653960493415239601741), 4⟩],
   (517309069315695831/482269262930000000)⟩

theorem checked5 : input5.check 17 strip294Cell5 strip294Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip294Box0.domain 17)
  | 0 => some ⟨strip294Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip294Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip294Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip294Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip294Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip294Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip294Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip294
