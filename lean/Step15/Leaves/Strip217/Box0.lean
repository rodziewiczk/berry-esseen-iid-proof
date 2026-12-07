module

public import Step15.CountPlacement.Strip217

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip217

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (31/120), (29/112), 0, (38332479/500000000), (8482730243/5000000000), (126953125000000000000/1855597240853704880973), 2⟩],
   [⟨4, (31/120), (29/112), (1/16), (88199299/625000000), (8482730243/5000000000), (195312500000000000000/1855597240853704880973), 2⟩],
   (119685000000/268369891649)⟩

theorem checked0 : input0.check 15 strip217Cell0 strip217Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (29/112), (109/420), 0, (23458037/312500000), (8489063593/5000000000), (7812500000000000000/123798844081227355299), 2⟩],
   [⟨4, (29/112), (109/420), (1/16), (697390671/5000000000), (8489063593/5000000000), (37109375000000000000/371396532243682065897), 2⟩],
   (4468240000000/10543774587827)⟩

theorem checked1 : input1.check 15 strip217Cell1 strip217Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (31/120), (109/420), (1/16), (1306510247/10000000000), (8489063593/5000000000), (37109375000000000000/371396532243682065897), 2⟩],
   [⟨4, (31/120), (109/420), (1/8), (1948269803/10000000000), (8489063593/5000000000), (50781250000000000000/371396532243682065897), 2⟩],
   (159580000000/268369891649)⟩

theorem checked2 : input2.check 15 strip217Cell2 strip217Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (31/120), (109/420), (1/8), (1948269803/10000000000), (8489063593/5000000000), (50781250000000000000/371396532243682065897), 2⟩],
   [⟨4, (31/120), (109/420), (3/16), (2586807651/10000000000), (8489063593/5000000000), (21484375000000000000/123798844081227355299), 2⟩],
   (199475000000/268369891649)⟩

theorem checked3 : input3.check 15 strip217Cell3 strip217Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (31/120), (29/112), (3/16), (2691927159/10000000000), (8482730243/5000000000), (332031250000000000000/1855597240853704880973), 2⟩],
   [⟨4, (31/120), (29/112), (1/4), (415803073/1250000000), (8482730243/5000000000), (400390625000000000000/1855597240853704880973), 3⟩],
   (239370000000/268369891649)⟩

theorem checked4 : input4.check 15 strip217Cell4 strip217Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (29/112), (109/420), (3/16), (535015749/2000000000), (8489063593/5000000000), (21484375000000000000/123798844081227355299), 2⟩],
   [⟨4, (29/112), (109/420), (1/4), (3309550773/10000000000), (8489063593/5000000000), (78125000000000000000/371396532243682065897), 2⟩],
   (9159892000000/10543774587827)⟩

theorem checked5 : input5.check 15 strip217Cell5 strip217Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (31/120), (29/112), (1/4), (415803073/1250000000), (8482730243/5000000000), (400390625000000000000/1855597240853704880973), 3⟩],
   [⟨4, (31/120), (29/112), (5/16), (1977949463/5000000000), (8482730243/5000000000), (156250000000000000000/618532413617901626991), 3⟩],
   (279265000000/268369891649)⟩

theorem checked6 : input6.check 15 strip217Cell6 strip217Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨4, (29/112), (109/420), (1/4), (3309550773/10000000000), (8489063593/5000000000), (78125000000000000000/371396532243682065897), 2⟩],
   [⟨4, (29/112), (109/420), (5/16), (3939129237/10000000000), (8489063593/5000000000), (91796875000000000000/371396532243682065897), 3⟩],
   (10723776000000/10543774587827)⟩

theorem checked7 : input7.check 15 strip217Cell7 strip217Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(19/32),
   [(3/2)],
   [⟨5, (31/120), (109/420), (-11/16), (-4971066303/10000000000), (8489063593/5000000000), (91796875000000000000/371396532243682065897), 3⟩],
   [⟨5, (31/120), (109/420), (-5/8), (-4156329803/10000000000), (8489063593/5000000000), (3906250000000000000/13755427120136372811), 3⟩],
   (319160000000/268369891649)⟩

theorem checked8 : input8.check 15 strip217Cell8 strip217Box0.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(19/32),
   [(3/2)],
   [⟨5, (31/120), (109/420), (-5/8), (-4156329803/10000000000), (8489063593/5000000000), (3906250000000000000/13755427120136372811), 3⟩],
   [⟨5, (31/120), (109/420), (-1/2), (-2553264529/10000000000), (8489063593/5000000000), (132812500000000000000/371396532243682065897), 3⟩],
   (398950000000/268369891649)⟩

theorem checked9 : input9.check 15 strip217Cell9 strip217Box0.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(19/32),
   [(3/2)],
   [⟨5, (31/120), (109/420), (-1/2), (-2553264529/10000000000), (8489063593/5000000000), (132812500000000000000/371396532243682065897), 3⟩],
   [⟨5, (31/120), (109/420), 0, (3351763057/10000000000), (8489063593/5000000000), (242187500000000000000/371396532243682065897), 4⟩],
   (286841553966194001/167731182280625000)⟩

theorem checked10 : input10.check 15 strip217Cell10 strip217Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip217Box0.domain 15)
  | 0 => some ⟨strip217Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip217Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip217Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip217Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip217Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip217Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip217Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip217Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip217Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip217Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip217Cell10, input10.certify checked10⟩
  | _ => none

theorem covers0 : strip217Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip217
