module

public import Step16.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip247

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (247/840), (31/105), (-1/2), (-4265559173/10000000000), (3649197719/2000000000), (-16062500000/23947860027), 4⟩],
   [⟨4, (247/840), (31/105), 0, (289608457/10000000000), (3649197719/2000000000), (-9500000000/23947860027), 3⟩],
   (-1113924292455808500342269817097717259193/898485399073029468593750000000000000000)⟩

theorem checked5 : input5.check 16 strip247Cell5 strip247Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (247/840), (31/105), 0, (289608457/10000000000), (3649197719/2000000000), (-9500000000/23947860027), 3⟩],
   [⟨4, (247/840), (31/105), (1/8), (758533371/5000000000), (3649197719/2000000000), (-7859375000/23947860027), 2⟩],
   (-11588716622952000000/11197965394762809377)⟩

theorem checked6 : input6.check 16 strip247Cell6 strip247Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (247/840), (33/112), (1/8), (404326799/2500000000), (18235282017/10000000000), (-1289062500/3988967941), 3⟩],
   [⟨4, (247/840), (33/112), (3/16), (2243165411/10000000000), (18235282017/10000000000), (-1152343750/3988967941), 2⟩],
   (-449156105424372500/472014940647056677)⟩

theorem checked7 : input7.check 16 strip247Cell7 strip247Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (33/112), (31/105), (1/8), (202685109/1250000000), (3649197719/2000000000), (-7859375000/23947860027), 2⟩],
   [⟨4, (33/112), (31/105), (3/16), (2247271187/10000000000), (3649197719/2000000000), (-7039062500/23947860027), 2⟩],
   (-1219128115086700000/1262294970560238857)⟩

theorem checked8 : input8.check 16 strip247Cell8 strip247Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (247/840), (33/112), (-13/16), (-1551215557/2000000000), (18235282017/10000000000), (-1152343750/3988967941), 2⟩],
   [⟨5, (247/840), (33/112), (-3/4), (-3561889691/5000000000), (18235282017/10000000000), (-1015625000/3988967941), 2⟩],
   (-399260635242297500/472014940647056677)⟩

theorem checked9 : input9.check 16 strip247Cell9 strip247Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (33/112), (31/105), (-13/16), (-387920187/500000000), (3649197719/2000000000), (-7039062500/23947860027), 2⟩],
   [⟨5, (33/112), (31/105), (-3/4), (-3563938887/5000000000), (3649197719/2000000000), (-6218750000/23947860027), 2⟩],
   (-1086601195234100000/1262294970560238857)⟩

theorem checked10 : input10.check 16 strip247Cell10 strip247Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (247/840), (31/105), (-3/4), (-451665031/625000000), (3649197719/2000000000), (-6218750000/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), (-1/2), (-930634081/2000000000), (3649197719/2000000000), (-2937500000/23947860027), 2⟩],
   (-350713216725152129084839869/531903356251233445407500000)⟩

theorem checked11 : input11.check 16 strip247Cell11 strip247Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip247Box1.domain 16)
  | 5 => some ⟨strip247Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip247Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip247Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip247Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip247Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip247Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip247Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip247Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip247
