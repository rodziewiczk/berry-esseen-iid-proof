module

public import Step15.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip279

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (93/280), (1/3), (-1/2), (-983923603/2000000000), (2282177323/1250000000), (-5000000000000000000000/18257418579977929979849), 2⟩],
   [⟨5, (93/280), (1/3), (-1/4), (-2425544499/10000000000), (2282177323/1250000000), (-2500000000000000000000/18257418579977929979849), 2⟩],
   (-6366934314865071265501761485558204637/16048344037799844232000000000000000000)⟩

theorem checked3 : input3.check 15 strip279Cell3 strip279Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (93/280), (1/3), (-1/4), (-2425544499/10000000000), (2282177323/1250000000), (-2500000000000000000000/18257418579977929979849), 2⟩],
   [⟨5, (93/280), (1/3), 0, (115654123/10000000000), (2282177323/1250000000), 0, 2⟩],
   (174540625000/5119279228437)⟩

theorem checked4 : input4.check 15 strip279Cell4 strip279Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (93/280), (1/3), 0, (115654123/10000000000), (2282177323/1250000000), 0, 2⟩],
   [⟨5, (93/280), (1/3), (1/16), (75278613/1000000000), (2282177323/1250000000), (2441406250000000000/71318041343186044419), 2⟩],
   (261810937500/1706426409479)⟩

theorem checked5 : input5.check 15 strip279Cell5 strip279Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (93/280), (559/1680), (1/16), (53179093/625000000), (18249251569/10000000000), (78125000000000000000/1996011890430655968801), 2⟩],
   [⟨5, (93/280), (559/1680), (1/8), (743687701/5000000000), (18249251569/10000000000), (48828125000000000000/665337296810218656267), 2⟩],
   (1396325000000/5119279228437)⟩

theorem checked6 : input6.check 15 strip279Cell6 strip279Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (559/1680), (1/3), (1/16), (841949941/10000000000), (2282177323/1250000000), (2441406250000000000/71318041343186044419), 2⟩],
   [⟨5, (559/1680), (1/3), (1/8), (1478335827/10000000000), (2282177323/1250000000), (4882812500000000000/71318041343186044419), 2⟩],
   (754015500000000/2952683172037027)⟩

theorem checked7 : input7.check 15 strip279Cell7 strip279Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (93/280), (559/1680), (1/8), (743687701/5000000000), (18249251569/10000000000), (48828125000000000000/665337296810218656267), 2⟩],
   [⟨5, (93/280), (559/1680), (3/16), (1061143837/5000000000), (18249251569/10000000000), (214843750000000000000/1996011890430655968801), 2⟩],
   (38020443154781929751/102385584568740000000)⟩

theorem checked8 : input8.check 15 strip279Cell8 strip279Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (559/1680), (1/3), (1/8), (1478335827/10000000000), (2282177323/1250000000), (4882812500000000000/71318041343186044419), 2⟩],
   [⟨5, (559/1680), (1/3), (3/16), (211323207/1000000000), (2282177323/1250000000), (2441406250000000000/23772680447728681473), 2⟩],
   (26321845261002874443/70977960866274687500)⟩

theorem checked9 : input9.check 15 strip279Cell9 strip279Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨6, (832167934105273/2500000000000000), (1/3), (-13/16), (-929438939/1250000000), (2282177323/1250000000), (2441406250000000000/23772680447728681473), 2⟩],
   [⟨6, (832167934105273/2500000000000000), (1/3), (-3/4), (-10429233/15625000), (2282177323/1250000000), (9765625000000000000/71318041343186044419), 2⟩],
   (242477316038150062187500000000000000000/654040942964091545561695511848322935479)⟩

theorem checked10 : input10.check 15 strip279Cell10 strip279Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip279Box1.domain 15)
  | 3 => some ⟨strip279Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip279Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip279Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip279Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip279Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip279Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip279Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip279Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip279Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip279
