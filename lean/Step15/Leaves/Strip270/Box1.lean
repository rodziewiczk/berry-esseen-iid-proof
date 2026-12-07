module

public import Step15.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip270

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (9/28), (271/840), 0, (288350141/10000000000), (18105358229/10000000000), (-58750000000000000000000/126737507597498371982457), 3⟩],
   [⟨4, (9/28), (271/840), (1/8), (94728001/625000000), (18105358229/10000000000), (-50000000000000000000000/126737507597498371982457), 3⟩],
   (-528179144772566321097004459719437306343/462553183109609246650000000000000000000)⟩

theorem checked5 : input5.check 15 strip270Cell5 strip270Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (9/28), (541/1680), (1/8), (804476703/5000000000), (9048296987/5000000000), (-6171875000000000000000/15834519726258862168491), 3⟩],
   [⟨4, (9/28), (541/1680), (3/16), (279630353/1250000000), (9048296987/5000000000), (-1875000000000000000000/5278173242086287389497), 3⟩],
   (-19579218356796875000/18476625619784127073)⟩

theorem checked6 : input6.check 15 strip270Cell6 strip270Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (541/1680), (271/840), (1/8), (161570887/1000000000), (18105358229/10000000000), (-50000000000000000000000/126737507597498371982457), 3⟩],
   [⟨4, (541/1680), (271/840), (3/16), (1121895291/5000000000), (18105358229/10000000000), (-45625000000000000000000/126737507597498371982457), 3⟩],
   (-321315085592550000000000/300026114609429587554193)⟩

theorem checked7 : input7.check 15 strip270Cell7 strip270Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (9/28), (271/840), (-13/16), (-397212093/500000000), (18105358229/10000000000), (-45625000000000000000000/126737507597498371982457), 3⟩],
   [⟨5, (9/28), (271/840), (-3/4), (-1833843631/2500000000), (18105358229/10000000000), (-13750000000000000000000/42245835865832790660819), 2⟩],
   (-388284977500000000/402220159225747171)⟩

theorem checked8 : input8.check 15 strip270Cell8 strip270Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (9/28), (271/840), (-3/4), (-1833843631/2500000000), (18105358229/10000000000), (-13750000000000000000000/42245835865832790660819), 2⟩],
   [⟨5, (9/28), (271/840), (-1/2), (-1209465211/2500000000), (18105358229/10000000000), (-23750000000000000000000/126737507597498371982457), 2⟩],
   (-1037521277539716746511/1678958922357928300000)⟩

theorem checked9 : input9.check 15 strip270Cell9 strip270Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip270Box1.domain 15)
  | 5 => some ⟨strip270Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip270Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip270Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip270Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip270Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip270Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip270
