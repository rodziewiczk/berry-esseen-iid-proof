module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel37
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel38
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel39
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel40
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel41
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel42
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel43
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel44
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel45
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel46
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel47
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel48
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel49
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel50
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel51
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel52
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel53
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel54
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel55
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel56
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel57
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel58
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel59
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel60
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel61
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel62

/- The endpoint comparison reduces the panel entries to their rational coordinates. -/
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel37
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel38
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel39
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel40
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel41
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel42
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel43
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel44
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel45
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel46
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel47
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel48
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel49
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel50
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel51
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel52
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel53
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel54
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel55
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel56
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel57
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel58
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel59
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel60
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel61
import all BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Panel62

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

def entriesB0 : List DirectPanelEntry1011 := [
  entry_B0_37,
  entry_B0_38,
  entry_B0_39,
  entry_B0_40,
  entry_B0_41,
  entry_B0_42,
  entry_B0_43,
  entry_B0_44,
  entry_B0_45,
  entry_B0_46,
  entry_B0_47,
  entry_B0_48,
  entry_B0_49,
  entry_B0_50,
  entry_B0_51,
  entry_B0_52,
  entry_B0_53,
  entry_B0_54,
  entry_B0_55,
  entry_B0_56,
  entry_B0_57,
  entry_B0_58,
  entry_B0_59,
  entry_B0_60,
  entry_B0_61,
  entry_B0_62
]

theorem coverB0_ok :
    checkDirectPanelCover1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0
      ⟨37, 100⟩ ⟨63, 100⟩ entriesB0 verifiedSpecsB0 = true :=
  checkDirectPanelCover1011Discharged_of_parts cfgB0_ok (by decide)
    (directPanelAllDischarged_cons entry_B0_37_ok
    (directPanelAllDischarged_cons entry_B0_38_ok
    (directPanelAllDischarged_cons entry_B0_39_ok
    (directPanelAllDischarged_cons entry_B0_40_ok
    (directPanelAllDischarged_cons entry_B0_41_ok
    (directPanelAllDischarged_cons entry_B0_42_ok
    (directPanelAllDischarged_cons entry_B0_43_ok
    (directPanelAllDischarged_cons entry_B0_44_ok
    (directPanelAllDischarged_cons entry_B0_45_ok
    (directPanelAllDischarged_cons entry_B0_46_ok
    (directPanelAllDischarged_cons entry_B0_47_ok
    (directPanelAllDischarged_cons entry_B0_48_ok
    (directPanelAllDischarged_cons entry_B0_49_ok
    (directPanelAllDischarged_cons entry_B0_50_ok
    (directPanelAllDischarged_cons entry_B0_51_ok
    (directPanelAllDischarged_cons entry_B0_52_ok
    (directPanelAllDischarged_cons entry_B0_53_ok
    (directPanelAllDischarged_cons entry_B0_54_ok
    (directPanelAllDischarged_cons entry_B0_55_ok
    (directPanelAllDischarged_cons entry_B0_56_ok
    (directPanelAllDischarged_cons entry_B0_57_ok
    (directPanelAllDischarged_cons entry_B0_58_ok
    (directPanelAllDischarged_cons entry_B0_59_ok
    (directPanelAllDischarged_cons entry_B0_60_ok
    (directPanelAllDischarged_cons entry_B0_61_ok
    (directPanelAllDischarged_cons entry_B0_62_ok
    directPanelAllDischarged_nil))))))))))))))))))))))))))

theorem specsB0_lt_esseen {P : ProbabilityMeasure ℝ} {H : ℝ} :
    ∀ sp ∈ verifiedSpecsB0, FiniteCountHyp sp P H →
      Real.sqrt (sp.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P sp.n H - gaussianCDF (H / Real.sqrt (sp.n : ℝ))) < esseenConstant := by
  intro sp hmem hhyp
  simp only [verifiedSpecsB0, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p37_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p38_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p39_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p40_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p41_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p42_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p43_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p44_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p45_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p46_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p47_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p48_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p49_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p50_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p51_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p52_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p53_lt_esseen hhyp
  · exact BerryEsseen.Data.Compact10To11.N10.b0_p54_lt_esseen hhyp

end BerryEsseen.Data.Compact10To11.Floor10

end
