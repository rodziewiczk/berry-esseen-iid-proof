module

public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapData

/-!
# Bounded-Support Own-Score Prawitz Covers for `12 ≤ n ≤ 14` (`B0` at `R = 23 / 10`, `BN` at `R = 12 / 5`)
-/

@[expose] public section

namespace BerryEsseen.Data.Finite12To14

def supOwnB0_00Strip : SupportStripSpec :=
  { rhoLo := ⟨1, 1⟩
    rhoHi := ⟨201, 200⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨62395949, 62500000⟩
    bRhoHiHi := ⟨199667037, 200000000⟩
    bRhoLoHi := ⟨1, 1⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_00G0] }

def supOwnB0_01Strip : SupportStripSpec :=
  { rhoLo := ⟨201, 200⟩
    rhoHi := ⟨101, 100⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨199334813, 200000000⟩
    bRhoHiHi := ⟨498337033, 500000000⟩
    bRhoLoHi := ⟨199667037, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_02G0] }

def supOwnB0_02Strip : SupportStripSpec :=
  { rhoLo := ⟨101, 100⟩
    rhoHi := ⟨81, 80⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨995844891, 1000000000⟩
    bRhoHiHi := ⟨248961223, 250000000⟩
    bRhoLoHi := ⟨498337033, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_03G0] }

def supOwnB0_03Strip : SupportStripSpec :=
  { rhoLo := ⟨81, 80⟩
    rhoHi := ⟨813, 800⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨497301429, 500000000⟩
    bRhoHiHi := ⟨994602859, 1000000000⟩
    bRhoLoHi := ⟨248961223, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_05G0] }

def supOwnB0_04Strip : SupportStripSpec :=
  { rhoLo := ⟨813, 800⟩
    rhoHi := ⟨51, 50⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨62085181, 62500000⟩
    bRhoHiHi := ⟨993362897, 1000000000⟩
    bRhoLoHi := ⟨994602859, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_08G0] }

def supOwnB0_05Strip : SupportStripSpec :=
  { rhoLo := ⟨51, 50⟩
    rhoHi := ⟨409, 400⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨496268703, 500000000⟩
    bRhoHiHi := ⟨992537407, 1000000000⟩
    bRhoLoHi := ⟨993362897, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_10G0] }

def supOwnB0_06Strip : SupportStripSpec :=
  { rhoLo := ⟨409, 400⟩
    rhoHi := ⟨41, 40⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨495856417, 500000000⟩
    bRhoHiHi := ⟨198342567, 200000000⟩
    bRhoLoHi := ⟨992537407, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_12G0] }

def supOwnB0_07Strip : SupportStripSpec :=
  { rhoLo := ⟨41, 40⟩
    rhoHi := ⟨411, 400⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨49544459, 50000000⟩
    bRhoHiHi := ⟨990889181, 1000000000⟩
    bRhoLoHi := ⟨198342567, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_14G0] }

def supOwnB0_08Strip : SupportStripSpec :=
  { rhoLo := ⟨411, 400⟩
    rhoHi := ⟨103, 100⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨990066443, 1000000000⟩
    bRhoHiHi := ⟨247516611, 250000000⟩
    bRhoLoHi := ⟨990889181, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_16G0] }

def supOwnB0_09Strip : SupportStripSpec :=
  { rhoLo := ⟨103, 100⟩
    rhoHi := ⟨413, 400⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨989244623, 1000000000⟩
    bRhoHiHi := ⟨61827789, 62500000⟩
    bRhoLoHi := ⟨247516611, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_18G0] }

def supOwnB0_10Strip : SupportStripSpec :=
  { rhoLo := ⟨413, 400⟩
    rhoHi := ⟨829, 800⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨988013611, 1000000000⟩
    bRhoHiHi := ⟨247003403, 250000000⟩
    bRhoLoHi := ⟨61827789, 62500000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_21G0] }

def supOwnB0_11Strip : SupportStripSpec :=
  { rhoLo := ⟨829, 800⟩
    rhoHi := ⟨26, 25⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨61674041, 62500000⟩
    bRhoHiHi := ⟨986784657, 1000000000⟩
    bRhoLoHi := ⟨247003403, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_24G0] }

def supOwnB0_12Strip : SupportStripSpec :=
  { rhoLo := ⟨26, 25⟩
    rhoHi := ⟨417, 400⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨492983247, 500000000⟩
    bRhoHiHi := ⟨197193299, 200000000⟩
    bRhoLoHi := ⟨986784657, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_26G0] }

def supOwnB0_13Strip : SupportStripSpec :=
  { rhoLo := ⟨417, 400⟩
    rhoHi := ⟨209, 200⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨492574623, 500000000⟩
    bRhoHiHi := ⟨985149247, 1000000000⟩
    bRhoLoHi := ⟨197193299, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_27G0] }

def supOwnB0_14Strip : SupportStripSpec :=
  { rhoLo := ⟨209, 200⟩
    rhoHi := ⟨419, 400⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨984332909, 1000000000⟩
    bRhoHiHi := ⟨98433291, 100000000⟩
    bRhoLoHi := ⟨985149247, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_28G0] }

def supOwnB0_15Strip : SupportStripSpec :=
  { rhoLo := ⟨419, 400⟩
    rhoHi := ⟨21, 20⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨245879371, 250000000⟩
    bRhoHiHi := ⟨196703497, 200000000⟩
    bRhoLoHi := ⟨98433291, 100000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_29G0] }

def supOwnB0_16Strip : SupportStripSpec :=
  { rhoLo := ⟨21, 20⟩
    rhoHi := ⟨211, 200⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨981889363, 1000000000⟩
    bRhoHiHi := ⟨245472341, 250000000⟩
    bRhoLoHi := ⟨196703497, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_31G0] }

def supOwnB0_17Strip : SupportStripSpec :=
  { rhoLo := ⟨211, 200⟩
    rhoHi := ⟨53, 50⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨980264877, 1000000000⟩
    bRhoHiHi := ⟨490132439, 500000000⟩
    bRhoLoHi := ⟨245472341, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_33G0] }

def supOwnB0_18Strip : SupportStripSpec :=
  { rhoLo := ⟨53, 50⟩
    rhoHi := ⟨213, 200⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨48932201, 50000000⟩
    bRhoHiHi := ⟨978644021, 1000000000⟩
    bRhoLoHi := ⟨490132439, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_34G0] }

def supOwnB0_19Strip : SupportStripSpec :=
  { rhoLo := ⟨213, 200⟩
    rhoHi := ⟨107, 100⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨195405357, 200000000⟩
    bRhoHiHi := ⟨488513393, 500000000⟩
    bRhoLoHi := ⟨978644021, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_35G0] }

def supOwnB0_20Strip : SupportStripSpec :=
  { rhoLo := ⟨107, 100⟩
    rhoHi := ⟨43, 40⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨487706583, 500000000⟩
    bRhoHiHi := ⟨975413167, 1000000000⟩
    bRhoLoHi := ⟨488513393, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_36G0] }

def supOwnB0_21Strip : SupportStripSpec :=
  { rhoLo := ⟨43, 40⟩
    rhoHi := ⟨27, 25⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨973803157, 1000000000⟩
    bRhoHiHi := ⟨486901579, 500000000⟩
    bRhoLoHi := ⟨975413167, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_37G0] }

def supOwnB0_22Strip : SupportStripSpec :=
  { rhoLo := ⟨27, 25⟩
    rhoHi := ⟨217, 200⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨972196751, 1000000000⟩
    bRhoHiHi := ⟨60762297, 62500000⟩
    bRhoLoHi := ⟨486901579, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_38G0] }

def supOwnB0_23Strip : SupportStripSpec :=
  { rhoLo := ⟨217, 200⟩
    rhoHi := ⟨109, 100⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨485296971, 500000000⟩
    bRhoHiHi := ⟨970593943, 1000000000⟩
    bRhoLoHi := ⟨60762297, 62500000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_39G0] }

def supOwnB0_24Strip : SupportStripSpec :=
  { rhoLo := ⟨109, 100⟩
    rhoHi := ⟨11, 10⟩
    R := ⟨23, 10⟩
    bRhoHiLo := ⟨96739909, 100000000⟩
    bRhoHiHi := ⟨967399091, 1000000000⟩
    bRhoLoHi := ⟨970593943, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnB0_41G0] }

def supOwnBN_00Strip : SupportStripSpec :=
  { rhoLo := ⟨11, 10⟩
    rhoHi := ⟨441, 400⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨193320523, 200000000⟩
    bRhoHiHi := ⟨120825327, 125000000⟩
    bRhoLoHi := ⟨967399091, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_00G0] }

def supOwnBN_01Strip : SupportStripSpec :=
  { rhoLo := ⟨441, 400⟩
    rhoHi := ⟨221, 200⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨482903517, 500000000⟩
    bRhoHiHi := ⟨193161407, 200000000⟩
    bRhoLoHi := ⟨120825327, 125000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_01G0] }

def supOwnBN_02Strip : SupportStripSpec :=
  { rhoLo := ⟨221, 200⟩
    rhoHi := ⟨111, 100⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨964218549, 1000000000⟩
    bRhoHiHi := ⟨19284371, 20000000⟩
    bRhoLoHi := ⟨193161407, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_02G0] }

def supOwnBN_03Strip : SupportStripSpec :=
  { rhoLo := ⟨111, 100⟩
    rhoHi := ⟨223, 200⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨240658407, 250000000⟩
    bRhoHiHi := ⟨962633629, 1000000000⟩
    bRhoLoHi := ⟨19284371, 20000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_03G0] }

def supOwnBN_04Strip : SupportStripSpec :=
  { rhoLo := ⟨223, 200⟩
    rhoHi := ⟨28, 25⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨961052267, 1000000000⟩
    bRhoHiHi := ⟨240263067, 250000000⟩
    bRhoLoHi := ⟨962633629, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_04G0] }

def supOwnBN_05Strip : SupportStripSpec :=
  { rhoLo := ⟨28, 25⟩
    rhoHi := ⟨113, 100⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨957900193, 1000000000⟩
    bRhoHiHi := ⟨478950097, 500000000⟩
    bRhoLoHi := ⟨240263067, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_06G0] }

def supOwnBN_06Strip : SupportStripSpec :=
  { rhoLo := ⟨113, 100⟩
    rhoHi := ⟨57, 50⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨238690569, 250000000⟩
    bRhoHiHi := ⟨954762277, 1000000000⟩
    bRhoLoHi := ⟨478950097, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_07G0] }

def supOwnBN_07Strip : SupportStripSpec :=
  { rhoLo := ⟨57, 50⟩
    rhoHi := ⟨23, 20⟩
    R := ⟨12, 5⟩
    bRhoHiLo := ⟨14869351, 15625000⟩
    bRhoHiHi := ⟨190327693, 200000000⟩
    bRhoLoHi := ⟨954762277, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [Data.Finite15To19.supOwnBN_08G0] }

def supOwnCapB0N12To14Cover : SupportCoverSpec :=
  { ns := [12, 13, 14]
    rhoStart := ⟨1, 1⟩
    rhoEnd := ⟨11, 10⟩
    eps := ⟨1, 1024⟩
    target := ⟨1047, 2500⟩
    strips := [supOwnB0_00Strip, supOwnB0_01Strip, supOwnB0_02Strip, supOwnB0_03Strip, supOwnB0_04Strip, supOwnB0_05Strip, supOwnB0_06Strip, supOwnB0_07Strip, supOwnB0_08Strip, supOwnB0_09Strip, supOwnB0_10Strip, supOwnB0_11Strip, supOwnB0_12Strip, supOwnB0_13Strip, supOwnB0_14Strip, supOwnB0_15Strip, supOwnB0_16Strip, supOwnB0_17Strip, supOwnB0_18Strip, supOwnB0_19Strip, supOwnB0_20Strip, supOwnB0_21Strip, supOwnB0_22Strip, supOwnB0_23Strip, supOwnB0_24Strip] }

def supOwnCapBNN12To14Cover : SupportCoverSpec :=
  { ns := [12, 13, 14]
    rhoStart := ⟨11, 10⟩
    rhoEnd := ⟨23, 20⟩
    eps := ⟨1, 1024⟩
    target := ⟨519, 1250⟩
    strips := [supOwnBN_00Strip, supOwnBN_01Strip, supOwnBN_02Strip, supOwnBN_03Strip, supOwnBN_04Strip, supOwnBN_05Strip, supOwnBN_06Strip, supOwnBN_07Strip] }

end BerryEsseen.Data.Finite12To14
