module
public import Seventeen.Projection.Signed064
public import Seventeen.Projection.Signed065
public import Seventeen.Projection.Signed066
public import Seventeen.Projection.Signed067
public import Seventeen.Projection.Signed068
public import Seventeen.Projection.Signed069
public import Seventeen.Projection.Signed070
public import Seventeen.Projection.Signed071
public import Seventeen.Projection.Signed072
public import Seventeen.Projection.Signed073
public import Seventeen.Projection.Signed074
public import Seventeen.Projection.Signed075
public import Seventeen.Projection.Signed076
public import Seventeen.Projection.Signed077
public import Seventeen.Projection.Signed078
public import Seventeen.Projection.Signed079
public import Seventeen.Projection.Signed080
public import Seventeen.Projection.Signed081
public import Seventeen.Projection.Signed082
public import Seventeen.Projection.Signed083
public import Seventeen.Projection.Signed084
public import Seventeen.Projection.Signed085
public import Seventeen.Projection.Signed086
public import Seventeen.Projection.Signed087
public import Seventeen.Projection.Signed088
public import Seventeen.Projection.Signed089
public import Seventeen.Projection.Signed090
public import Seventeen.Projection.Signed091
public import Seventeen.Projection.Signed092
public import Seventeen.Projection.Signed093
public import Seventeen.Projection.Signed094
public import Seventeen.Projection.Signed095
@[expose] public section
namespace Sharp.Seventeen.Projection
noncomputable def certifiedBand02 : BandCertificate Seed.band02.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed064
  | ⟨1, _⟩ => signed065
  | ⟨2, _⟩ => signed066
  | ⟨3, _⟩ => signed067
  | ⟨4, _⟩ => signed068
  | ⟨5, _⟩ => signed069
  | ⟨6, _⟩ => signed070
  | ⟨7, _⟩ => signed071
  | ⟨8, _⟩ => signed072
  | ⟨9, _⟩ => signed073
  | ⟨10, _⟩ => signed074
  | ⟨11, _⟩ => signed075
  | ⟨12, _⟩ => signed076
  | ⟨13, _⟩ => signed077
  | ⟨14, _⟩ => signed078
  | ⟨15, _⟩ => signed079
  | ⟨16, _⟩ => signed080
  | ⟨17, _⟩ => signed081
  | ⟨18, _⟩ => signed082
  | ⟨19, _⟩ => signed083
  | ⟨20, _⟩ => signed084
  | ⟨21, _⟩ => signed085
  | ⟨22, _⟩ => signed086
  | ⟨23, _⟩ => signed087
  | ⟨24, _⟩ => signed088
  | ⟨25, _⟩ => signed089
  | ⟨26, _⟩ => signed090
  | ⟨27, _⟩ => signed091
  | ⟨28, _⟩ => signed092
  | ⟨29, _⟩ => signed093
  | ⟨30, _⟩ => signed094
  | ⟨31, _⟩ => signed095
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Seventeen.Projection
