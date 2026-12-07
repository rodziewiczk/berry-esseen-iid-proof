module
public import Seventeen.Projection.Signed032
public import Seventeen.Projection.Signed033
public import Seventeen.Projection.Signed034
public import Seventeen.Projection.Signed035
public import Seventeen.Projection.Signed036
public import Seventeen.Projection.Signed037
public import Seventeen.Projection.Signed038
public import Seventeen.Projection.Signed039
public import Seventeen.Projection.Signed040
public import Seventeen.Projection.Signed041
public import Seventeen.Projection.Signed042
public import Seventeen.Projection.Signed043
public import Seventeen.Projection.Signed044
public import Seventeen.Projection.Signed045
public import Seventeen.Projection.Signed046
public import Seventeen.Projection.Signed047
public import Seventeen.Projection.Signed048
public import Seventeen.Projection.Signed049
public import Seventeen.Projection.Signed050
public import Seventeen.Projection.Signed051
public import Seventeen.Projection.Signed052
public import Seventeen.Projection.Signed053
public import Seventeen.Projection.Signed054
public import Seventeen.Projection.Signed055
public import Seventeen.Projection.Signed056
public import Seventeen.Projection.Signed057
public import Seventeen.Projection.Signed058
public import Seventeen.Projection.Signed059
public import Seventeen.Projection.Signed060
public import Seventeen.Projection.Signed061
public import Seventeen.Projection.Signed062
public import Seventeen.Projection.Signed063
@[expose] public section
namespace Sharp.Seventeen.Projection
noncomputable def certifiedBand01 : BandCertificate Seed.band01.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed032
  | ⟨1, _⟩ => signed033
  | ⟨2, _⟩ => signed034
  | ⟨3, _⟩ => signed035
  | ⟨4, _⟩ => signed036
  | ⟨5, _⟩ => signed037
  | ⟨6, _⟩ => signed038
  | ⟨7, _⟩ => signed039
  | ⟨8, _⟩ => signed040
  | ⟨9, _⟩ => signed041
  | ⟨10, _⟩ => signed042
  | ⟨11, _⟩ => signed043
  | ⟨12, _⟩ => signed044
  | ⟨13, _⟩ => signed045
  | ⟨14, _⟩ => signed046
  | ⟨15, _⟩ => signed047
  | ⟨16, _⟩ => signed048
  | ⟨17, _⟩ => signed049
  | ⟨18, _⟩ => signed050
  | ⟨19, _⟩ => signed051
  | ⟨20, _⟩ => signed052
  | ⟨21, _⟩ => signed053
  | ⟨22, _⟩ => signed054
  | ⟨23, _⟩ => signed055
  | ⟨24, _⟩ => signed056
  | ⟨25, _⟩ => signed057
  | ⟨26, _⟩ => signed058
  | ⟨27, _⟩ => signed059
  | ⟨28, _⟩ => signed060
  | ⟨29, _⟩ => signed061
  | ⟨30, _⟩ => signed062
  | ⟨31, _⟩ => signed063
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Seventeen.Projection
