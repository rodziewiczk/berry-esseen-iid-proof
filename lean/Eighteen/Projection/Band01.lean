module
public import Eighteen.Projection.Signed032
public import Eighteen.Projection.Signed033
public import Eighteen.Projection.Signed034
public import Eighteen.Projection.Signed035
public import Eighteen.Projection.Signed036
public import Eighteen.Projection.Signed037
public import Eighteen.Projection.Signed038
public import Eighteen.Projection.Signed039
public import Eighteen.Projection.Signed040
public import Eighteen.Projection.Signed041
public import Eighteen.Projection.Signed042
public import Eighteen.Projection.Signed043
public import Eighteen.Projection.Signed044
public import Eighteen.Projection.Signed045
public import Eighteen.Projection.Signed046
public import Eighteen.Projection.Signed047
public import Eighteen.Projection.Signed048
public import Eighteen.Projection.Signed049
public import Eighteen.Projection.Signed050
public import Eighteen.Projection.Signed051
public import Eighteen.Projection.Signed052
public import Eighteen.Projection.Signed053
public import Eighteen.Projection.Signed054
public import Eighteen.Projection.Signed055
public import Eighteen.Projection.Signed056
public import Eighteen.Projection.Signed057
public import Eighteen.Projection.Signed058
public import Eighteen.Projection.Signed059
public import Eighteen.Projection.Signed060
public import Eighteen.Projection.Signed061
public import Eighteen.Projection.Signed062
public import Eighteen.Projection.Signed063
@[expose] public section
namespace Sharp.Eighteen.Projection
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
end Sharp.Eighteen.Projection
