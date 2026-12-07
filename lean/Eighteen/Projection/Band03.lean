module
public import Eighteen.Projection.Signed096
public import Eighteen.Projection.Signed097
public import Eighteen.Projection.Signed098
public import Eighteen.Projection.Signed099
public import Eighteen.Projection.Signed100
public import Eighteen.Projection.Signed101
public import Eighteen.Projection.Signed102
public import Eighteen.Projection.Signed103
public import Eighteen.Projection.Signed104
public import Eighteen.Projection.Signed105
public import Eighteen.Projection.Signed106
public import Eighteen.Projection.Signed107
public import Eighteen.Projection.Signed108
public import Eighteen.Projection.Signed109
public import Eighteen.Projection.Signed110
public import Eighteen.Projection.Signed111
public import Eighteen.Projection.Signed112
public import Eighteen.Projection.Signed113
public import Eighteen.Projection.Signed114
public import Eighteen.Projection.Signed115
public import Eighteen.Projection.Signed116
public import Eighteen.Projection.Signed117
public import Eighteen.Projection.Signed118
public import Eighteen.Projection.Signed119
public import Eighteen.Projection.Signed120
public import Eighteen.Projection.Signed121
public import Eighteen.Projection.Signed122
public import Eighteen.Projection.Signed123
public import Eighteen.Projection.Signed124
public import Eighteen.Projection.Signed125
public import Eighteen.Projection.Signed126
public import Eighteen.Projection.Signed127
@[expose] public section
namespace Sharp.Eighteen.Projection
noncomputable def certifiedBand03 : BandCertificate Seed.band03.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed096
  | ⟨1, _⟩ => signed097
  | ⟨2, _⟩ => signed098
  | ⟨3, _⟩ => signed099
  | ⟨4, _⟩ => signed100
  | ⟨5, _⟩ => signed101
  | ⟨6, _⟩ => signed102
  | ⟨7, _⟩ => signed103
  | ⟨8, _⟩ => signed104
  | ⟨9, _⟩ => signed105
  | ⟨10, _⟩ => signed106
  | ⟨11, _⟩ => signed107
  | ⟨12, _⟩ => signed108
  | ⟨13, _⟩ => signed109
  | ⟨14, _⟩ => signed110
  | ⟨15, _⟩ => signed111
  | ⟨16, _⟩ => signed112
  | ⟨17, _⟩ => signed113
  | ⟨18, _⟩ => signed114
  | ⟨19, _⟩ => signed115
  | ⟨20, _⟩ => signed116
  | ⟨21, _⟩ => signed117
  | ⟨22, _⟩ => signed118
  | ⟨23, _⟩ => signed119
  | ⟨24, _⟩ => signed120
  | ⟨25, _⟩ => signed121
  | ⟨26, _⟩ => signed122
  | ⟨27, _⟩ => signed123
  | ⟨28, _⟩ => signed124
  | ⟨29, _⟩ => signed125
  | ⟨30, _⟩ => signed126
  | ⟨31, _⟩ => signed127
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Eighteen.Projection
