module
public import Seventeen.Projection.Signed096
public import Seventeen.Projection.Signed097
public import Seventeen.Projection.Signed098
public import Seventeen.Projection.Signed099
public import Seventeen.Projection.Signed100
public import Seventeen.Projection.Signed101
public import Seventeen.Projection.Signed102
public import Seventeen.Projection.Signed103
public import Seventeen.Projection.Signed104
public import Seventeen.Projection.Signed105
public import Seventeen.Projection.Signed106
public import Seventeen.Projection.Signed107
public import Seventeen.Projection.Signed108
public import Seventeen.Projection.Signed109
public import Seventeen.Projection.Signed110
public import Seventeen.Projection.Signed111
public import Seventeen.Projection.Signed112
public import Seventeen.Projection.Signed113
public import Seventeen.Projection.Signed114
public import Seventeen.Projection.Signed115
public import Seventeen.Projection.Signed116
public import Seventeen.Projection.Signed117
public import Seventeen.Projection.Signed118
public import Seventeen.Projection.Signed119
public import Seventeen.Projection.Signed120
public import Seventeen.Projection.Signed121
public import Seventeen.Projection.Signed122
public import Seventeen.Projection.Signed123
public import Seventeen.Projection.Signed124
public import Seventeen.Projection.Signed125
public import Seventeen.Projection.Signed126
public import Seventeen.Projection.Signed127
@[expose] public section
namespace Sharp.Seventeen.Projection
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
end Sharp.Seventeen.Projection
