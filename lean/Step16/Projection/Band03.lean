module
public import Step16.Projection.Signed096
public import Step16.Projection.Signed097
public import Step16.Projection.Signed098
public import Step16.Projection.Signed099
public import Step16.Projection.Signed100
public import Step16.Projection.Signed101
public import Step16.Projection.Signed102
public import Step16.Projection.Signed103
public import Step16.Projection.Signed104
public import Step16.Projection.Signed105
public import Step16.Projection.Signed106
public import Step16.Projection.Signed107
public import Step16.Projection.Signed108
public import Step16.Projection.Signed109
public import Step16.Projection.Signed110
public import Step16.Projection.Signed111
public import Step16.Projection.Signed112
public import Step16.Projection.Signed113
public import Step16.Projection.Signed114
public import Step16.Projection.Signed115
public import Step16.Projection.Signed116
public import Step16.Projection.Signed117
public import Step16.Projection.Signed118
public import Step16.Projection.Signed119
public import Step16.Projection.Signed120
public import Step16.Projection.Signed121
public import Step16.Projection.Signed122
public import Step16.Projection.Signed123
public import Step16.Projection.Signed124
public import Step16.Projection.Signed125
public import Step16.Projection.Signed126
public import Step16.Projection.Signed127
@[expose] public section
namespace Sharp.Step16.Projection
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
end Sharp.Step16.Projection
