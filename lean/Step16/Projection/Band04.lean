module
public import Step16.Projection.Signed128
public import Step16.Projection.Signed129
public import Step16.Projection.Signed130
public import Step16.Projection.Signed131
public import Step16.Projection.Signed132
public import Step16.Projection.Signed133
public import Step16.Projection.Signed134
public import Step16.Projection.Signed135
public import Step16.Projection.Signed136
public import Step16.Projection.Signed137
public import Step16.Projection.Signed138
public import Step16.Projection.Signed139
public import Step16.Projection.Signed140
public import Step16.Projection.Signed141
public import Step16.Projection.Signed142
public import Step16.Projection.Signed143
public import Step16.Projection.Signed144
public import Step16.Projection.Signed145
public import Step16.Projection.Signed146
public import Step16.Projection.Signed147
public import Step16.Projection.Signed148
public import Step16.Projection.Signed149
public import Step16.Projection.Signed150
public import Step16.Projection.Signed151
public import Step16.Projection.Signed152
public import Step16.Projection.Signed153
public import Step16.Projection.Signed154
public import Step16.Projection.Signed155
public import Step16.Projection.Signed156
public import Step16.Projection.Signed157
public import Step16.Projection.Signed158
public import Step16.Projection.Signed159
@[expose] public section
namespace Sharp.Step16.Projection
noncomputable def certifiedBand04 : BandCertificate Seed.band04.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed128
  | ⟨1, _⟩ => signed129
  | ⟨2, _⟩ => signed130
  | ⟨3, _⟩ => signed131
  | ⟨4, _⟩ => signed132
  | ⟨5, _⟩ => signed133
  | ⟨6, _⟩ => signed134
  | ⟨7, _⟩ => signed135
  | ⟨8, _⟩ => signed136
  | ⟨9, _⟩ => signed137
  | ⟨10, _⟩ => signed138
  | ⟨11, _⟩ => signed139
  | ⟨12, _⟩ => signed140
  | ⟨13, _⟩ => signed141
  | ⟨14, _⟩ => signed142
  | ⟨15, _⟩ => signed143
  | ⟨16, _⟩ => signed144
  | ⟨17, _⟩ => signed145
  | ⟨18, _⟩ => signed146
  | ⟨19, _⟩ => signed147
  | ⟨20, _⟩ => signed148
  | ⟨21, _⟩ => signed149
  | ⟨22, _⟩ => signed150
  | ⟨23, _⟩ => signed151
  | ⟨24, _⟩ => signed152
  | ⟨25, _⟩ => signed153
  | ⟨26, _⟩ => signed154
  | ⟨27, _⟩ => signed155
  | ⟨28, _⟩ => signed156
  | ⟨29, _⟩ => signed157
  | ⟨30, _⟩ => signed158
  | ⟨31, _⟩ => signed159
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Step16.Projection
