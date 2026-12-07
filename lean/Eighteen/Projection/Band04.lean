module
public import Eighteen.Projection.Signed128
public import Eighteen.Projection.Signed129
public import Eighteen.Projection.Signed130
public import Eighteen.Projection.Signed131
public import Eighteen.Projection.Signed132
public import Eighteen.Projection.Signed133
public import Eighteen.Projection.Signed134
public import Eighteen.Projection.Signed135
public import Eighteen.Projection.Signed136
public import Eighteen.Projection.Signed137
public import Eighteen.Projection.Signed138
public import Eighteen.Projection.Signed139
public import Eighteen.Projection.Signed140
public import Eighteen.Projection.Signed141
public import Eighteen.Projection.Signed142
public import Eighteen.Projection.Signed143
public import Eighteen.Projection.Signed144
public import Eighteen.Projection.Signed145
public import Eighteen.Projection.Signed146
public import Eighteen.Projection.Signed147
public import Eighteen.Projection.Signed148
public import Eighteen.Projection.Signed149
public import Eighteen.Projection.Signed150
public import Eighteen.Projection.Signed151
public import Eighteen.Projection.Signed152
public import Eighteen.Projection.Signed153
public import Eighteen.Projection.Signed154
public import Eighteen.Projection.Signed155
public import Eighteen.Projection.Signed156
public import Eighteen.Projection.Signed157
public import Eighteen.Projection.Signed158
public import Eighteen.Projection.Signed159
@[expose] public section
namespace Sharp.Eighteen.Projection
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
end Sharp.Eighteen.Projection
