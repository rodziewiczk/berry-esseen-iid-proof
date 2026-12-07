module
public import Seventeen.Projection.Signed160
public import Seventeen.Projection.Signed161
public import Seventeen.Projection.Signed162
public import Seventeen.Projection.Signed163
public import Seventeen.Projection.Signed164
public import Seventeen.Projection.Signed165
public import Seventeen.Projection.Signed166
public import Seventeen.Projection.Signed167
public import Seventeen.Projection.Signed168
public import Seventeen.Projection.Signed169
public import Seventeen.Projection.Signed170
public import Seventeen.Projection.Signed171
public import Seventeen.Projection.Signed172
public import Seventeen.Projection.Signed173
public import Seventeen.Projection.Signed174
public import Seventeen.Projection.Signed175
public import Seventeen.Projection.Signed176
public import Seventeen.Projection.Signed177
public import Seventeen.Projection.Signed178
public import Seventeen.Projection.Signed179
public import Seventeen.Projection.Signed180
public import Seventeen.Projection.Signed181
public import Seventeen.Projection.Signed182
public import Seventeen.Projection.Signed183
public import Seventeen.Projection.Signed184
public import Seventeen.Projection.Signed185
public import Seventeen.Projection.Signed186
public import Seventeen.Projection.Signed187
public import Seventeen.Projection.Signed188
public import Seventeen.Projection.Signed189
public import Seventeen.Projection.Signed190
public import Seventeen.Projection.Signed191
@[expose] public section
namespace Sharp.Seventeen.Projection
noncomputable def certifiedBand05 : BandCertificate Seed.band05.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed160
  | ⟨1, _⟩ => signed161
  | ⟨2, _⟩ => signed162
  | ⟨3, _⟩ => signed163
  | ⟨4, _⟩ => signed164
  | ⟨5, _⟩ => signed165
  | ⟨6, _⟩ => signed166
  | ⟨7, _⟩ => signed167
  | ⟨8, _⟩ => signed168
  | ⟨9, _⟩ => signed169
  | ⟨10, _⟩ => signed170
  | ⟨11, _⟩ => signed171
  | ⟨12, _⟩ => signed172
  | ⟨13, _⟩ => signed173
  | ⟨14, _⟩ => signed174
  | ⟨15, _⟩ => signed175
  | ⟨16, _⟩ => signed176
  | ⟨17, _⟩ => signed177
  | ⟨18, _⟩ => signed178
  | ⟨19, _⟩ => signed179
  | ⟨20, _⟩ => signed180
  | ⟨21, _⟩ => signed181
  | ⟨22, _⟩ => signed182
  | ⟨23, _⟩ => signed183
  | ⟨24, _⟩ => signed184
  | ⟨25, _⟩ => signed185
  | ⟨26, _⟩ => signed186
  | ⟨27, _⟩ => signed187
  | ⟨28, _⟩ => signed188
  | ⟨29, _⟩ => signed189
  | ⟨30, _⟩ => signed190
  | ⟨31, _⟩ => signed191
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Seventeen.Projection
