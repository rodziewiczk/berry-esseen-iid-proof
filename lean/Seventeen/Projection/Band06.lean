module
public import Seventeen.Projection.Signed192
public import Seventeen.Projection.Signed193
public import Seventeen.Projection.Signed194
public import Seventeen.Projection.Signed195
public import Seventeen.Projection.Signed196
public import Seventeen.Projection.Signed197
public import Seventeen.Projection.Signed198
public import Seventeen.Projection.Signed199
public import Seventeen.Projection.Signed200
public import Seventeen.Projection.Signed201
public import Seventeen.Projection.Signed202
public import Seventeen.Projection.Signed203
public import Seventeen.Projection.Signed204
public import Seventeen.Projection.Signed205
public import Seventeen.Projection.Signed206
public import Seventeen.Projection.Signed207
public import Seventeen.Projection.Signed208
public import Seventeen.Projection.Signed209
public import Seventeen.Projection.Signed210
public import Seventeen.Projection.Signed211
public import Seventeen.Projection.Signed212
public import Seventeen.Projection.Signed213
public import Seventeen.Projection.Signed214
public import Seventeen.Projection.Signed215
public import Seventeen.Projection.Signed216
public import Seventeen.Projection.Signed217
public import Seventeen.Projection.Signed218
public import Seventeen.Projection.Signed219
public import Seventeen.Projection.Signed220
public import Seventeen.Projection.Signed221
public import Seventeen.Projection.Signed222
public import Seventeen.Projection.Signed223
@[expose] public section
namespace Sharp.Seventeen.Projection
noncomputable def certifiedBand06 : BandCertificate Seed.band06.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed192
  | ⟨1, _⟩ => signed193
  | ⟨2, _⟩ => signed194
  | ⟨3, _⟩ => signed195
  | ⟨4, _⟩ => signed196
  | ⟨5, _⟩ => signed197
  | ⟨6, _⟩ => signed198
  | ⟨7, _⟩ => signed199
  | ⟨8, _⟩ => signed200
  | ⟨9, _⟩ => signed201
  | ⟨10, _⟩ => signed202
  | ⟨11, _⟩ => signed203
  | ⟨12, _⟩ => signed204
  | ⟨13, _⟩ => signed205
  | ⟨14, _⟩ => signed206
  | ⟨15, _⟩ => signed207
  | ⟨16, _⟩ => signed208
  | ⟨17, _⟩ => signed209
  | ⟨18, _⟩ => signed210
  | ⟨19, _⟩ => signed211
  | ⟨20, _⟩ => signed212
  | ⟨21, _⟩ => signed213
  | ⟨22, _⟩ => signed214
  | ⟨23, _⟩ => signed215
  | ⟨24, _⟩ => signed216
  | ⟨25, _⟩ => signed217
  | ⟨26, _⟩ => signed218
  | ⟨27, _⟩ => signed219
  | ⟨28, _⟩ => signed220
  | ⟨29, _⟩ => signed221
  | ⟨30, _⟩ => signed222
  | ⟨31, _⟩ => signed223
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Seventeen.Projection
