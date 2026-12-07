module
public import Eighteen.Projection.Signed192
public import Eighteen.Projection.Signed193
public import Eighteen.Projection.Signed194
public import Eighteen.Projection.Signed195
public import Eighteen.Projection.Signed196
public import Eighteen.Projection.Signed197
public import Eighteen.Projection.Signed198
public import Eighteen.Projection.Signed199
public import Eighteen.Projection.Signed200
public import Eighteen.Projection.Signed201
public import Eighteen.Projection.Signed202
public import Eighteen.Projection.Signed203
public import Eighteen.Projection.Signed204
public import Eighteen.Projection.Signed205
public import Eighteen.Projection.Signed206
public import Eighteen.Projection.Signed207
public import Eighteen.Projection.Signed208
public import Eighteen.Projection.Signed209
public import Eighteen.Projection.Signed210
public import Eighteen.Projection.Signed211
public import Eighteen.Projection.Signed212
public import Eighteen.Projection.Signed213
public import Eighteen.Projection.Signed214
public import Eighteen.Projection.Signed215
public import Eighteen.Projection.Signed216
public import Eighteen.Projection.Signed217
public import Eighteen.Projection.Signed218
public import Eighteen.Projection.Signed219
public import Eighteen.Projection.Signed220
public import Eighteen.Projection.Signed221
public import Eighteen.Projection.Signed222
public import Eighteen.Projection.Signed223
@[expose] public section
namespace Sharp.Eighteen.Projection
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
end Sharp.Eighteen.Projection
