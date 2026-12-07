module
public import Seventeen.Projection.Signed224
public import Seventeen.Projection.Signed225
public import Seventeen.Projection.Signed226
public import Seventeen.Projection.Signed227
public import Seventeen.Projection.Signed228
public import Seventeen.Projection.Signed229
public import Seventeen.Projection.Signed230
public import Seventeen.Projection.Signed231
public import Seventeen.Projection.Signed232
public import Seventeen.Projection.Signed233
public import Seventeen.Projection.Signed234
public import Seventeen.Projection.Signed235
public import Seventeen.Projection.Signed236
public import Seventeen.Projection.Signed237
public import Seventeen.Projection.Signed238
public import Seventeen.Projection.Signed239
public import Seventeen.Projection.Signed240
public import Seventeen.Projection.Signed241
public import Seventeen.Projection.Signed242
public import Seventeen.Projection.Signed243
public import Seventeen.Projection.Signed244
public import Seventeen.Projection.Signed245
public import Seventeen.Projection.Signed246
public import Seventeen.Projection.Signed247
public import Seventeen.Projection.Signed248
public import Seventeen.Projection.Signed249
public import Seventeen.Projection.Signed250
public import Seventeen.Projection.Signed251
public import Seventeen.Projection.Signed252
public import Seventeen.Projection.Signed253
public import Seventeen.Projection.Signed254
public import Seventeen.Projection.Signed255
@[expose] public section
namespace Sharp.Seventeen.Projection
noncomputable def certifiedBand07 : BandCertificate Seed.band07.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed224
  | ⟨1, _⟩ => signed225
  | ⟨2, _⟩ => signed226
  | ⟨3, _⟩ => signed227
  | ⟨4, _⟩ => signed228
  | ⟨5, _⟩ => signed229
  | ⟨6, _⟩ => signed230
  | ⟨7, _⟩ => signed231
  | ⟨8, _⟩ => signed232
  | ⟨9, _⟩ => signed233
  | ⟨10, _⟩ => signed234
  | ⟨11, _⟩ => signed235
  | ⟨12, _⟩ => signed236
  | ⟨13, _⟩ => signed237
  | ⟨14, _⟩ => signed238
  | ⟨15, _⟩ => signed239
  | ⟨16, _⟩ => signed240
  | ⟨17, _⟩ => signed241
  | ⟨18, _⟩ => signed242
  | ⟨19, _⟩ => signed243
  | ⟨20, _⟩ => signed244
  | ⟨21, _⟩ => signed245
  | ⟨22, _⟩ => signed246
  | ⟨23, _⟩ => signed247
  | ⟨24, _⟩ => signed248
  | ⟨25, _⟩ => signed249
  | ⟨26, _⟩ => signed250
  | ⟨27, _⟩ => signed251
  | ⟨28, _⟩ => signed252
  | ⟨29, _⟩ => signed253
  | ⟨30, _⟩ => signed254
  | ⟨31, _⟩ => signed255
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Seventeen.Projection
