module
public import Eighteen.Projection.Signed288
public import Eighteen.Projection.Signed289
public import Eighteen.Projection.Signed290
public import Eighteen.Projection.Signed291
public import Eighteen.Projection.Signed292
public import Eighteen.Projection.Signed293
public import Eighteen.Projection.Signed294
public import Eighteen.Projection.Signed295
public import Eighteen.Projection.Signed296
public import Eighteen.Projection.Signed297
public import Eighteen.Projection.Signed298
public import Eighteen.Projection.Signed299
public import Eighteen.Projection.Signed300
public import Eighteen.Projection.Signed301
public import Eighteen.Projection.Signed302
public import Eighteen.Projection.Signed303
public import Eighteen.Projection.Signed304
public import Eighteen.Projection.Signed305
public import Eighteen.Projection.Signed306
public import Eighteen.Projection.Signed307
public import Eighteen.Projection.Signed308
public import Eighteen.Projection.Signed309
public import Eighteen.Projection.Signed310
public import Eighteen.Projection.Signed311
public import Eighteen.Projection.Signed312
public import Eighteen.Projection.Signed313
public import Eighteen.Projection.Signed314
public import Eighteen.Projection.Signed315
public import Eighteen.Projection.Signed316
public import Eighteen.Projection.Signed317
public import Eighteen.Projection.Signed318
public import Eighteen.Projection.Signed319
@[expose] public section
namespace Sharp.Eighteen.Projection
noncomputable def certifiedBand09 : BandCertificate Seed.band09.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed288
  | ⟨1, _⟩ => signed289
  | ⟨2, _⟩ => signed290
  | ⟨3, _⟩ => signed291
  | ⟨4, _⟩ => signed292
  | ⟨5, _⟩ => signed293
  | ⟨6, _⟩ => signed294
  | ⟨7, _⟩ => signed295
  | ⟨8, _⟩ => signed296
  | ⟨9, _⟩ => signed297
  | ⟨10, _⟩ => signed298
  | ⟨11, _⟩ => signed299
  | ⟨12, _⟩ => signed300
  | ⟨13, _⟩ => signed301
  | ⟨14, _⟩ => signed302
  | ⟨15, _⟩ => signed303
  | ⟨16, _⟩ => signed304
  | ⟨17, _⟩ => signed305
  | ⟨18, _⟩ => signed306
  | ⟨19, _⟩ => signed307
  | ⟨20, _⟩ => signed308
  | ⟨21, _⟩ => signed309
  | ⟨22, _⟩ => signed310
  | ⟨23, _⟩ => signed311
  | ⟨24, _⟩ => signed312
  | ⟨25, _⟩ => signed313
  | ⟨26, _⟩ => signed314
  | ⟨27, _⟩ => signed315
  | ⟨28, _⟩ => signed316
  | ⟨29, _⟩ => signed317
  | ⟨30, _⟩ => signed318
  | ⟨31, _⟩ => signed319
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Eighteen.Projection
