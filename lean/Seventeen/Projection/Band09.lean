module
public import Seventeen.Projection.Signed288
public import Seventeen.Projection.Signed289
public import Seventeen.Projection.Signed290
public import Seventeen.Projection.Signed291
public import Seventeen.Projection.Signed292
public import Seventeen.Projection.Signed293
public import Seventeen.Projection.Signed294
public import Seventeen.Projection.Signed295
public import Seventeen.Projection.Signed296
public import Seventeen.Projection.Signed297
public import Seventeen.Projection.Signed298
public import Seventeen.Projection.Signed299
public import Seventeen.Projection.Signed300
public import Seventeen.Projection.Signed301
public import Seventeen.Projection.Signed302
public import Seventeen.Projection.Signed303
public import Seventeen.Projection.Signed304
public import Seventeen.Projection.Signed305
public import Seventeen.Projection.Signed306
public import Seventeen.Projection.Signed307
public import Seventeen.Projection.Signed308
public import Seventeen.Projection.Signed309
public import Seventeen.Projection.Signed310
public import Seventeen.Projection.Signed311
public import Seventeen.Projection.Signed312
public import Seventeen.Projection.Signed313
public import Seventeen.Projection.Signed314
public import Seventeen.Projection.Signed315
public import Seventeen.Projection.Signed316
public import Seventeen.Projection.Signed317
public import Seventeen.Projection.Signed318
public import Seventeen.Projection.Signed319
@[expose] public section
namespace Sharp.Seventeen.Projection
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
end Sharp.Seventeen.Projection
