module
public import Eighteen.Projection.Signed320
public import Eighteen.Projection.Signed321
public import Eighteen.Projection.Signed322
public import Eighteen.Projection.Signed323
public import Eighteen.Projection.Signed324
public import Eighteen.Projection.Signed325
public import Eighteen.Projection.Signed326
public import Eighteen.Projection.Signed327
public import Eighteen.Projection.Signed328
public import Eighteen.Projection.Signed329
public import Eighteen.Projection.Signed330
public import Eighteen.Projection.Signed331
public import Eighteen.Projection.Signed332
public import Eighteen.Projection.Signed333
public import Eighteen.Projection.Signed334
public import Eighteen.Projection.Signed335
public import Eighteen.Projection.Signed336
public import Eighteen.Projection.Signed337
public import Eighteen.Projection.Signed338
public import Eighteen.Projection.Signed339
public import Eighteen.Projection.Signed340
public import Eighteen.Projection.Signed341
public import Eighteen.Projection.Signed342
public import Eighteen.Projection.Signed343
public import Eighteen.Projection.Signed344
public import Eighteen.Projection.Signed345
public import Eighteen.Projection.Signed346
public import Eighteen.Projection.Signed347
public import Eighteen.Projection.Signed348
public import Eighteen.Projection.Signed349
public import Eighteen.Projection.Signed350
public import Eighteen.Projection.Signed351
@[expose] public section
namespace Sharp.Eighteen.Projection
noncomputable def certifiedBand10 : BandCertificate Seed.band10.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed320
  | ⟨1, _⟩ => signed321
  | ⟨2, _⟩ => signed322
  | ⟨3, _⟩ => signed323
  | ⟨4, _⟩ => signed324
  | ⟨5, _⟩ => signed325
  | ⟨6, _⟩ => signed326
  | ⟨7, _⟩ => signed327
  | ⟨8, _⟩ => signed328
  | ⟨9, _⟩ => signed329
  | ⟨10, _⟩ => signed330
  | ⟨11, _⟩ => signed331
  | ⟨12, _⟩ => signed332
  | ⟨13, _⟩ => signed333
  | ⟨14, _⟩ => signed334
  | ⟨15, _⟩ => signed335
  | ⟨16, _⟩ => signed336
  | ⟨17, _⟩ => signed337
  | ⟨18, _⟩ => signed338
  | ⟨19, _⟩ => signed339
  | ⟨20, _⟩ => signed340
  | ⟨21, _⟩ => signed341
  | ⟨22, _⟩ => signed342
  | ⟨23, _⟩ => signed343
  | ⟨24, _⟩ => signed344
  | ⟨25, _⟩ => signed345
  | ⟨26, _⟩ => signed346
  | ⟨27, _⟩ => signed347
  | ⟨28, _⟩ => signed348
  | ⟨29, _⟩ => signed349
  | ⟨30, _⟩ => signed350
  | ⟨31, _⟩ => signed351
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Eighteen.Projection
