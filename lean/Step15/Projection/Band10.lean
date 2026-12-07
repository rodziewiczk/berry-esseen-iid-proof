module
public import Step15.Projection.Signed320
public import Step15.Projection.Signed321
public import Step15.Projection.Signed322
public import Step15.Projection.Signed323
public import Step15.Projection.Signed324
public import Step15.Projection.Signed325
public import Step15.Projection.Signed326
public import Step15.Projection.Signed327
public import Step15.Projection.Signed328
public import Step15.Projection.Signed329
public import Step15.Projection.Signed330
public import Step15.Projection.Signed331
public import Step15.Projection.Signed332
public import Step15.Projection.Signed333
public import Step15.Projection.Signed334
public import Step15.Projection.Signed335
public import Step15.Projection.Signed336
public import Step15.Projection.Signed337
public import Step15.Projection.Signed338
public import Step15.Projection.Signed339
public import Step15.Projection.Signed340
public import Step15.Projection.Signed341
public import Step15.Projection.Signed342
public import Step15.Projection.Signed343
public import Step15.Projection.Signed344
public import Step15.Projection.Signed345
public import Step15.Projection.Signed346
public import Step15.Projection.Signed347
public import Step15.Projection.Signed348
public import Step15.Projection.Signed349
public import Step15.Projection.Signed350
public import Step15.Projection.Signed351
@[expose] public section
namespace Sharp.Step15.Projection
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
end Sharp.Step15.Projection
