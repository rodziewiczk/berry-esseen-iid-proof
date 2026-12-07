module
public import Step15.Projection.Signed256
public import Step15.Projection.Signed257
public import Step15.Projection.Signed258
public import Step15.Projection.Signed259
public import Step15.Projection.Signed260
public import Step15.Projection.Signed261
public import Step15.Projection.Signed262
public import Step15.Projection.Signed263
public import Step15.Projection.Signed264
public import Step15.Projection.Signed265
public import Step15.Projection.Signed266
public import Step15.Projection.Signed267
public import Step15.Projection.Signed268
public import Step15.Projection.Signed269
public import Step15.Projection.Signed270
public import Step15.Projection.Signed271
public import Step15.Projection.Signed272
public import Step15.Projection.Signed273
public import Step15.Projection.Signed274
public import Step15.Projection.Signed275
public import Step15.Projection.Signed276
public import Step15.Projection.Signed277
public import Step15.Projection.Signed278
public import Step15.Projection.Signed279
public import Step15.Projection.Signed280
public import Step15.Projection.Signed281
public import Step15.Projection.Signed282
public import Step15.Projection.Signed283
public import Step15.Projection.Signed284
public import Step15.Projection.Signed285
public import Step15.Projection.Signed286
public import Step15.Projection.Signed287
@[expose] public section
namespace Sharp.Step15.Projection
noncomputable def certifiedBand08 : BandCertificate Seed.band08.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed256
  | ⟨1, _⟩ => signed257
  | ⟨2, _⟩ => signed258
  | ⟨3, _⟩ => signed259
  | ⟨4, _⟩ => signed260
  | ⟨5, _⟩ => signed261
  | ⟨6, _⟩ => signed262
  | ⟨7, _⟩ => signed263
  | ⟨8, _⟩ => signed264
  | ⟨9, _⟩ => signed265
  | ⟨10, _⟩ => signed266
  | ⟨11, _⟩ => signed267
  | ⟨12, _⟩ => signed268
  | ⟨13, _⟩ => signed269
  | ⟨14, _⟩ => signed270
  | ⟨15, _⟩ => signed271
  | ⟨16, _⟩ => signed272
  | ⟨17, _⟩ => signed273
  | ⟨18, _⟩ => signed274
  | ⟨19, _⟩ => signed275
  | ⟨20, _⟩ => signed276
  | ⟨21, _⟩ => signed277
  | ⟨22, _⟩ => signed278
  | ⟨23, _⟩ => signed279
  | ⟨24, _⟩ => signed280
  | ⟨25, _⟩ => signed281
  | ⟨26, _⟩ => signed282
  | ⟨27, _⟩ => signed283
  | ⟨28, _⟩ => signed284
  | ⟨29, _⟩ => signed285
  | ⟨30, _⟩ => signed286
  | ⟨31, _⟩ => signed287
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Step15.Projection
