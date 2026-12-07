module
public import Step16.Projection.Signed000
public import Step16.Projection.Signed001
public import Step16.Projection.Signed002
public import Step16.Projection.Signed003
public import Step16.Projection.Signed004
public import Step16.Projection.Signed005
public import Step16.Projection.Signed006
public import Step16.Projection.Signed007
public import Step16.Projection.Signed008
public import Step16.Projection.Signed009
public import Step16.Projection.Signed010
public import Step16.Projection.Signed011
public import Step16.Projection.Signed012
public import Step16.Projection.Signed013
public import Step16.Projection.Signed014
public import Step16.Projection.Signed015
public import Step16.Projection.Signed016
public import Step16.Projection.Signed017
public import Step16.Projection.Signed018
public import Step16.Projection.Signed019
public import Step16.Projection.Signed020
public import Step16.Projection.Signed021
public import Step16.Projection.Signed022
public import Step16.Projection.Signed023
public import Step16.Projection.Signed024
public import Step16.Projection.Signed025
public import Step16.Projection.Signed026
public import Step16.Projection.Signed027
public import Step16.Projection.Signed028
public import Step16.Projection.Signed029
public import Step16.Projection.Signed030
public import Step16.Projection.Signed031
@[expose] public section
namespace Sharp.Step16.Projection
noncomputable def certifiedBand00 : BandCertificate Seed.band00.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed000
  | ⟨1, _⟩ => signed001
  | ⟨2, _⟩ => signed002
  | ⟨3, _⟩ => signed003
  | ⟨4, _⟩ => signed004
  | ⟨5, _⟩ => signed005
  | ⟨6, _⟩ => signed006
  | ⟨7, _⟩ => signed007
  | ⟨8, _⟩ => signed008
  | ⟨9, _⟩ => signed009
  | ⟨10, _⟩ => signed010
  | ⟨11, _⟩ => signed011
  | ⟨12, _⟩ => signed012
  | ⟨13, _⟩ => signed013
  | ⟨14, _⟩ => signed014
  | ⟨15, _⟩ => signed015
  | ⟨16, _⟩ => signed016
  | ⟨17, _⟩ => signed017
  | ⟨18, _⟩ => signed018
  | ⟨19, _⟩ => signed019
  | ⟨20, _⟩ => signed020
  | ⟨21, _⟩ => signed021
  | ⟨22, _⟩ => signed022
  | ⟨23, _⟩ => signed023
  | ⟨24, _⟩ => signed024
  | ⟨25, _⟩ => signed025
  | ⟨26, _⟩ => signed026
  | ⟨27, _⟩ => signed027
  | ⟨28, _⟩ => signed028
  | ⟨29, _⟩ => signed029
  | ⟨30, _⟩ => signed030
  | ⟨31, _⟩ => signed031
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Step16.Projection
