module
public import Seventeen.Projection.Signed000
public import Seventeen.Projection.Signed001
public import Seventeen.Projection.Signed002
public import Seventeen.Projection.Signed003
public import Seventeen.Projection.Signed004
public import Seventeen.Projection.Signed005
public import Seventeen.Projection.Signed006
public import Seventeen.Projection.Signed007
public import Seventeen.Projection.Signed008
public import Seventeen.Projection.Signed009
public import Seventeen.Projection.Signed010
public import Seventeen.Projection.Signed011
public import Seventeen.Projection.Signed012
public import Seventeen.Projection.Signed013
public import Seventeen.Projection.Signed014
public import Seventeen.Projection.Signed015
public import Seventeen.Projection.Signed016
public import Seventeen.Projection.Signed017
public import Seventeen.Projection.Signed018
public import Seventeen.Projection.Signed019
public import Seventeen.Projection.Signed020
public import Seventeen.Projection.Signed021
public import Seventeen.Projection.Signed022
public import Seventeen.Projection.Signed023
public import Seventeen.Projection.Signed024
public import Seventeen.Projection.Signed025
public import Seventeen.Projection.Signed026
public import Seventeen.Projection.Signed027
public import Seventeen.Projection.Signed028
public import Seventeen.Projection.Signed029
public import Seventeen.Projection.Signed030
public import Seventeen.Projection.Signed031
@[expose] public section
namespace Sharp.Seventeen.Projection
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
end Sharp.Seventeen.Projection
