module

public import UniformTail.RootBands.Plan00
public import UniformTail.RootBands.Plan01
public import UniformTail.RootBands.Plan02
public import UniformTail.RootBands.Plan03
public import UniformTail.RootBands.Plan04
public import UniformTail.RootBands.Plan05
public import UniformTail.RootBands.Plan06
public import UniformTail.RootBands.Plan07
public import UniformTail.RootBands.Plan08
public import UniformTail.RootBands.Plan09
public import UniformTail.RootBands.Plan10
public import UniformTail.RootBands.Plan11
public import UniformTail.RootBands.Plan12
public import UniformTail.RootBands.Plan13
public import UniformTail.RootBands.Plan14
public import UniformTail.RootBands.Plan15
public import UniformTail.RootBands.Plan16
public import UniformTail.RootBands.Plan17
public import UniformTail.RootBands.Plan18
public import UniformTail.RootBands.Plan19
public import UniformTail.RootBands.Plan20
public import UniformTail.RootBands.Plan21
public import UniformTail.RootBands.Plan22
public import UniformTail.RootBands.Plan23

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def catalog : RootCatalog := fun k => match k with
  | ⟨0, _⟩ => plan00
  | ⟨1, _⟩ => plan01
  | ⟨2, _⟩ => plan02
  | ⟨3, _⟩ => plan03
  | ⟨4, _⟩ => plan04
  | ⟨5, _⟩ => plan05
  | ⟨6, _⟩ => plan06
  | ⟨7, _⟩ => plan07
  | ⟨8, _⟩ => plan08
  | ⟨9, _⟩ => plan09
  | ⟨10, _⟩ => plan10
  | ⟨11, _⟩ => plan11
  | ⟨12, _⟩ => plan12
  | ⟨13, _⟩ => plan13
  | ⟨14, _⟩ => plan14
  | ⟨15, _⟩ => plan15
  | ⟨16, _⟩ => plan16
  | ⟨17, _⟩ => plan17
  | ⟨18, _⟩ => plan18
  | ⟨19, _⟩ => plan19
  | ⟨20, _⟩ => plan20
  | ⟨21, _⟩ => plan21
  | ⟨22, _⟩ => plan22
  | ⟨23, _⟩ => plan23
  | ⟨k+24, h⟩ => by change k+24 < 24 at h; omega

end Sharp.UniformTail.RootBands
