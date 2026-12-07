module

public import UniformTail.RootBands.Band000
public import UniformTail.RootBands.Band001
public import UniformTail.RootBands.Band002
public import UniformTail.RootBands.Band003
public import UniformTail.RootBands.Band004
public import UniformTail.RootBands.Band005
public import UniformTail.RootBands.Band006
public import UniformTail.RootBands.Band007
public import UniformTail.RootBands.Band008
public import UniformTail.RootBands.Band009
public import UniformTail.RootBands.Band010
public import UniformTail.RootBands.Band011
public import UniformTail.RootBands.Band012
public import UniformTail.RootBands.Band013
public import UniformTail.RootBands.Band014
public import UniformTail.RootBands.Band015
public import UniformTail.RootBands.Band016
public import UniformTail.RootBands.Band017
public import UniformTail.RootBands.Band018
public import UniformTail.RootBands.Band019
public import UniformTail.RootBands.Band020
public import UniformTail.RootBands.Band021
public import UniformTail.RootBands.Band022
public import UniformTail.RootBands.Band023
public import UniformTail.RootBands.Band024
public import UniformTail.RootBands.Band025
public import UniformTail.RootBands.Band026
public import UniformTail.RootBands.Band027
public import UniformTail.RootBands.Band028
public import UniformTail.RootBands.Band029
public import UniformTail.RootBands.Band030
public import UniformTail.RootBands.Band031

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan00 : BandPlan Fifteen.Seed.band00.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band000.sheet
  | ⟨1, _⟩ => Band001.sheet
  | ⟨2, _⟩ => Band002.sheet
  | ⟨3, _⟩ => Band003.sheet
  | ⟨4, _⟩ => Band004.sheet
  | ⟨5, _⟩ => Band005.sheet
  | ⟨6, _⟩ => Band006.sheet
  | ⟨7, _⟩ => Band007.sheet
  | ⟨8, _⟩ => Band008.sheet
  | ⟨9, _⟩ => Band009.sheet
  | ⟨10, _⟩ => Band010.sheet
  | ⟨11, _⟩ => Band011.sheet
  | ⟨12, _⟩ => Band012.sheet
  | ⟨13, _⟩ => Band013.sheet
  | ⟨14, _⟩ => Band014.sheet
  | ⟨15, _⟩ => Band015.sheet
  | ⟨16, _⟩ => Band016.sheet
  | ⟨17, _⟩ => Band017.sheet
  | ⟨18, _⟩ => Band018.sheet
  | ⟨19, _⟩ => Band019.sheet
  | ⟨20, _⟩ => Band020.sheet
  | ⟨21, _⟩ => Band021.sheet
  | ⟨22, _⟩ => Band022.sheet
  | ⟨23, _⟩ => Band023.sheet
  | ⟨24, _⟩ => Band024.sheet
  | ⟨25, _⟩ => Band025.sheet
  | ⟨26, _⟩ => Band026.sheet
  | ⟨27, _⟩ => Band027.sheet
  | ⟨28, _⟩ => Band028.sheet
  | ⟨29, _⟩ => Band029.sheet
  | ⟨30, _⟩ => Band030.sheet
  | ⟨31, _⟩ => Band031.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
