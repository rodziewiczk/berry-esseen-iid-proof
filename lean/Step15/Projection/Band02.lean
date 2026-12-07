module
public import Step15.Projection.Signed064
public import Step15.Projection.Signed065
public import Step15.Projection.Signed066
public import Step15.Projection.Signed067
public import Step15.Projection.Signed068
public import Step15.Projection.Signed069
public import Step15.Projection.Signed070
public import Step15.Projection.Signed071
public import Step15.Projection.Signed072
public import Step15.Projection.Signed073
public import Step15.Projection.Signed074
public import Step15.Projection.Signed075
public import Step15.Projection.Signed076
public import Step15.Projection.Signed077
public import Step15.Projection.Signed078
public import Step15.Projection.Signed079
public import Step15.Projection.Signed080
public import Step15.Projection.Signed081
public import Step15.Projection.Signed082
public import Step15.Projection.Signed083
public import Step15.Projection.Signed084
public import Step15.Projection.Signed085
public import Step15.Projection.Signed086
public import Step15.Projection.Signed087
public import Step15.Projection.Signed088
public import Step15.Projection.Signed089
public import Step15.Projection.Signed090
public import Step15.Projection.Signed091
public import Step15.Projection.Signed092
public import Step15.Projection.Signed093
public import Step15.Projection.Signed094
public import Step15.Projection.Signed095
@[expose] public section
namespace Sharp.Step15.Projection
noncomputable def certifiedBand02 : BandCertificate Seed.band02.val :=
  fun j => match j with
  | ⟨0, _⟩ => signed064
  | ⟨1, _⟩ => signed065
  | ⟨2, _⟩ => signed066
  | ⟨3, _⟩ => signed067
  | ⟨4, _⟩ => signed068
  | ⟨5, _⟩ => signed069
  | ⟨6, _⟩ => signed070
  | ⟨7, _⟩ => signed071
  | ⟨8, _⟩ => signed072
  | ⟨9, _⟩ => signed073
  | ⟨10, _⟩ => signed074
  | ⟨11, _⟩ => signed075
  | ⟨12, _⟩ => signed076
  | ⟨13, _⟩ => signed077
  | ⟨14, _⟩ => signed078
  | ⟨15, _⟩ => signed079
  | ⟨16, _⟩ => signed080
  | ⟨17, _⟩ => signed081
  | ⟨18, _⟩ => signed082
  | ⟨19, _⟩ => signed083
  | ⟨20, _⟩ => signed084
  | ⟨21, _⟩ => signed085
  | ⟨22, _⟩ => signed086
  | ⟨23, _⟩ => signed087
  | ⟨24, _⟩ => signed088
  | ⟨25, _⟩ => signed089
  | ⟨26, _⟩ => signed090
  | ⟨27, _⟩ => signed091
  | ⟨28, _⟩ => signed092
  | ⟨29, _⟩ => signed093
  | ⟨30, _⟩ => signed094
  | ⟨31, _⟩ => signed095
  | ⟨k+32, impossible⟩ => by change k+32 < 32 at impossible; omega
end Sharp.Step15.Projection
