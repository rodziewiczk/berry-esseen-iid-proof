module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band277
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨15361/12000,42083/32000⟩, ⟨4316144809/32000000000,12948434427/80000000000⟩, (RationalRange.mk (-152643793/10000000000) (6032210189/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7725727/10000000),(19884590/10000000),(14261456/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7912487/10000000),(20186065/10000000),(14808318/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7954100/10000000),(20152999/10000000),(15391155/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7987619/10000000),(20098463/10000000),(15960734/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7989854/10000000),(20001862/10000000),(16499403/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(8007760/10000000),(19905046/10000000),(17036397/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7995693/10000000),(19767379/10000000),(17525845/10000000)⟩,⟨(5390631/10000000),(11299817/10000000),(11212023/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7975344/10000000),(19608145/10000000),(17986551/10000000)⟩,⟨(5483778/10000000),(11088816/10000000),(11582362/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7948412/10000000),(19428827/10000000),(18418191/10000000)⟩,⟨(5585267/10000000),(10870125/10000000),(11820259/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7916801/10000000),(19231091/10000000),(18820713/10000000)⟩,⟨(5678556/10000000),(10645090/10000000),(12010563/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(7894864/10000000),(19013138/10000000),(19190680/10000000)⟩,⟨(5739971/10000000),(10420933/10000000),(12084842/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .defect [⟨(8040247/10000000),(18778057/10000000),(19529687/10000000)⟩,⟨(5766271/10000000),(10219534/10000000),(12044644/10000000)⟩,⟨(5597952/10000000),(9823256/10000000),(11298491/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .live [⟨(8151119/10000000),(18502181/10000000),(19813304/10000000)⟩,⟨(5783539/10000000),(10009761/10000000),(11973183/10000000)⟩,⟨(5596947/10000000),(9598867/10000000),(11153391/10000000)⟩,⟨(5585088/10000000),(9567543/10000000),(11096063/10000000)⟩,⟨(5584344/10000000),(9565494/10000000),(11092396/10000000)⟩,⟨(5584297/10000000),(9565364/10000000),(11092165/10000000)⟩,⟨(5584294/10000000),(9565356/10000000),(11092150/10000000)⟩,⟨(5584294/10000000),(9565356/10000000),(11092150/10000000)⟩] (.live ⟨⟨17214478139492259271/41759665983125000000,24545187843632740729/56395298399062500000⟩,⟨66815465573/79268960432,180464954877/158537920864⟩,⟨(5584294/10000000),(9565356/10000000),(11092150/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (187631/100000) (245443/100000) .geometry [⟨(8247473/10000000),(18208834/10000000),(20051275/10000000)⟩,⟨(5716943/10000000),(9793580/10000000),(11597987/10000000)⟩] .empty)
  | ⟨k+14, h⟩ => by omega

private theorem checked0 : (witness 0).check (cell 0) ceiling := by decide +kernel
private theorem checked1 : (witness 1).check (cell 1) ceiling := by decide +kernel
private theorem checked2 : (witness 2).check (cell 2) ceiling := by decide +kernel
private theorem checked3 : (witness 3).check (cell 3) ceiling := by decide +kernel
private theorem checked4 : (witness 4).check (cell 4) ceiling := by decide +kernel
private theorem checked5 : (witness 5).check (cell 5) ceiling := by decide +kernel
private theorem checked6 : (witness 6).check (cell 6) ceiling := by decide +kernel
private theorem checked7 : (witness 7).check (cell 7) ceiling := by decide +kernel
private theorem checked8 : (witness 8).check (cell 8) ceiling := by decide +kernel
private theorem checked9 : (witness 9).check (cell 9) ceiling := by decide +kernel
private theorem checked10 : (witness 10).check (cell 10) ceiling := by decide +kernel
private theorem checked11 : (witness 11).check (cell 11) ceiling := by decide +kernel
private theorem checked12 : (witness 12).check (cell 12) ceiling := by decide +kernel
private theorem checked13 : (witness 13).check (cell 13) ceiling := by decide +kernel

theorem checked (i : Fin 14) : (witness i).check (cell i) ceiling := match i with
  | ⟨0, _⟩ => checked0
  | ⟨1, _⟩ => checked1
  | ⟨2, _⟩ => checked2
  | ⟨3, _⟩ => checked3
  | ⟨4, _⟩ => checked4
  | ⟨5, _⟩ => checked5
  | ⟨6, _⟩ => checked6
  | ⟨7, _⟩ => checked7
  | ⟨8, _⟩ => checked8
  | ⟨9, _⟩ => checked9
  | ⟨10, _⟩ => checked10
  | ⟨11, _⟩ => checked11
  | ⟨12, _⟩ => checked12
  | ⟨13, _⟩ => checked13
  | ⟨k+14, h⟩ => by omega

noncomputable def sheet : RootSheet Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band08.val.rho (Fifteen.Seed.band08.val.signs[21]'(by decide)).beta (Fifteen.Seed.band08.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band08.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band277
