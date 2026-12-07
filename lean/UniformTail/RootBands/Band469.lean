module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band469
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨268065747/1600000000,804197241/4000000000⟩, (RationalRange.mk (-11129669/78125000) (8735285387/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12289060/10000000),(23202690/10000000),(17765236/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12621533/10000000),(23453879/10000000),(18493235/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12652372/10000000),(23071229/10000000),(19193981/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12791200/10000000),(23092842/10000000),(20201139/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12875349/10000000),(23050742/10000000),(21140451/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12938765/10000000),(22967320/10000000),(22029631/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(12982514/10000000),(22843361/10000000),(22863946/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(13317046/10000000),(22659100/10000000),(23619133/10000000)⟩,⟨(9422417/10000000),(13259721/10000000),(15258688/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(13729077/10000000),(22435552/10000000),(24312225/10000000)⟩,⟨(9802379/10000000),(13011079/10000000),(15960689/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(14119406/10000000),(22173880/10000000),(24940492/10000000)⟩,⟨(10102268/10000000),(12745128/10000000),(16442033/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(14441397/10000000),(21848240/10000000),(25476321/10000000)⟩,⟨(10386075/10000000),(12457397/10000000),(16859089/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(14774281/10000000),(21514392/10000000),(25969059/10000000)⟩,⟨(10432185/10000000),(12161055/10000000),(16791353/10000000)⟩,⟨(9684442/10000000),(11374457/10000000),(14921825/10000000)⟩] .empty)
  | ⟨12, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .defect [⟨(15029975/10000000),(21118833/10000000),(26366107/10000000)⟩,⟨(10352260/10000000),(11846133/10000000),(16472064/10000000)⟩,⟨(9549840/10000000),(11003872/10000000),(14463918/10000000)⟩,⟨(9450273/10000000),(10876648/10000000),(14185151/10000000)⟩] .empty)
  | ⟨13, _⟩ => (RootProjection.mk (44271/20000) (14681/5000) .geometry [⟨(15213131/10000000),(20667977/10000000),(26671527/10000000)⟩,⟨(9925920/10000000),(11484540/10000000),(15495556/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[21]'(by decide)).beta (Fifteen.Seed.band14.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band469
