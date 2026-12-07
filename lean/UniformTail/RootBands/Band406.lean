module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band406
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨11361/8000,139693/96000⟩, ⟨15164988753/80000000000,35384973757/160000000000⟩, (RationalRange.mk (-209192269/15000000000) (6248519147/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11060374/10000000),(22102052/10000000),(15979649/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11464588/10000000),(22743992/10000000),(16788917/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11594781/10000000),(22791662/10000000),(17645512/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11682107/10000000),(22787439/10000000),(18470793/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11754197/10000000),(22750951/10000000),(19275920/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11784140/10000000),(22663574/10000000),(20025992/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11827018/10000000),(22563739/10000000),(20757440/10000000)⟩,⟨(8230162/10000000),(13282819/10000000),(13634806/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11828309/10000000),(22413553/10000000),(21426932/10000000)⟩,⟨(8480653/10000000),(13021919/10000000),(14181589/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11816511/10000000),(22232834/10000000),(22051852/10000000)⟩,⟨(8740367/10000000),(12747357/10000000),(14687911/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(11959759/10000000),(22018980/10000000),(22626553/10000000)⟩,⟨(8953500/10000000),(12505316/10000000),(15054861/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .defect [⟨(12223665/10000000),(21758678/10000000),(23135426/10000000)⟩,⟨(9193383/10000000),(12272394/10000000),(15471276/10000000)⟩,⟨(8758751/10000000),(11681681/10000000),(14224327/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .live [⟨(12500325/10000000),(21490747/10000000),(23613938/10000000)⟩,⟨(9287763/10000000),(12032177/10000000),(15534608/10000000)⟩,⟨(8764175/10000000),(11404674/10000000),(14087383/10000000)⟩,⟨(8702479/10000000),(11314786/10000000),(13901705/10000000)⟩,⟨(8695495/10000000),(11304077/10000000),(13880205/10000000)⟩,⟨(8694708/10000000),(11302856/10000000),(13877769/10000000)⟩,⟨(8694619/10000000),(11302718/10000000),(13877494/10000000)⟩,⟨(8694609/10000000),(11302702/10000000),(13877463/10000000)⟩] (.live ⟨⟨59469646860672935431/155876258063750000000,96406611203077064569/236718801262500000000⟩,⟨124701006451/157098989392,94687520505/78549494696⟩,⟨(8694609/10000000),(11302702/10000000),(13877463/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .live [⟨(12721881/10000000),(21170682/10000000),(24016743/10000000)⟩,⟨(9211140/10000000),(11778491/10000000),(15199990/10000000)⟩,⟨(8690913/10000000),(11095071/10000000),(13745142/10000000)⟩,⟨(8626695/10000000),(11007377/10000000),(13550387/10000000)⟩,⟨(8619117/10000000),(10996474/10000000),(13526861/10000000)⟩,⟨(8618227/10000000),(10995177/10000000),(13524085/10000000)⟩,⟨(8618123/10000000),(10995025/10000000),(13523758/10000000)⟩,⟨(8618110/10000000),(10995007/10000000),(13523720/10000000)⟩] (.live ⟨⟨57733110940672935431/154139722143750000000,96406611203077064569/234970799602500000000⟩,⟨123311777715/157098989392,93988319841/78549494696⟩,⟨(8618110/10000000),(10995007/10000000),(13523720/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (50521/25000) (56797/20000) .live [⟨(12920927/10000000),(20823963/10000000),(24366453/10000000)⟩,⟨(8895936/10000000),(11478783/10000000),(14385735/10000000)⟩,⟨(8562829/10000000),(10747027/10000000),(13244499/10000000)⟩,⟨(8520946/10000000),(10687004/10000000),(13109523/10000000)⟩,⟨(8515881/10000000),(10679904/10000000),(13093245/10000000)⟩,⟨(8515271/10000000),(10679050/10000000),(13091285/10000000)⟩,⟨(8515198/10000000),(10678947/10000000),(13091049/10000000)⟩,⟨(8515189/10000000),(10678935/10000000),(13091021/10000000)⟩] (.live ⟨⟨56069205620672935431/152475816823750000000,96406611203077064569/233295716242500000000⟩,⟨121980653459/157098989392,93318286497/78549494696⟩,⟨(8515189/10000000),(10678935/10000000),(13091021/10000000)⟩⟩))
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

noncomputable def sheet : RootSheet Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[22]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band12.val.rho (Fifteen.Seed.band12.val.signs[22]'(by decide)).beta (Fifteen.Seed.band12.val.signs[22]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band12.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band406
