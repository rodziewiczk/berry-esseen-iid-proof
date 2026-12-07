module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band245
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨119527/96000,15361/12000⟩, ⟨4096024031/32000000000,12288072093/80000000000⟩, (RationalRange.mk (85671797/30000000000) (16652650819/30000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7027693/10000000),(19185451/10000000),(13633438/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7181693/10000000),(19526782/10000000),(14149023/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7221926/10000000),(19499800/10000000),(14671797/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7255670/10000000),(19454222/10000000),(15177981/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7260945/10000000),(19369282/10000000),(15657030/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7259682/10000000),(19265806/10000000),(16118982/10000000)⟩,⟨(4897289/10000000),(11055070/10000000),(10311227/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7253028/10000000),(19144876/10000000),(16559644/10000000)⟩,⟨(4894087/10000000),(10877463/10000000),(10658349/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7239723/10000000),(19005286/10000000),(16976039/10000000)⟩,⟨(4940233/10000000),(10691932/10000000),(10986310/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7221910/10000000),(18849048/10000000),(17368728/10000000)⟩,⟨(5021322/10000000),(10500020/10000000),(11186160/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7198212/10000000),(18674829/10000000),(17734881/10000000)⟩,⟨(5099145/10000000),(10301474/10000000),(11360984/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .defect [⟨(7170036/10000000),(18483938/10000000),(18074522/10000000)⟩,⟨(5148787/10000000),(10097430/10000000),(11415942/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .live [⟨(7116436/10000000),(18255320/10000000),(18365409/10000000)⟩,⟨(5163789/10000000),(9889458/10000000),(11337380/10000000)⟩,⟨(5040575/10000000),(9551879/10000000),(10723954/10000000)⟩,⟨(5033994/10000000),(9530491/10000000),(10688158/10000000)⟩,⟨(5033644/10000000),(9529314/10000000),(10686225/10000000)⟩,⟨(5033626/10000000),(9529251/10000000),(10686122/10000000)⟩,⟨(5033625/10000000),(9529247/10000000),(10686117/10000000)⟩,⟨(5033625/10000000),(9529247/10000000),(10686116/10000000)⟩] (.live ⟨⟨710567116167086959/1694182924075000000,983615807907913041/2250169159137500000⟩,⟨67767316963/79341925680,180013532731/158683851360⟩,⟨(5033625/10000000),(9529247/10000000),(10686116/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .live [⟨(7234447/10000000),(18033312/10000000),(18650842/10000000)⟩,⟨(5186235/10000000),(9705292/10000000),(11296111/10000000)⟩,⟨(5048806/10000000),(9353626/10000000),(10620647/10000000)⟩,⟨(5041167/10000000),(9330294/10000000),(10579432/10000000)⟩,⟨(5040746/10000000),(9328956/10000000),(10577120/10000000)⟩,⟨(5040722/10000000),(9328882/10000000),(10576992/10000000)⟩,⟨(5040721/10000000),(9328878/10000000),(10576985/10000000)⟩,⟨(5040721/10000000),(9328878/10000000),(10576984/10000000)⟩] (.live ⟨⟨77473024151898551/186763669475000000,327871935969304347/745603588712500000⟩,⟨7470546779/8815769520,59648287097/52894617120⟩,⟨(5040721/10000000),(9328878/10000000),(10576984/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (35599/20000) (7369/3125) .geometry [⟨(7310367/10000000),(17773327/10000000),(18850804/10000000)⟩,⟨(5138715/10000000),(9511366/10000000),(10969319/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band07.val.rho (Fifteen.Seed.band07.val.signs[21]'(by decide)).beta (Fifteen.Seed.band07.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band07.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band245
