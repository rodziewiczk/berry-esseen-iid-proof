module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band050
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨99361/96000,51361/48000⟩, ⟨1065736987/40000000000,3197210961/80000000000⟩, (RationalRange.mk (-469494337/30000000000) (2214254453/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2734368/10000000),(13631629/10000000),(10144411/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2725015/10000000),(13562701/10000000),(10209309/10000000)⟩,⟨(1599077/10000000),(7103198/10000000),(6110325/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2715119/10000000),(13471970/10000000),(10322232/10000000)⟩,⟨(1602894/10000000),(7064775/10000000),(6223702/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2706154/10000000),(13398762/10000000),(10445552/10000000)⟩,⟨(1604248/10000000),(7005586/10000000),(6336670/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2696863/10000000),(13323398/10000000),(10565892/10000000)⟩,⟨(1605106/10000000),(6941000/10000000),(6447819/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2687264/10000000),(13245908/10000000),(10683182/10000000)⟩,⟨(1606062/10000000),(6875910/10000000),(6557082/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2677379/10000000),(13166324/10000000),(10797354/10000000)⟩,⟨(1607136/10000000),(6810353/10000000),(6636498/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2686258/10000000),(13117288/10000000),(10942035/10000000)⟩,⟨(1608518/10000000),(6746344/10000000),(6709572/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2675861/10000000),(13033681/10000000),(11049628/10000000)⟩,⟨(1617283/10000000),(6679955/10000000),(6777940/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .defect [⟨(2665240/10000000),(12948079/10000000),(11153931/10000000)⟩,⟨(1630899/10000000),(6613216/10000000),(6827783/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .live [⟨(2654418/10000000),(12860519/10000000),(11254889/10000000)⟩,⟨(1641766/10000000),(6546166/10000000),(6851158/10000000)⟩,⟨(1624580/10000000),(6413599/10000000),(6645894/10000000)⟩,⟨(1624310/10000000),(6411033/10000000),(6642261/10000000)⟩,⟨(1624306/10000000),(6410991/10000000),(6642202/10000000)⟩,⟨(1624306/10000000),(6410990/10000000),(6642201/10000000)⟩,⟨(1624306/10000000),(6410990/10000000),(6642201/10000000)⟩,⟨(1624306/10000000),(6410990/10000000),(6642201/10000000)⟩] (.live ⟨⟨921331477550709999/1920621605575000000,999290128024290001/2052951436750000000⟩,⟨76824864223/79971600080,8211805747/7997160008⟩,⟨(1624306/10000000),(6410990/10000000),(6642201/10000000)⟩⟩))
  | ⟨11, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .live [⟨(2643416/10000000),(12771035/10000000),(11354325/10000000)⟩,⟨(1652389/10000000),(6478842/10000000),(6872401/10000000)⟩,⟨(1635013/10000000),(6350082/10000000),(6668666/10000000)⟩,⟨(1634732/10000000),(6347524/10000000),(6664956/10000000)⟩,⟨(1634727/10000000),(6347481/10000000),(6664894/10000000)⟩,⟨(1634727/10000000),(6347480/10000000),(6664893/10000000)⟩,⟨(1634727/10000000),(6347480/10000000),(6664893/10000000)⟩,⟨(1634727/10000000),(6347480/10000000),(6664893/10000000)⟩] (.live ⟨⟨917094991950709999/1916385119975000000,999290128024290001/2048713067550000000⟩,⟨76655404799/79971600080,40974261351/39985800040⟩,⟨(1634727/10000000),(6347480/10000000),(6664893/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .live [⟨(2632259/10000000),(12679666/10000000),(11452850/10000000)⟩,⟨(1662520/10000000),(6411283/10000000),(6889339/10000000)⟩,⟨(1645219/10000000),(6286274/10000000),(6689367/10000000)⟩,⟨(1644929/10000000),(6283758/10000000),(6685631/10000000)⟩,⟨(1644924/10000000),(6283714/10000000),(6685567/10000000)⟩,⟨(1644924/10000000),(6283714/10000000),(6685566/10000000)⟩,⟨(1644924/10000000),(6283714/10000000),(6685566/10000000)⟩,⟨(1644924/10000000),(6283714/10000000),(6685566/10000000)⟩] (.live ⟨⟨912856990750709999/1912147118775000000,999290128024290001/2044473173750000000⟩,⟨76485884751/79971600080,8177892695/7997160008⟩,⟨(1644924/10000000),(6283714/10000000),(6685566/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (4209/2500) (35599/20000) .geometry [⟨(2620970/10000000),(12586450/10000000),(11478017/10000000)⟩,⟨(1661658/10000000),(6343101/10000000),(6808494/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[18]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band01.val.rho (Fifteen.Seed.band01.val.signs[18]'(by decide)).beta (Fifteen.Seed.band01.val.signs[18]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band01.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band050
