module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band213
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨19361/16000,119527/96000⟩, ⟨482095951/4000000000,1446287853/10000000000⟩, (RationalRange.mk (59162737/3000000000) (7584578671/15000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6404780/10000000),(18689846/10000000),(13113711/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6545421/10000000),(18986112/10000000),(13588881/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6571832/10000000),(18945220/10000000),(14046496/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6579501/10000000),(18875146/10000000),(14475939/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6591705/10000000),(18799425/10000000),(14906443/10000000)⟩,⟨(4433602/10000000),(10806015/10000000),(9576515/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6590781/10000000),(18700237/10000000),(15321609/10000000)⟩,⟨(4432292/10000000),(10651870/10000000),(9904563/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6585129/10000000),(18586054/10000000),(15719067/10000000)⟩,⟨(4429949/10000000),(10491240/10000000),(10218564/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6575681/10000000),(18457809/10000000),(16098485/10000000)⟩,⟨(4453352/10000000),(10325018/10000000),(10513303/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6561442/10000000),(18314484/10000000),(16457545/10000000)⟩,⟨(4520231/10000000),(10152873/10000000),(10687424/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .defect [⟨(6544127/10000000),(18157795/10000000),(16796903/10000000)⟩,⟨(4587416/10000000),(9975807/10000000),(10852523/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .live [⟨(6501386/10000000),(17965029/10000000),(17092284/10000000)⟩,⟨(4628185/10000000),(9792035/10000000),(10893778/10000000)⟩,⟨(4525048/10000000),(9469125/10000000),(10330335/10000000)⟩,⟨(4520188/10000000),(9450917/10000000),(10301200/10000000)⟩,⟨(4519960/10000000),(9450030/10000000),(10299808/10000000)⟩,⟨(4519949/10000000),(9449988/10000000),(10299742/10000000)⟩,⟨(4519949/10000000),(9449986/10000000),(10299739/10000000)⟩,⟨(4519949/10000000),(9449986/10000000),(10299739/10000000)⟩] (.live ⟨⟨1140580380864755639/2680383456562500000,1539803075697744361/3499006758281250000⟩,⟨8577227061/9927104152,22393643253/19854208304⟩,⟨(4519949/10000000),(9449986/10000000),(10299739/10000000)⟩⟩))
  | ⟨11, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .live [⟨(6476675/10000000),(17780244/10000000),(17387923/10000000)⟩,⟨(4646724/10000000),(9606424/10000000),(10841041/10000000)⟩,⟨(4540983/10000000),(9294441/10000000),(10271177/10000000)⟩,⟨(4535777/10000000),(9276140/10000000),(10240450/10000000)⟩,⟨(4535522/10000000),(9275210/10000000),(10238920/10000000)⟩,⟨(4535510/10000000),(9275164/10000000),(10238844/10000000)⟩,⟨(4535509/10000000),(9275162/10000000),(10238841/10000000)⟩,⟨(4535509/10000000),(9275161/10000000),(10238840/10000000)⟩] (.live ⟨⟨1121818149614755639/2661621225312500000,1539803075697744361/3480184199531250000⟩,⟨8517187921/9927104152,22273178877/19854208304⟩,⟨(4535509/10000000),(9275161/10000000),(10238840/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .live [⟨(6427894/10000000),(17560574/10000000),(17639360/10000000)⟩,⟨(4659258/10000000),(9417114/10000000),(10766060/10000000)⟩,⟨(4552529/10000000),(9116072/10000000),(10193327/10000000)⟩,⟨(4547066/10000000),(9097913/10000000),(10161353/10000000)⟩,⟨(4546788/10000000),(9096956/10000000),(10159701/10000000)⟩,⟨(4546774/10000000),(9096907/10000000),(10159616/10000000)⟩,⟨(4546773/10000000),(9096904/10000000),(10159612/10000000)⟩,⟨(4546773/10000000),(9096904/10000000),(10159612/10000000)⟩] (.live ⟨⟨157595207980679377/377567075937500000,1539803075697744361/3461471805156250000⟩,⟨1208214643/1418157736,22153419553/19854208304⟩,⟨(4546773/10000000),(9096904/10000000),(10159612/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (86589/50000) (23099/10000) .geometry [⟨(6511165/10000000),(17350002/10000000),(17842988/10000000)⟩,⟨(4620553/10000000),(9244890/10000000),(10468273/10000000)⟩] .empty)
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

noncomputable def sheet : RootSheet Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[21]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band06.val.rho (Fifteen.Seed.band06.val.signs[21]'(by decide)).beta (Fifteen.Seed.band06.val.signs[21]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band06.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band213
