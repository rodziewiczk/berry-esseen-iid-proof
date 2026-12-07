module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band374
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨132971/96000,11361/8000⟩, ⟨14663758917/80000000000,34215437473/160000000000⟩, (RationalRange.mk (41982339/10000000000) (3937261033/5000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10314288/10000000),(21661373/10000000),(15486075/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10681148/10000000),(22315238/10000000),(16272172/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10771236/10000000),(22331076/10000000),(17039334/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10848137/10000000),(22317681/10000000),(17792199/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10886578/10000000),(22256635/10000000),(18511864/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10937879/10000000),(22185687/10000000),(19220263/10000000)⟩,⟨(7555357/10000000),(13155999/10000000),(12522791/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10950905/10000000),(22067417/10000000),(19873812/10000000)⟩,⟨(7562127/10000000),(12923097/10000000),(13052821/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10952094/10000000),(21921215/10000000),(20490032/10000000)⟩,⟨(7772746/10000000),(12677075/10000000),(13549154/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10942316/10000000),(21747710/10000000),(21066588/10000000)⟩,⟨(7987119/10000000),(12419147/10000000),(13998066/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(10891240/10000000),(21524656/10000000),(21578570/10000000)⟩,⟨(8140999/10000000),(12148788/10000000),(14246925/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .defect [⟨(11096134/10000000),(21298107/10000000),(22069851/10000000)⟩,⟨(8333637/10000000),(11925364/10000000),(14595361/10000000)⟩,⟨(7994353/10000000),(11392513/10000000),(13528794/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .live [⟨(11307221/10000000),(21022766/10000000),(22493238/10000000)⟩,⟨(8394594/10000000),(11692822/10000000),(14602603/10000000)⟩,⟨(7995423/10000000),(11129554/10000000),(13383036/10000000)⟩,⟨(7954435/10000000),(11060504/10000000),(13246152/10000000)⟩,⟨(7950351/10000000),(11053288/10000000),(13232221/10000000)⟩,⟨(7949945/10000000),(11052563/10000000),(13230830/10000000)⟩,⟨(7949905/10000000),(11052491/10000000),(13230692/10000000)⟩,⟨(7949901/10000000),(11052484/10000000),(13230678/10000000)⟩] (.live ⟨⟨60505912955130232591/157146134438750000000,96640221483619767409/235357354812500000000⟩,⟨125716907551/157289213552,94142941925/78644606776⟩,⟨(7949901/10000000),(11052484/10000000),(13230678/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .live [⟨(11506079/10000000),(20725431/10000000),(22873279/10000000)⟩,⟨(8359423/10000000),(11452651/10000000),(14368179/10000000)⟩,⟨(7950820/10000000),(10846675/10000000),(13105971/10000000)⟩,⟨(7906808/10000000),(10777102/10000000),(12958213/10000000)⟩,⟨(7902231/10000000),(10769514/10000000),(12942516/10000000)⟩,⟨(7901757/10000000),(10768719/10000000),(12940881/10000000)⟩,⟨(7901707/10000000),(10768636/10000000),(12940712/10000000)⟩,⟨(7901702/10000000),(10768627/10000000),(12940694/10000000)⟩] (.live ⟨⟨58822762115130232591/155462983598750000000,96640221483619767409/233663802492500000000⟩,⟨124370386879/157289213552,93465520997/78644606776⟩,⟨(7901702/10000000),(10768627/10000000),(12940694/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (98633/50000) (274349/100000) .live [⟨(11682783/10000000),(20401166/10000000),(23203268/10000000)⟩,⟨(8120843/10000000),(11178146/10000000),(13659603/10000000)⟩,⟨(7865282/10000000),(10529625/10000000),(12699462/10000000)⟩,⟨(7837065/10000000),(10483109/10000000),(12599401/10000000)⟩,⟨(7834044/10000000),(10478249/10000000),(12588739/10000000)⟩,⟨(7833722/10000000),(10477731/10000000),(12587602/10000000)⟩,⟨(7833687/10000000),(10477676/10000000),(12587480/10000000)⟩,⟨(7833684/10000000),(10477670/10000000),(12587467/10000000)⟩] (.live ⟨⟨57191285115130232591/153831506598750000000,96640221483619767409/232022071752500000000⟩,⟨123065205279/157289213552,92808828701/78644606776⟩,⟨(7833684/10000000),(10477670/10000000),(12587467/10000000)⟩⟩))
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

noncomputable def sheet : RootSheet Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[22]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band11.val.rho (Fifteen.Seed.band11.val.signs[22]'(by decide)).beta (Fifteen.Seed.band11.val.signs[22]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band11.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band374
