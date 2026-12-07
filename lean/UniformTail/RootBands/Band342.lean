module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band342
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨12961/9600,132971/96000⟩, ⟨7065129999/40000000000,16485303331/80000000000⟩, (RationalRange.mk (643621247/30000000000) (4445754029/6000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(9598111/10000000),(21278982/10000000),(15030843/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(9920259/10000000),(21867257/10000000),(15748708/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(9999734/10000000),(21872323/10000000),(16449057/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10044179/10000000),(21832923/10000000),(17111511/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10077193/10000000),(21767479/10000000),(17767477/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10099241/10000000),(21676390/10000000),(18395413/10000000)⟩,⟨(6977932/10000000),(12779465/10000000),(12013191/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10108778/10000000),(21558491/10000000),(18990996/10000000)⟩,⟨(6968416/10000000),(12559644/10000000),(12488837/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10110391/10000000),(21417324/10000000),(19555165/10000000)⟩,⟨(7107463/10000000),(12329122/10000000),(12936899/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10077056/10000000),(21232033/10000000),(20063960/10000000)⟩,⟨(7278847/10000000),(12085102/10000000),(13318245/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10058344/10000000),(21040833/10000000),(20554477/10000000)⟩,⟨(7412356/10000000),(11834371/10000000),(13554941/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .defect [⟨(10013182/10000000),(20808061/10000000),(20988327/10000000)⟩,⟨(7544358/10000000),(11581208/10000000),(13776603/10000000)⟩,⟨(7284447/10000000),(11108233/10000000),(12868509/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .live [⟨(10196379/10000000),(20550312/10000000),(21380600/10000000)⟩,⟨(7587915/10000000),(11361947/10000000),(13756903/10000000)⟩,⟨(7285375/10000000),(10861977/10000000),(12724575/10000000)⟩,⟨(7258217/10000000),(10808943/10000000),(12623636/10000000)⟩,⟨(7255834/10000000),(10804088/10000000),(12614609/10000000)⟩,⟨(7255625/10000000),(10803658/10000000),(12613815/10000000)⟩,⟨(7255607/10000000),(10803621/10000000),(12613746/10000000)⟩,⟨(7255605/10000000),(10803617/10000000),(12613740/10000000)⟩] (.live ⟨⟨61485281694179546351/158365527832500000000,96880246138320453649/233772269435000000000⟩,⟨63346211133/78742210744,46754453887/39371105372⟩,⟨(7255605/10000000),(10803617/10000000),(12613740/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .live [⟨(10369696/10000000),(20272669/10000000),(21734508/10000000)⟩,⟨(7576924/10000000),(11135545/10000000),(13585003/10000000)⟩,⟨(7261531/10000000),(10602503/10000000),(12503127/10000000)⟩,⟨(7231821/10000000),(10548121/10000000),(12392509/10000000)⟩,⟨(7229096/10000000),(10542917/10000000),(12382170/10000000)⟩,⟨(7228847/10000000),(10542437/10000000),(12381220/10000000)⟩,⟨(7228824/10000000),(10542393/10000000),(12381134/10000000)⟩,⟨(7228822/10000000),(10542388/10000000),(12381126/10000000)⟩] (.live ⟨⟨59877129494179546351/156757375632500000000,96880246138320453649/232154867335000000000⟩,⟨62702950253/78742210744,46430973467/39371105372⟩,⟨(7228822/10000000),(10542388/10000000),(12381126/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (6014/3125) (132357/50000) .live [⟨(10525712/10000000),(19971399/10000000),(22044707/10000000)⟩,⟨(7400091/10000000),(10884117/10000000),(12972364/10000000)⟩,⟨(7209058/10000000),(10314900/10000000),(12179721/10000000)⟩,⟨(7190502/10000000),(10279654/10000000),(12107172/10000000)⟩,⟨(7188743/10000000),(10276405/10000000),(12100343/10000000)⟩,⟨(7188576/10000000),(10276099/10000000),(12099698/10000000)⟩,⟨(7188560/10000000),(10276070/10000000),(12099637/10000000)⟩,⟨(7188559/10000000),(10276067/10000000),(12099631/10000000)⟩] (.live ⟨⟨58300853894179546351/155181100032500000000,96880246138320453649/230569376875000000000⟩,⟨62072440013/78742210744,46113875375/39371105372⟩,⟨(7188559/10000000),(10276067/10000000),(12099631/10000000)⟩⟩))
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

noncomputable def sheet : RootSheet Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[22]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band10.val.rho (Fifteen.Seed.band10.val.signs[22]'(by decide)).beta (Fifteen.Seed.band10.val.signs[22]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band10.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band342
