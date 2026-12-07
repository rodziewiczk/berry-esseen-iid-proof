module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band470
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨71527/48000,9761/6400⟩, ⟨804197241/4000000000,1876460229/8000000000⟩, (RationalRange.mk (-52568209/1000000000) (9224396297/10000000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(12636935/10000000),(22995398/10000000),(16983597/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13123300/10000000),(23567483/10000000),(17794962/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13285261/10000000),(23643151/10000000),(18779421/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13428619/10000000),(23680520/10000000),(19758214/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13519089/10000000),(23658058/10000000),(20681351/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13619617/10000000),(23615948/10000000),(21580931/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13677630/10000000),(23520993/10000000),(22416646/10000000)⟩,⟨(9622964/10000000),(13987746/10000000),(14701518/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13673210/10000000),(23360806/10000000),(23171995/10000000)⟩,⟨(9952491/10000000),(13697522/10000000),(15329832/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(13920723/10000000),(23192322/10000000),(23900268/10000000)⟩,⟨(10336956/10000000),(13455299/10000000),(16035775/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(14298106/10000000),(22958332/10000000),(24540697/10000000)⟩,⟨(10684634/10000000),(13219523/10000000),(16612424/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .defect [⟨(14662752/10000000),(22694432/10000000),(25125275/10000000)⟩,⟨(11036981/10000000),(12971072/10000000),(17149433/10000000)⟩,⟨(10357639/10000000),(12256265/10000000),(15500493/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .live [⟨(15002788/10000000),(22397082/10000000),(25647336/10000000)⟩,⟨(11231247/10000000),(12710596/10000000),(17349464/10000000)⟩,⟨(10393875/10000000),(11957791/10000000),(15418451/10000000)⟩,⟨(10270524/10000000),(11815934/10000000),(15106875/10000000)⟩,⟨(10253504/10000000),(11794953/10000000),(15062564/10000000)⟩,⟨(10251175/10000000),(11792033/10000000),(15056457/10000000)⟩,⟨(10250856/10000000),(11791632/10000000),(15055621/10000000)⟩,⟨(10250813/10000000),(11791577/10000000),(15055506/10000000)⟩] (.live ⟨⟨14364006564484716679/38353485938750000000,23989479374265283321/59768175642500000000⟩,⟨30682788751/39183244888,23907270257/19591622444⟩,⟨(10250813/10000000),(11791577/10000000),(15055506/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .live [⟨(15270552/10000000),(22039712/10000000),(26079306/10000000)⟩,⟨(11026049/10000000),(12433228/10000000),(16776120/10000000)⟩,⟨(10249952/10000000),(11588344/10000000),(14940550/10000000)⟩,⟨(10130284/10000000),(11459095/10000000),(14634362/10000000)⟩,⟨(10113061/10000000),(11439215/10000000),(14588975/10000000)⟩,⟨(10110605/10000000),(11436331/10000000),(14582458/10000000)⟩,⟨(10110255/10000000),(11435918/10000000),(14581528/10000000)⟩,⟨(10110205/10000000),(11435860/10000000),(14581396/10000000)⟩] (.live ⟨⟨13908939809484716679/37898419183750000000,23989479374265283321/59309730902500000000⟩,⟨30318735347/39183244888,23723892361/19591622444⟩,⟨(10110205/10000000),(11435860/10000000),(14581396/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (211719/100000) (149219/50000) .live [⟨(15514092/10000000),(21656182/10000000),(26450686/10000000)⟩,⟨(10529072/10000000),(12074889/10000000),(15745213/10000000)⟩,⟨(10021384/10000000),(11175968/10000000),(14249773/10000000)⟩,⟨(9942500/10000000),(11085435/10000000),(14032956/10000000)⟩,⟨(9930936/10000000),(11072364/10000000),(14001108/10000000)⟩,⟨(9929254/10000000),(11070456/10000000),(13996466/10000000)⟩,⟨(9929010/10000000),(11070179/10000000),(13995791/10000000)⟩,⟨(9928975/10000000),(11070138/10000000),(13995693/10000000)⟩] (.live ⟨⟨13483390304484716679/37472869678750000000,23989479374265283321/58880965337500000000⟩,⟨29978295743/39183244888,23552386135/19591622444⟩,⟨(9928975/10000000),(11070138/10000000),(13995693/10000000)⟩⟩))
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

noncomputable def sheet : RootSheet Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[22]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band14.val.rho (Fifteen.Seed.band14.val.signs[22]'(by decide)).beta (Fifteen.Seed.band14.val.signs[22]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band14.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band470
