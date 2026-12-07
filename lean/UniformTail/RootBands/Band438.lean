module
public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands.Band438
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def ceiling : ℚ := 66563/156250
def cell (i : Fin 14) : MomentCell :=
  ⟨⟨139693/96000,71527/48000⟩, ⟨15637421589/80000000000,36487317041/160000000000⟩, (RationalRange.mk (-986772283/30000000000) (6585790759/7500000000)).fourteenth i⟩

def witness : Fin 14 → RootProjection
  | ⟨0, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(11833157/10000000),(22554682/10000000),(16484349/10000000)⟩] .empty)
  | ⟨1, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12298502/10000000),(23174447/10000000),(17318894/10000000)⟩] .empty)
  | ⟨2, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12444661/10000000),(23236078/10000000),(18245812/10000000)⟩] .empty)
  | ⟨3, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12543555/10000000),(23242038/10000000),(19144703/10000000)⟩] .empty)
  | ⟨4, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12624509/10000000),(23212220/10000000),(20016416/10000000)⟩] .empty)
  | ⟨5, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12692548/10000000),(23150070/10000000),(20852562/10000000)⟩] .empty)
  | ⟨6, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12740059/10000000),(23050622/10000000),(21643014/10000000)⟩,⟨(8939819/10000000),(13640953/10000000),(14237475/10000000)⟩] .empty)
  | ⟨7, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12742033/10000000),(22897419/10000000),(22366940/10000000)⟩,⟨(9236171/10000000),(13365787/10000000),(14837011/10000000)⟩] .empty)
  | ⟨8, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(12810016/10000000),(22730499/10000000),(23061209/10000000)⟩,⟨(9555791/10000000),(13100960/10000000),(15432625/10000000)⟩] .empty)
  | ⟨9, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(13161418/10000000),(22510796/10000000),(23683198/10000000)⟩,⟨(9851276/10000000),(12875095/10000000),(15949759/10000000)⟩] .empty)
  | ⟨10, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .defect [⟨(13489363/10000000),(22254538/10000000),(24246333/10000000)⟩,⟨(10153351/10000000),(12636120/10000000),(16438804/10000000)⟩,⟨(9588726/10000000),(11981743/10000000),(14967979/10000000)⟩] .empty)
  | ⟨11, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .live [⟨(13771652/10000000),(21950498/10000000),(24737295/10000000)⟩,⟨(10286264/10000000),(12382349/10000000),(16552001/10000000)⟩,⟨(9604484/10000000),(11691913/10000000),(14849073/10000000)⟩,⟨(9511868/10000000),(11575717/10000000),(14597830/10000000)⟩,⟨(9499938/10000000),(11559863/10000000),(14564635/10000000)⟩,⟨(9498411/10000000),(11557806/10000000),(14560361/10000000)⟩,⟨(9498215/10000000),(11557542/10000000),(14559814/10000000)⟩,⟨(9498190/10000000),(11557508/10000000),(14559744/10000000)⟩] (.live ⟨⟨19445629551490204973/51505374586250000000,32059745034759795027/79278394617500000000⟩,⟨41204299669/52304540048,31711357847/26152270024⟩,⟨(9498190/10000000),(11557508/10000000),(14559744/10000000)⟩⟩))
  | ⟨12, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .live [⟨(14062462/10000000),(21638008/10000000),(25190998/10000000)⟩,⟨(10150471/10000000),(12122710/10000000),(16103222/10000000)⟩,⟨(9493865/10000000),(11352938/10000000),(14432995/10000000)⟩,⟨(9400523/10000000),(11243005/10000000),(14177048/10000000)⟩,⟨(9388001/10000000),(11227386/10000000),(14141815/10000000)⟩,⟨(9386333/10000000),(11225276/10000000),(14137095/10000000)⟩,⟨(9386111/10000000),(11224994/10000000),(14136466/10000000)⟩,⟨(9386081/10000000),(11224956/10000000),(14136382/10000000)⟩] (.live ⟨⟨56569455974470614919/152748691078750000000,96179235104279385081/236055335492500000000⟩,⟨122198952863/156913620144,94422134197/78456810072⟩,⟨(9386081/10000000),(11224956/10000000),(14136382/10000000)⟩⟩))
  | ⟨13, _⟩ => (RootProjection.mk (103451/50000) (14681/5000) .live [⟨(14286844/10000000),(21270299/10000000),(25560951/10000000)⟩,⟨(9739884/10000000),(11794074/10000000),(15168157/10000000)⟩,⟨(9312510/10000000),(10972328/10000000),(13826084/10000000)⟩,⟨(9251051/10000000),(10895834/10000000),(13645967/10000000)⟩,⟨(9242639/10000000),(10885574/10000000),(13621330/10000000)⟩,⟨(9241495/10000000),(10884176/10000000),(13617975/10000000)⟩,⟨(9241340/10000000),(10883986/10000000),(13617519/10000000)⟩,⟨(9241319/10000000),(10883960/10000000),(13617457/10000000)⟩] (.live ⟨⟨54894753074470614919/151073988178750000000,96179235104279385081/234368660232500000000⟩,⟨120859190543/156913620144,93747464093/78456810072⟩,⟨(9241319/10000000),(10883960/10000000),(13617457/10000000)⟩⟩))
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

noncomputable def sheet : RootSheet Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[22]'(by decide)) := by
  intro i
  refine ⟨witness i, ?_⟩
  have axes : rootCell Fifteen.Seed.band13.val.rho (Fifteen.Seed.band13.val.signs[22]'(by decide)).beta (Fifteen.Seed.band13.val.signs[22]'(by decide)).gamma i = cell i := by rfl
  have price : manuscriptCeiling Fifteen.Seed.band13.val.rho.lo = ceiling := by decide +kernel
  rw [axes, price]
  exact checked i

end Sharp.UniformTail.RootBands.Band438
