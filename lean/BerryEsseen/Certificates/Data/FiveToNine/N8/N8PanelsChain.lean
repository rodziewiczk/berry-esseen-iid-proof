module

public import BerryEsseen.Certificates.FiveToNineCellCerts
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile000
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile001
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile002
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile003
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile004
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile005
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile006
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile007
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile008
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile009
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile010
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile011
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile012
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile013
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile014
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile015
public import BerryEsseen.Certificates.Data.FiveToNine.N8.ChunkFile016

/-! # Assembled 16-Panel Certificate Chain for `n = 8` (`j:finite:numerical539`) -/

@[expose] public section

namespace BerryEsseen

private theorem n8_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 8 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 8 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n8_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 8 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 8 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n8_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 8 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 8 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n8Spine00114Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n8Spine00114Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n8Chunk00119Tree n8Chunk00120Tree
theorem n8Spine00114_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00114Box n8Spine00114Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Chunk00119_ok n8Chunk00120_ok

def n8Spine00115Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n8Spine00115Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n8Spine00114Tree n8Chunk00121Tree
theorem n8Spine00115_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00115Box n8Spine00115Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00114_ok n8Chunk00121_ok

def n8Spine00116Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n8Spine00116Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n8Chunk00118Tree n8Spine00115Tree
theorem n8Spine00116_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00116Box n8Spine00116Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Chunk00118_ok n8Spine00115_ok

def n8Spine00117Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n8Spine00117Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n8Spine00113Tree n8Spine00116Tree
theorem n8Spine00117_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00117Box n8Spine00117Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00113_ok n8Spine00116_ok

def n8Spine00121Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n8Spine00121Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n8Spine00117Tree n8Spine00120Tree
theorem n8Spine00121_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00121Box n8Spine00121Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00117_ok n8Spine00120_ok

def n8Spine00122Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine00122Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n8Spine00121Tree n8Chunk00126Tree
theorem n8Spine00122_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00122Box n8Spine00122Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00121_ok n8Chunk00126_ok

def n8Spine00127Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine00127Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine00122Tree n8Spine00126Tree
theorem n8Spine00127_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00127Box n8Spine00127Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00122_ok n8Spine00126_ok

def n8Spine00128Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00128Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine00108Tree n8Spine00127Tree
theorem n8Spine00128_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00128Box n8Spine00128Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00108_ok n8Spine00127_ok

def n8Spine00129Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00129Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Spine00085Tree n8Spine00128Tree
theorem n8Spine00129_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00129Box n8Spine00129Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00085_ok n8Spine00128_ok

def n8Spine00137Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine00137Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine00129Tree n8Spine00136Tree
theorem n8Spine00137_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00137Box n8Spine00137Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00129_ok n8Spine00136_ok

def n8Spine00143Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine00143Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine00137Tree n8Spine00142Tree
theorem n8Spine00143_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00143Box n8Spine00143Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00137_ok n8Spine00142_ok

def n8Spine00144Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine00144Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine00143Tree n8Chunk00146Tree
theorem n8Spine00144_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00144Box n8Spine00144Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00143_ok n8Chunk00146_ok

def n8Spine00148Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine00148Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine00144Tree n8Spine00147Tree
theorem n8Spine00148_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00148Box n8Spine00148Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00144_ok n8Spine00147_ok

def n8Spine00259Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n8Spine00259Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n8Spine00235Tree n8Spine00258Tree
theorem n8Spine00259_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00259Box n8Spine00259Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00235_ok n8Spine00258_ok

def n8Spine00295Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine00295Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n8Spine00259Tree n8Spine00294Tree
theorem n8Spine00295_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00295Box n8Spine00295Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00259_ok n8Spine00294_ok

def n8Spine00296Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00296Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine00210Tree n8Spine00295Tree
theorem n8Spine00296_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00296Box n8Spine00296Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00210_ok n8Spine00295_ok

def n8Spine00354Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine00354Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n8Spine00353Tree n8Chunk00360Tree
theorem n8Spine00354_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00354Box n8Spine00354Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00353_ok n8Chunk00360_ok

def n8Spine00360Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine00360Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n8Spine00354Tree n8Spine00359Tree
theorem n8Spine00360_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00360Box n8Spine00360Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00354_ok n8Spine00359_ok

def n8Spine00361Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00361Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n8Spine00352Tree n8Spine00360Tree
theorem n8Spine00361_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00361Box n8Spine00361Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00352_ok n8Spine00360_ok

def n8Spine00362Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00362Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine00344Tree n8Spine00361Tree
theorem n8Spine00362_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00362Box n8Spine00362Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00344_ok n8Spine00361_ok

def n8Spine00417Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00417Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine00362Tree n8Spine00416Tree
theorem n8Spine00417_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00417Box n8Spine00417Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00362_ok n8Spine00416_ok

def n8Spine00418Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00418Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Spine00296Tree n8Spine00417Tree
theorem n8Spine00418_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00418Box n8Spine00418Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00296_ok n8Spine00417_ok

def n8Spine00433Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine00433Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine00418Tree n8Spine00432Tree
theorem n8Spine00433_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00433Box n8Spine00433Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00418_ok n8Spine00432_ok

def n8Spine00442Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine00442Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine00433Tree n8Spine00441Tree
theorem n8Spine00442_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00442Box n8Spine00442Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00433_ok n8Spine00441_ok

def n8Spine00443Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine00443Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine00442Tree n8Chunk00446Tree
theorem n8Spine00443_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00443Box n8Spine00443Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00442_ok n8Chunk00446_ok

def n8Spine00447Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine00447Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine00443Tree n8Spine00446Tree
theorem n8Spine00447_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00447Box n8Spine00447Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00443_ok n8Spine00446_ok

def n8Spine00474Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00474Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n8Spine00473Tree n8Chunk00480Tree
theorem n8Spine00474_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00474Box n8Spine00474Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00473_ok n8Chunk00480_ok

def n8Spine00475Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00475Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n8Spine00470Tree n8Spine00474Tree
theorem n8Spine00475_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00475Box n8Spine00475Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00470_ok n8Spine00474_ok

def n8Spine00498Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00498Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n8Spine00475Tree n8Spine00497Tree
theorem n8Spine00498_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00498Box n8Spine00498Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00475_ok n8Spine00497_ok

def n8Spine00502Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine00502Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n8Spine00498Tree n8Spine00501Tree
theorem n8Spine00502_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00502Box n8Spine00502Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00498_ok n8Spine00501_ok

def n8Spine00514Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine00514Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n8Spine00502Tree n8Spine00513Tree
theorem n8Spine00514_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00514Box n8Spine00514Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00502_ok n8Spine00513_ok

def n8Spine00515Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine00515Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n8Spine00466Tree n8Spine00514Tree
theorem n8Spine00515_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00515Box n8Spine00515Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00466_ok n8Spine00514_ok

def n8Spine00542Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00542Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n8Spine00515Tree n8Spine00541Tree
theorem n8Spine00542_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00542Box n8Spine00542Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00515_ok n8Spine00541_ok

def n8Spine00592Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n8Spine00592Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n8Chunk00599Tree n8Chunk00600Tree
theorem n8Spine00592_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00592Box n8Spine00592Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Chunk00599_ok n8Chunk00600_ok

def n8Spine00593Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n8Spine00593Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n8Spine00591Tree n8Spine00592Tree
theorem n8Spine00593_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00593Box n8Spine00593Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00591_ok n8Spine00592_ok

def n8Spine00597Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine00597Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n8Spine00593Tree n8Spine00596Tree
theorem n8Spine00597_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00597Box n8Spine00597Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00593_ok n8Spine00596_ok

def n8Spine00605Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine00605Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n8Spine00597Tree n8Spine00604Tree
theorem n8Spine00605_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00605Box n8Spine00605Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00597_ok n8Spine00604_ok

def n8Spine00606Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine00606Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n8Spine00590Tree n8Spine00605Tree
theorem n8Spine00606_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00606Box n8Spine00606Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00590_ok n8Spine00605_ok

def n8Spine00607Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00607Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n8Spine00575Tree n8Spine00606Tree
theorem n8Spine00607_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00607Box n8Spine00607Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00575_ok n8Spine00606_ok

def n8Spine00608Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00608Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n8Spine00542Tree n8Spine00607Tree
theorem n8Spine00608_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00608Box n8Spine00608Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00542_ok n8Spine00607_ok

def n8Spine00677Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00677Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine00608Tree n8Spine00676Tree
theorem n8Spine00677_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00677Box n8Spine00677Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00608_ok n8Spine00676_ok

def n8Spine00715Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00715Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n8Spine00713Tree n8Spine00714Tree
theorem n8Spine00715_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00715Box n8Spine00715Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00713_ok n8Spine00714_ok

def n8Spine00719Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine00719Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n8Spine00715Tree n8Spine00718Tree
theorem n8Spine00719_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00719Box n8Spine00719Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00715_ok n8Spine00718_ok

def n8Spine00727Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine00727Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n8Spine00719Tree n8Spine00726Tree
theorem n8Spine00727_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00727Box n8Spine00727Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00719_ok n8Spine00726_ok

def n8Spine00743Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00743Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n8Spine00727Tree n8Spine00742Tree
theorem n8Spine00743_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00743Box n8Spine00743Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00727_ok n8Spine00742_ok

def n8Spine00744Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00744Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n8Spine00712Tree n8Spine00743Tree
theorem n8Spine00744_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00744Box n8Spine00744Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00712_ok n8Spine00743_ok

def n8Spine00778Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine00778Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine00744Tree n8Spine00777Tree
theorem n8Spine00778_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00778Box n8Spine00778Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00744_ok n8Spine00777_ok

def n8Spine00855Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine00855Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n8Spine00833Tree n8Spine00854Tree
theorem n8Spine00855_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00855Box n8Spine00855Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00833_ok n8Spine00854_ok

def n8Spine00878Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine00878Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine00855Tree n8Spine00877Tree
theorem n8Spine00878_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00878Box n8Spine00878Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00855_ok n8Spine00877_ok

def n8Spine00879Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00879Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine00778Tree n8Spine00878Tree
theorem n8Spine00879_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00879Box n8Spine00879Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00778_ok n8Spine00878_ok

def n8Spine00880Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine00880Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Spine00677Tree n8Spine00879Tree
theorem n8Spine00880_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00880Box n8Spine00880Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00677_ok n8Spine00879_ok

def n8Spine00907Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine00907Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine00880Tree n8Spine00906Tree
theorem n8Spine00907_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00907Box n8Spine00907Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00880_ok n8Spine00906_ok

def n8Spine00916Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine00916Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine00907Tree n8Spine00915Tree
theorem n8Spine00916_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00916Box n8Spine00916Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00907_ok n8Spine00915_ok

def n8Spine00918Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine00918Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine00916Tree n8Spine00917Tree
theorem n8Spine00918_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00918Box n8Spine00918Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00916_ok n8Spine00917_ok

def n8Spine00922Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine00922Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine00918Tree n8Spine00921Tree
theorem n8Spine00922_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00922Box n8Spine00922Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00918_ok n8Spine00921_ok

def n8Spine00955Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨15054679, 35948160⟩, ⟨0, 1⟩, ⟨1, 2048⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n8Spine00955Tree : CellTree5To9 :=
  .split 2 ⟨1, 2048⟩ n8Spine00953Tree n8Spine00954Tree
theorem n8Spine00955_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00955Box n8Spine00955Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00953_ok n8Spine00954_ok

def n8Spine00959Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨15054679, 35948160⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n8Spine00959Tree : CellTree5To9 :=
  .split 1 ⟨1, 2048⟩ n8Spine00955Tree n8Spine00958Tree
theorem n8Spine00959_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00959Box n8Spine00959Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00955_ok n8Spine00958_ok

def n8Spine00967Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n8Spine00967Tree : CellTree5To9 :=
  .split 0 ⟨15054679, 35948160⟩ n8Spine00959Tree n8Spine00966Tree
theorem n8Spine00967_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00967Box n8Spine00967Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00959_ok n8Spine00966_ok

def n8Spine00970Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00970Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n8Spine00967Tree n8Spine00969Tree
theorem n8Spine00970_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00970Box n8Spine00970Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00967_ok n8Spine00969_ok

def n8Spine00982Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00982Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n8Spine00970Tree n8Spine00981Tree
theorem n8Spine00982_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00982Box n8Spine00982Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00970_ok n8Spine00981_ok

def n8Spine00983Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n8Spine00983Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n8Spine00952Tree n8Spine00982Tree
theorem n8Spine00983_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00983Box n8Spine00983Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine00952_ok n8Spine00982_ok

def n8Spine00987Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine00987Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n8Spine00983Tree n8Spine00986Tree
theorem n8Spine00987_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine00987Box n8Spine00987Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine00983_ok n8Spine00986_ok

def n8Spine01004Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine01004Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n8Spine00987Tree n8Spine01003Tree
theorem n8Spine01004_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01004Box n8Spine01004Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine00987_ok n8Spine01003_ok

def n8Spine01053Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n8Spine01053Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n8Spine01004Tree n8Spine01052Tree
theorem n8Spine01053_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01053Box n8Spine01053Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine01004_ok n8Spine01052_ok

def n8Spine01072Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n8Spine01072Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n8Chunk01079Tree n8Chunk01080Tree
theorem n8Spine01072_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01072Box n8Spine01072Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Chunk01079_ok n8Chunk01080_ok

def n8Spine01073Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n8Spine01073Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩ n8Spine01072Tree n8Chunk01081Tree
theorem n8Spine01073_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01073Box n8Spine01073Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine01072_ok n8Chunk01081_ok

def n8Spine01074Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine01074Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n8Spine01073Tree n8Chunk01082Tree
theorem n8Spine01074_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01074Box n8Spine01074Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01073_ok n8Chunk01082_ok

def n8Spine01075Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine01075Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n8Spine01071Tree n8Spine01074Tree
theorem n8Spine01075_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01075Box n8Spine01075Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01071_ok n8Spine01074_ok

def n8Spine01076Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine01076Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n8Spine01066Tree n8Spine01075Tree
theorem n8Spine01076_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01076Box n8Spine01076Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine01066_ok n8Spine01075_ok

def n8Spine01077Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine01077Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n8Spine01053Tree n8Spine01076Tree
theorem n8Spine01077_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01077Box n8Spine01077Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01053_ok n8Spine01076_ok

def n8Spine01143Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine01143Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n8Spine01077Tree n8Spine01142Tree
theorem n8Spine01143_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01143Box n8Spine01143Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01077_ok n8Spine01142_ok

def n8Spine01192Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n8Spine01192Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n8Chunk01199Tree n8Spine01191Tree
theorem n8Spine01192_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01192Box n8Spine01192Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Chunk01199_ok n8Spine01191_ok

def n8Spine01193Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n8Spine01193Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n8Chunk01198Tree n8Spine01192Tree
theorem n8Spine01193_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01193Box n8Spine01193Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Chunk01198_ok n8Spine01192_ok

def n8Spine01197Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n8Spine01197Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n8Spine01193Tree n8Spine01196Tree
theorem n8Spine01197_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01197Box n8Spine01197Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01193_ok n8Spine01196_ok

def n8Spine01203Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n8Spine01203Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n8Spine01197Tree n8Spine01202Tree
theorem n8Spine01203_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01203Box n8Spine01203Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine01197_ok n8Spine01202_ok

def n8Spine01204Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n8Spine01204Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n8Spine01190Tree n8Spine01203Tree
theorem n8Spine01204_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01204Box n8Spine01204Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01190_ok n8Spine01203_ok

def n8Spine01205Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine01205Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n8Spine01183Tree n8Spine01204Tree
theorem n8Spine01205_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01205Box n8Spine01205Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01183_ok n8Spine01204_ok

def n8Spine01206Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01206Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine01143Tree n8Spine01205Tree
theorem n8Spine01206_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01206Box n8Spine01206Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01143_ok n8Spine01205_ok

def n8Spine01312Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n8Spine01312Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n8Chunk01319Tree n8Chunk01320Tree
theorem n8Spine01312_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01312Box n8Spine01312Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Chunk01319_ok n8Chunk01320_ok

def n8Spine01314Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n8Spine01314Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n8Spine01312Tree n8Spine01313Tree
theorem n8Spine01314_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01314Box n8Spine01314Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01312_ok n8Spine01313_ok

def n8Spine01318Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n8Spine01318Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n8Spine01314Tree n8Spine01317Tree
theorem n8Spine01318_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01318Box n8Spine01318Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine01314_ok n8Spine01317_ok

def n8Spine01319Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n8Spine01319Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n8Spine01311Tree n8Spine01318Tree
theorem n8Spine01319_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01319Box n8Spine01319Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01311_ok n8Spine01318_ok

def n8Spine01341Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n8Spine01341Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n8Spine01319Tree n8Spine01340Tree
theorem n8Spine01341_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01341Box n8Spine01341Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01319_ok n8Spine01340_ok

def n8Spine01369Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine01369Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n8Spine01341Tree n8Spine01368Tree
theorem n8Spine01369_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01369Box n8Spine01369Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01341_ok n8Spine01368_ok

def n8Spine01395Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine01395Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine01369Tree n8Spine01394Tree
theorem n8Spine01395_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01395Box n8Spine01395Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01369_ok n8Spine01394_ok

def n8Spine01396Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01396Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine01295Tree n8Spine01395Tree
theorem n8Spine01396_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01396Box n8Spine01396Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01295_ok n8Spine01395_ok

def n8Spine01397Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01397Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Spine01206Tree n8Spine01396Tree
theorem n8Spine01397_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01397Box n8Spine01397Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01206_ok n8Spine01396_ok

def n8Spine01422Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01422Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine01397Tree n8Spine01421Tree
theorem n8Spine01422_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01422Box n8Spine01422Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01397_ok n8Spine01421_ok

def n8Spine01431Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01431Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine01422Tree n8Spine01430Tree
theorem n8Spine01431_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01431Box n8Spine01431Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01422_ok n8Spine01430_ok

def n8Spine01433Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n8Spine01433Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine01432Tree n8Chunk01440Tree
theorem n8Spine01433_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01433Box n8Spine01433Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01432_ok n8Chunk01440_ok

def n8Spine01434Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨5, 16⟩⟩
def n8Spine01434Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Chunk01437Tree n8Spine01433Tree
theorem n8Spine01434_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01434Box n8Spine01434Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Chunk01437_ok n8Spine01433_ok

def n8Spine01435Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n8Spine01435Tree : CellTree5To9 :=
  .split 2 ⟨5, 16⟩ n8Spine01434Tree n8Chunk01441Tree
theorem n8Spine01435_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01435Box n8Spine01435Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01434_ok n8Chunk01441_ok

def n8Spine01438Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n8Spine01438Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine01435Tree n8Spine01437Tree
theorem n8Spine01438_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01438Box n8Spine01438Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01435_ok n8Spine01437_ok

def n8Spine01439Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01439Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine01431Tree n8Spine01438Tree
theorem n8Spine01439_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01439Box n8Spine01439Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01431_ok n8Spine01438_ok

def n8Spine01443Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01443Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine01439Tree n8Spine01442Tree
theorem n8Spine01443_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01443Box n8Spine01443Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01439_ok n8Spine01442_ok

def n8Spine01552Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine01552Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n8Spine01550Tree n8Spine01551Tree
theorem n8Spine01552_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01552Box n8Spine01552Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01550_ok n8Spine01551_ok

def n8Spine01553Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine01553Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n8Spine01549Tree n8Spine01552Tree
theorem n8Spine01553_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01553Box n8Spine01553Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01549_ok n8Spine01552_ok

def n8Spine01557Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n8Spine01557Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n8Spine01553Tree n8Spine01556Tree
theorem n8Spine01557_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01557Box n8Spine01557Tree = true :=
  n8_split_ax0 rfl rfl rfl rfl rfl n8Spine01553_ok n8Spine01556_ok

def n8Spine01558Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine01558Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n8Spine01546Tree n8Spine01557Tree
theorem n8Spine01558_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01558Box n8Spine01558Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01546_ok n8Spine01557_ok

def n8Spine01571Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine01571Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n8Spine01558Tree n8Spine01570Tree
theorem n8Spine01571_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01571Box n8Spine01571Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01558_ok n8Spine01570_ok

def n8Spine01579Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n8Spine01579Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n8Spine01571Tree n8Spine01578Tree
theorem n8Spine01579_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01579Box n8Spine01579Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01571_ok n8Spine01578_ok

def n8Spine01634Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01634Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine01579Tree n8Spine01633Tree
theorem n8Spine01634_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01634Box n8Spine01634Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01579_ok n8Spine01633_ok

def n8Spine01635Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01635Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Spine01535Tree n8Spine01634Tree
theorem n8Spine01635_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01635Box n8Spine01635Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01535_ok n8Spine01634_ok

def n8Spine01653Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01653Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine01635Tree n8Spine01652Tree
theorem n8Spine01653_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01653Box n8Spine01653Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01635_ok n8Spine01652_ok

def n8Spine01660Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01660Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine01653Tree n8Spine01659Tree
theorem n8Spine01660_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01660Box n8Spine01660Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01653_ok n8Spine01659_ok

def n8Spine01668Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01668Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine01660Tree n8Spine01667Tree
theorem n8Spine01668_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01668Box n8Spine01668Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01660_ok n8Spine01667_ok

def n8Spine01673Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01673Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine01668Tree n8Spine01672Tree
theorem n8Spine01673_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01673Box n8Spine01673Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01668_ok n8Spine01672_ok

def n8Spine01791Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n8Spine01791Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n8Chunk01799Tree n8Spine01790Tree
theorem n8Spine01791_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01791Box n8Spine01791Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Chunk01799_ok n8Spine01790_ok

def n8Spine01793Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n8Spine01793Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n8Spine01791Tree n8Spine01792Tree
theorem n8Spine01793_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01793Box n8Spine01793Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01791_ok n8Spine01792_ok

def n8Spine01794Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01794Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n8Spine01789Tree n8Spine01793Tree
theorem n8Spine01794_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01794Box n8Spine01794Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01789_ok n8Spine01793_ok

def n8Spine01806Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n8Spine01806Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n8Spine01794Tree n8Spine01805Tree
theorem n8Spine01806_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01806Box n8Spine01806Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01794_ok n8Spine01805_ok

def n8Spine01816Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01816Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine01806Tree n8Spine01815Tree
theorem n8Spine01816_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01816Box n8Spine01816Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01806_ok n8Spine01815_ok

def n8Spine01822Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01822Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n8Spine01816Tree n8Spine01821Tree
theorem n8Spine01822_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01822Box n8Spine01822Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01816_ok n8Spine01821_ok

def n8Spine01828Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01828Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine01822Tree n8Spine01827Tree
theorem n8Spine01828_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01828Box n8Spine01828Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01822_ok n8Spine01827_ok

def n8Spine01835Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01835Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine01828Tree n8Spine01834Tree
theorem n8Spine01835_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01835Box n8Spine01835Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01828_ok n8Spine01834_ok

def n8Spine01907Box : CellBox5To9 :=
  ⟨⟨1224049, 2246760⟩, ⟨849589, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n8Spine01907Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n8Chunk01919Tree n8Chunk01920Tree
theorem n8Spine01907_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01907Box n8Spine01907Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Chunk01919_ok n8Chunk01920_ok

def n8Spine01908Box : CellBox5To9 :=
  ⟨⟨1224049, 2246760⟩, ⟨849589, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n8Spine01908Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n8Spine01906Tree n8Spine01907Tree
theorem n8Spine01908_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01908Box n8Spine01908Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01906_ok n8Spine01907_ok

def n8Spine01909Box : CellBox5To9 :=
  ⟨⟨1224049, 2246760⟩, ⟨849589, 1497840⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01909Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n8Spine01908Tree n8Chunk01921Tree
theorem n8Spine01909_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01909Box n8Spine01909Tree = true :=
  n8_split_ax2 rfl rfl rfl rfl rfl n8Spine01908_ok n8Chunk01921_ok

def n8Spine01910Box : CellBox5To9 :=
  ⟨⟨1224049, 2246760⟩, ⟨849589, 1497840⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n8Spine01910Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n8Spine01903Tree n8Spine01909Tree
theorem n8Spine01910_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Spine01910Box n8Spine01910Tree = true :=
  n8_split_ax1 rfl rfl rfl rfl rfl n8Spine01903_ok n8Spine01909_ok

def n8Panel00Box : CellBox5To9 := n8Spine00068Box
def n8Panel00Tree : CellTree5To9 := n8Spine00068Tree
theorem n8Panel00_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel00Box n8Panel00Tree = true :=
  n8Spine00068_ok

def n8Panel01Box : CellBox5To9 := n8Spine00148Box
def n8Panel01Tree : CellTree5To9 := n8Spine00148Tree
theorem n8Panel01_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel01Box n8Panel01Tree = true :=
  n8Spine00148_ok

def n8Panel02Box : CellBox5To9 := n8Spine00447Box
def n8Panel02Tree : CellTree5To9 := n8Spine00447Tree
theorem n8Panel02_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel02Box n8Panel02Tree = true :=
  n8Spine00447_ok

def n8Panel03Box : CellBox5To9 := n8Spine00922Box
def n8Panel03Tree : CellTree5To9 := n8Spine00922Tree
theorem n8Panel03_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel03Box n8Panel03Tree = true :=
  n8Spine00922_ok

def n8Panel04Box : CellBox5To9 := n8Spine01443Box
def n8Panel04Tree : CellTree5To9 := n8Spine01443Tree
theorem n8Panel04_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel04Box n8Panel04Tree = true :=
  n8Spine01443_ok

def n8Panel05Box : CellBox5To9 := n8Spine01673Box
def n8Panel05Tree : CellTree5To9 := n8Spine01673Tree
theorem n8Panel05_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel05Box n8Panel05Tree = true :=
  n8Spine01673_ok

def n8Panel06Box : CellBox5To9 := n8Spine01742Box
def n8Panel06Tree : CellTree5To9 := n8Spine01742Tree
theorem n8Panel06_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel06Box n8Panel06Tree = true :=
  n8Spine01742_ok

def n8Panel07Box : CellBox5To9 := n8Spine01788Box
def n8Panel07Tree : CellTree5To9 := n8Spine01788Tree
theorem n8Panel07_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel07Box n8Panel07Tree = true :=
  n8Spine01788_ok

def n8Panel08Box : CellBox5To9 := n8Spine01835Box
def n8Panel08Tree : CellTree5To9 := n8Spine01835Tree
theorem n8Panel08_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel08Box n8Panel08Tree = true :=
  n8Spine01835_ok

def n8Panel09Box : CellBox5To9 := n8Spine01878Box
def n8Panel09Tree : CellTree5To9 := n8Spine01878Tree
theorem n8Panel09_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel09Box n8Panel09Tree = true :=
  n8Spine01878_ok

def n8Panel10Box : CellBox5To9 := n8Spine01910Box
def n8Panel10Tree : CellTree5To9 := n8Spine01910Tree
theorem n8Panel10_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel10Box n8Panel10Tree = true :=
  n8Spine01910_ok

def n8Panel11Box : CellBox5To9 := n8Spine01930Box
def n8Panel11Tree : CellTree5To9 := n8Spine01930Tree
theorem n8Panel11_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel11Box n8Panel11Tree = true :=
  n8Spine01930_ok

def n8Panel12Box : CellBox5To9 := n8Spine01943Box
def n8Panel12Tree : CellTree5To9 := n8Spine01943Tree
theorem n8Panel12_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel12Box n8Panel12Tree = true :=
  n8Spine01943_ok

def n8Panel13Box : CellBox5To9 := n8Spine01953Box
def n8Panel13Tree : CellTree5To9 := n8Spine01953Tree
theorem n8Panel13_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel13Box n8Panel13Tree = true :=
  n8Spine01953_ok

def n8Panel14Box : CellBox5To9 := n8Spine01962Box
def n8Panel14Tree : CellTree5To9 := n8Spine01962Tree
theorem n8Panel14_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel14Box n8Panel14Tree = true :=
  n8Spine01962_ok

def n8Panel15Box : CellBox5To9 := n8Spine01969Box
def n8Panel15Tree : CellTree5To9 := n8Spine01969Tree
theorem n8Panel15_ok :
    checkCellTree5To9 8 none ⟨237, 200⟩ 12 n8Panel15Box n8Panel15Tree = true :=
  n8Spine01969_ok

def n8PanelBoxes : List CellBox5To9 :=
  [n8Panel00Box,
   n8Panel01Box,
   n8Panel02Box,
   n8Panel03Box,
   n8Panel04Box,
   n8Panel05Box,
   n8Panel06Box,
   n8Panel07Box,
   n8Panel08Box,
   n8Panel09Box,
   n8Panel10Box,
   n8Panel11Box,
   n8Panel12Box,
   n8Panel13Box,
   n8Panel14Box,
   n8Panel15Box]

theorem n8PanelBoxes_cover_ok :
    checkPanelBoxesCover5To9 ⟨90088, 280845⟩ ⟨190757, 280845⟩ n8PanelBoxes = true := by
  prawitz_kernel_rfl

end BerryEsseen
