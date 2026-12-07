module

public import BerryEsseen.Certificates.FiveToNineCellCerts
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile000
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile001
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile002
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile003
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile004
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile005
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile006
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile007
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile008
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile009
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile010
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile011
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile012
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile013
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile014
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile015
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile016
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile017
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile018
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile019
public import BerryEsseen.Certificates.Data.FiveToNine.N9.ChunkFile020

/-! # Assembled 16-Panel Certificate Chain for `n = 9` (`j:finite:numerical539`) -/

@[expose] public section

namespace BerryEsseen

private theorem n9_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 9 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 9 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n9_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 9 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 9 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n9_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 9 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 9 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n9Spine00113Box : CellBox5To9 :=
  ⟨⟨1294063, 3594816⟩, ⟨273791, 748920⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n9Spine00113Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n9Chunk00119Tree n9Chunk00120Tree
theorem n9Spine00113_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00113Box n9Spine00113Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Chunk00119_ok n9Chunk00120_ok

def n9Spine00114Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n9Spine00114Tree : CellTree5To9 :=
  .split 0 ⟨1294063, 3594816⟩ n9Spine00112Tree n9Spine00113Tree
theorem n9Spine00114_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00114Box n9Spine00114Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00112_ok n9Spine00113_ok

def n9Spine00115Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine00115Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n9Spine00111Tree n9Spine00114Tree
theorem n9Spine00115_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00115Box n9Spine00115Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00111_ok n9Spine00114_ok

def n9Spine00116Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine00116Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n9Spine00106Tree n9Spine00115Tree
theorem n9Spine00116_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00116Box n9Spine00116Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00106_ok n9Spine00115_ok

def n9Spine00117Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine00117Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n9Spine00100Tree n9Spine00116Tree
theorem n9Spine00117_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00117Box n9Spine00117Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00100_ok n9Spine00116_ok

def n9Spine00118Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00118Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine00093Tree n9Spine00117Tree
theorem n9Spine00118_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00118Box n9Spine00118Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00093_ok n9Spine00117_ok

def n9Spine00192Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00192Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine00118Tree n9Spine00191Tree
theorem n9Spine00192_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00192Box n9Spine00192Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00118_ok n9Spine00191_ok

def n9Spine00237Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine00237Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine00192Tree n9Spine00236Tree
theorem n9Spine00237_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00237Box n9Spine00237Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00192_ok n9Spine00236_ok

def n9Spine00354Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine00354Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n9Spine00353Tree n9Chunk00360Tree
theorem n9Spine00354_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00354Box n9Spine00354Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00353_ok n9Chunk00360_ok

def n9Spine00355Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine00355Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n9Chunk00356Tree n9Spine00354Tree
theorem n9Spine00355_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00355Box n9Spine00355Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Chunk00356_ok n9Spine00354_ok

def n9Spine00356Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine00356Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine00351Tree n9Spine00355Tree
theorem n9Spine00356_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00356Box n9Spine00356Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00351_ok n9Spine00355_ok

def n9Spine00361Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine00361Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine00356Tree n9Spine00360Tree
theorem n9Spine00361_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00361Box n9Spine00361Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00356_ok n9Spine00360_ok

def n9Spine00362Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine00362Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine00361Tree n9Chunk00366Tree
theorem n9Spine00362_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00362Box n9Spine00362Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00361_ok n9Chunk00366_ok

def n9Spine00366Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine00366Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine00362Tree n9Spine00365Tree
theorem n9Spine00366_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00366Box n9Spine00366Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00362_ok n9Spine00365_ok

def n9Spine00367Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine00367Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine00337Tree n9Spine00366Tree
theorem n9Spine00367_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00367Box n9Spine00367Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00337_ok n9Spine00366_ok

def n9Spine00368Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine00368Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine00237Tree n9Spine00367Tree
theorem n9Spine00368_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00368Box n9Spine00368Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00237_ok n9Spine00367_ok

def n9Spine00372Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine00372Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine00368Tree n9Spine00371Tree
theorem n9Spine00372_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00372Box n9Spine00372Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00368_ok n9Spine00371_ok

def n9Spine00375Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine00375Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine00372Tree n9Spine00374Tree
theorem n9Spine00375_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00375Box n9Spine00375Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00372_ok n9Spine00374_ok

def n9Spine00376Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine00376Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine00375Tree n9Chunk00378Tree
theorem n9Spine00376_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00376Box n9Spine00376Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00375_ok n9Chunk00378_ok

def n9Spine00380Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine00380Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine00376Tree n9Spine00379Tree
theorem n9Spine00380_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00380Box n9Spine00380Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00376_ok n9Spine00379_ok

def n9Spine00476Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n9Spine00476Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n9Spine00474Tree n9Spine00475Tree
theorem n9Spine00476_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00476Box n9Spine00476Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00474_ok n9Spine00475_ok

def n9Spine00483Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n9Spine00483Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n9Spine00476Tree n9Spine00482Tree
theorem n9Spine00483_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00483Box n9Spine00483Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00476_ok n9Spine00482_ok

def n9Spine00484Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n9Spine00484Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n9Spine00469Tree n9Spine00483Tree
theorem n9Spine00484_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00484Box n9Spine00484Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00469_ok n9Spine00483_ok

def n9Spine00491Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00491Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n9Spine00484Tree n9Spine00490Tree
theorem n9Spine00491_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00491Box n9Spine00491Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00484_ok n9Spine00490_ok

def n9Spine00521Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00521Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n9Spine00491Tree n9Spine00520Tree
theorem n9Spine00521_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00521Box n9Spine00521Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00491_ok n9Spine00520_ok

def n9Spine00522Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00522Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n9Spine00451Tree n9Spine00521Tree
theorem n9Spine00522_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00522Box n9Spine00522Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00451_ok n9Spine00521_ok

def n9Spine00567Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00567Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine00522Tree n9Spine00566Tree
theorem n9Spine00567_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00567Box n9Spine00567Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00522_ok n9Spine00566_ok

def n9Spine00595Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨6671653, 17974080⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩
def n9Spine00595Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩ n9Spine00594Tree n9Chunk00600Tree
theorem n9Spine00595_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00595Box n9Spine00595Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00594_ok n9Chunk00600_ok

def n9Spine00597Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨6671653, 17974080⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n9Spine00597Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n9Spine00595Tree n9Spine00596Tree
theorem n9Spine00597_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00597Box n9Spine00597Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00595_ok n9Spine00596_ok

def n9Spine00602Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n9Spine00602Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n9Spine00597Tree n9Spine00601Tree
theorem n9Spine00602_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00602Box n9Spine00602Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00597_ok n9Spine00601_ok

def n9Spine00610Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00610Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n9Spine00602Tree n9Spine00609Tree
theorem n9Spine00610_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00610Box n9Spine00610Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00602_ok n9Spine00609_ok

def n9Spine00611Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00611Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n9Spine00593Tree n9Spine00610Tree
theorem n9Spine00611_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00611Box n9Spine00611Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00593_ok n9Spine00610_ok

def n9Spine00644Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00644Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n9Spine00611Tree n9Spine00643Tree
theorem n9Spine00644_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00644Box n9Spine00644Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00611_ok n9Spine00643_ok

def n9Spine00708Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00708Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine00644Tree n9Spine00707Tree
theorem n9Spine00708_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00708Box n9Spine00708Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00644_ok n9Spine00707_ok

def n9Spine00709Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00709Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine00567Tree n9Spine00708Tree
theorem n9Spine00709_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00709Box n9Spine00709Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00567_ok n9Spine00708_ok

def n9Spine00715Box : CellBox5To9 :=
  ⟨⟨6671653, 17974080⟩, ⟨3386161, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n9Spine00715Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n9Spine00713Tree n9Spine00714Tree
theorem n9Spine00715_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00715Box n9Spine00715Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00713_ok n9Spine00714_ok

def n9Spine00716Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n9Spine00716Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n9Spine00712Tree n9Spine00715Tree
theorem n9Spine00716_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00716Box n9Spine00716Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00712_ok n9Spine00715_ok

def n9Spine00717Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n9Spine00717Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n9Spine00710Tree n9Spine00716Tree
theorem n9Spine00717_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00717Box n9Spine00717Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00710_ok n9Spine00716_ok

def n9Spine00720Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine00720Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n9Spine00717Tree n9Spine00719Tree
theorem n9Spine00720_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00720Box n9Spine00720Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00717_ok n9Spine00719_ok

def n9Spine00732Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine00732Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n9Spine00720Tree n9Spine00731Tree
theorem n9Spine00732_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00732Box n9Spine00732Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00720_ok n9Spine00731_ok

def n9Spine00768Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine00768Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine00732Tree n9Spine00767Tree
theorem n9Spine00768_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00768Box n9Spine00768Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00732_ok n9Spine00767_ok

def n9Spine00787Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine00787Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine00768Tree n9Spine00786Tree
theorem n9Spine00787_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00787Box n9Spine00787Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00768_ok n9Spine00786_ok

def n9Spine00800Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine00800Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine00787Tree n9Spine00799Tree
theorem n9Spine00800_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00800Box n9Spine00800Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00787_ok n9Spine00799_ok

def n9Spine00801Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine00801Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine00709Tree n9Spine00800Tree
theorem n9Spine00801_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00801Box n9Spine00801Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00709_ok n9Spine00800_ok

def n9Spine00865Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine00865Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n9Spine00835Tree n9Spine00864Tree
theorem n9Spine00865_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00865Box n9Spine00865Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00835_ok n9Spine00864_ok

def n9Spine00925Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00925Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine00865Tree n9Spine00924Tree
theorem n9Spine00925_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00925Box n9Spine00925Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00865_ok n9Spine00924_ok

def n9Spine00953Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n9Spine00953Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n9Chunk00959Tree n9Chunk00960Tree
theorem n9Spine00953_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00953Box n9Spine00953Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Chunk00959_ok n9Chunk00960_ok

def n9Spine00954Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n9Spine00954Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n9Spine00952Tree n9Spine00953Tree
theorem n9Spine00954_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00954Box n9Spine00954Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00952_ok n9Spine00953_ok

def n9Spine00958Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine00958Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n9Spine00954Tree n9Spine00957Tree
theorem n9Spine00958_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00958Box n9Spine00958Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00954_ok n9Spine00957_ok

def n9Spine00966Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine00966Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n9Spine00958Tree n9Spine00965Tree
theorem n9Spine00966_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00966Box n9Spine00966Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine00958_ok n9Spine00965_ok

def n9Spine00967Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00967Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine00948Tree n9Spine00966Tree
theorem n9Spine00967_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00967Box n9Spine00967Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine00948_ok n9Spine00966_ok

def n9Spine00968Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine00968Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine00925Tree n9Spine00967Tree
theorem n9Spine00968_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine00968Box n9Spine00968Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00925_ok n9Spine00967_ok

def n9Spine01005Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine01005Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine00968Tree n9Spine01004Tree
theorem n9Spine01005_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01005Box n9Spine01005Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00968_ok n9Spine01004_ok

def n9Spine01072Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨2290997, 5991360⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩
def n9Spine01072Tree : CellTree5To9 :=
  .split 1 ⟨19, 2048⟩ n9Chunk01079Tree n9Chunk01080Tree
theorem n9Spine01072_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01072Box n9Spine01072Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Chunk01079_ok n9Chunk01080_ok

def n9Spine01074Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨17, 1024⟩, ⟨5, 256⟩⟩
def n9Spine01074Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n9Spine01072Tree n9Spine01073Tree
theorem n9Spine01074_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01074Box n9Spine01074Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01072_ok n9Spine01073_ok

def n9Spine01075Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine01075Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n9Spine01071Tree n9Spine01074Tree
theorem n9Spine01075_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01075Box n9Spine01075Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01071_ok n9Spine01074_ok

def n9Spine01082Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine01082Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n9Spine01075Tree n9Spine01081Tree
theorem n9Spine01082_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01082Box n9Spine01082Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01075_ok n9Spine01081_ok

def n9Spine01083Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine01083Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n9Spine01068Tree n9Spine01082Tree
theorem n9Spine01083_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01083Box n9Spine01083Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01068_ok n9Spine01082_ok

def n9Spine01084Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01084Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine01056Tree n9Spine01083Tree
theorem n9Spine01084_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01084Box n9Spine01084Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01056_ok n9Spine01083_ok

def n9Spine01113Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01113Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine01084Tree n9Spine01112Tree
theorem n9Spine01113_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01113Box n9Spine01113Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01084_ok n9Spine01112_ok

def n9Spine01122Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01122Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine01113Tree n9Spine01121Tree
theorem n9Spine01122_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01122Box n9Spine01122Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01113_ok n9Spine01121_ok

def n9Spine01133Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01133Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine01122Tree n9Spine01132Tree
theorem n9Spine01133_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01133Box n9Spine01133Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01122_ok n9Spine01132_ok

def n9Spine01134Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01134Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01005Tree n9Spine01133Tree
theorem n9Spine01134_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01134Box n9Spine01134Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01005_ok n9Spine01133_ok

def n9Spine01135Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01135Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine00801Tree n9Spine01134Tree
theorem n9Spine01135_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01135Box n9Spine01135Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine00801_ok n9Spine01134_ok

def n9Spine01141Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01141Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine01135Tree n9Spine01140Tree
theorem n9Spine01141_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01141Box n9Spine01141Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01135_ok n9Spine01140_ok

def n9Spine01145Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01145Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine01141Tree n9Spine01144Tree
theorem n9Spine01145_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01145Box n9Spine01145Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01141_ok n9Spine01144_ok

def n9Spine01146Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01146Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine01145Tree n9Chunk01149Tree
theorem n9Spine01146_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01146Box n9Spine01146Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01145_ok n9Chunk01149_ok

def n9Spine01150Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01150Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine01146Tree n9Spine01149Tree
theorem n9Spine01150_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01150Box n9Spine01150Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01146_ok n9Spine01149_ok

def n9Spine01203Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine01203Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n9Spine01194Tree n9Spine01202Tree
theorem n9Spine01203_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01203Box n9Spine01203Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01194_ok n9Spine01202_ok

def n9Spine01210Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n9Spine01210Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n9Spine01203Tree n9Spine01209Tree
theorem n9Spine01210_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01210Box n9Spine01210Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01203_ok n9Spine01209_ok

def n9Spine01211Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine01211Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine01190Tree n9Spine01210Tree
theorem n9Spine01211_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01211Box n9Spine01211Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01190_ok n9Spine01210_ok

def n9Spine01275Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine01275Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine01211Tree n9Spine01274Tree
theorem n9Spine01275_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01275Box n9Spine01275Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01211_ok n9Spine01274_ok

def n9Spine01314Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine01314Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n9Spine01312Tree n9Spine01313Tree
theorem n9Spine01314_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01314Box n9Spine01314Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01312_ok n9Spine01313_ok

def n9Spine01318Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine01318Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n9Spine01314Tree n9Spine01317Tree
theorem n9Spine01318_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01318Box n9Spine01318Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01314_ok n9Spine01317_ok

def n9Spine01319Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n9Spine01319Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine01311Tree n9Spine01318Tree
theorem n9Spine01319_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01319Box n9Spine01319Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01311_ok n9Spine01318_ok

def n9Spine01320Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01320Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine01305Tree n9Spine01319Tree
theorem n9Spine01320_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01320Box n9Spine01320Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01305_ok n9Spine01319_ok

def n9Spine01334Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01334Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine01320Tree n9Spine01333Tree
theorem n9Spine01334_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01334Box n9Spine01334Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01320_ok n9Spine01333_ok

def n9Spine01335Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01335Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01275Tree n9Spine01334Tree
theorem n9Spine01335_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01335Box n9Spine01335Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01275_ok n9Spine01334_ok

def n9Spine01434Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01434Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n9Spine01432Tree n9Spine01433Tree
theorem n9Spine01434_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01434Box n9Spine01434Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01432_ok n9Spine01433_ok

def n9Spine01435Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01435Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n9Spine01431Tree n9Spine01434Tree
theorem n9Spine01435_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01435Box n9Spine01435Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01431_ok n9Spine01434_ok

def n9Spine01439Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01439Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n9Spine01435Tree n9Spine01438Tree
theorem n9Spine01439_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01439Box n9Spine01439Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01435_ok n9Spine01438_ok

def n9Spine01450Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01450Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine01439Tree n9Spine01449Tree
theorem n9Spine01450_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01450Box n9Spine01450Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01439_ok n9Spine01449_ok

def n9Spine01469Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01469Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine01450Tree n9Spine01468Tree
theorem n9Spine01469_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01469Box n9Spine01469Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01450_ok n9Spine01468_ok

def n9Spine01489Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01489Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine01469Tree n9Spine01488Tree
theorem n9Spine01489_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01489Box n9Spine01489Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01469_ok n9Spine01488_ok

def n9Spine01504Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01504Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine01489Tree n9Spine01503Tree
theorem n9Spine01504_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01504Box n9Spine01504Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01489_ok n9Spine01503_ok

def n9Spine01505Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01505Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01427Tree n9Spine01504Tree
theorem n9Spine01505_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01505Box n9Spine01505Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01427_ok n9Spine01504_ok

def n9Spine01506Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01506Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine01335Tree n9Spine01505Tree
theorem n9Spine01506_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01506Box n9Spine01506Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01335_ok n9Spine01505_ok

def n9Spine01516Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01516Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine01506Tree n9Spine01515Tree
theorem n9Spine01516_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01516Box n9Spine01516Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01506_ok n9Spine01515_ok

def n9Spine01522Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01522Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine01516Tree n9Spine01521Tree
theorem n9Spine01522_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01522Box n9Spine01522Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01516_ok n9Spine01521_ok

def n9Spine01524Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01524Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine01522Tree n9Spine01523Tree
theorem n9Spine01524_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01524Box n9Spine01524Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01522_ok n9Spine01523_ok

def n9Spine01528Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01528Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine01524Tree n9Spine01527Tree
theorem n9Spine01528_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01528Box n9Spine01528Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01524_ok n9Spine01527_ok

def n9Spine01553Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n9Spine01553Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n9Chunk01559Tree n9Chunk01560Tree
theorem n9Spine01553_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01553Box n9Spine01553Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Chunk01559_ok n9Chunk01560_ok

def n9Spine01554Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01554Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n9Spine01553Tree n9Chunk01561Tree
theorem n9Spine01554_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01554Box n9Spine01554Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01553_ok n9Chunk01561_ok

def n9Spine01555Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01555Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n9Spine01554Tree n9Chunk01562Tree
theorem n9Spine01555_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01555Box n9Spine01555Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01554_ok n9Chunk01562_ok

def n9Spine01556Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01556Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine01552Tree n9Spine01555Tree
theorem n9Spine01556_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01556Box n9Spine01556Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01552_ok n9Spine01555_ok

def n9Spine01559Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01559Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine01556Tree n9Spine01558Tree
theorem n9Spine01559_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01559Box n9Spine01559Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01556_ok n9Spine01558_ok

def n9Spine01566Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01566Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine01559Tree n9Spine01565Tree
theorem n9Spine01566_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01566Box n9Spine01566Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01559_ok n9Spine01565_ok

def n9Spine01567Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01567Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01549Tree n9Spine01566Tree
theorem n9Spine01567_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01567Box n9Spine01567Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01549_ok n9Spine01566_ok

def n9Spine01652Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01652Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine01567Tree n9Spine01651Tree
theorem n9Spine01652_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01652Box n9Spine01652Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01567_ok n9Spine01651_ok

def n9Spine01670Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01670Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine01652Tree n9Spine01669Tree
theorem n9Spine01670_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01670Box n9Spine01670Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01652_ok n9Spine01669_ok

def n9Spine01674Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01674Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01673Tree n9Chunk01680Tree
theorem n9Spine01674_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01674Box n9Spine01674Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01673_ok n9Chunk01680_ok

def n9Spine01675Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01675Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine01674Tree n9Chunk01681Tree
theorem n9Spine01675_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01675Box n9Spine01675Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01674_ok n9Chunk01681_ok

def n9Spine01676Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01676Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine01670Tree n9Spine01675Tree
theorem n9Spine01676_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01676Box n9Spine01676Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01670_ok n9Spine01675_ok

def n9Spine01682Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01682Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine01676Tree n9Spine01681Tree
theorem n9Spine01682_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01682Box n9Spine01682Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01676_ok n9Spine01681_ok

def n9Spine01686Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01686Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine01682Tree n9Spine01685Tree
theorem n9Spine01686_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01686Box n9Spine01686Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01682_ok n9Spine01685_ok

def n9Spine01790Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n9Spine01790Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n9Chunk01799Tree n9Chunk01800Tree
theorem n9Spine01790_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01790Box n9Spine01790Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Chunk01799_ok n9Chunk01800_ok

def n9Spine01791Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨798035, 1797408⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01791Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n9Spine01789Tree n9Spine01790Tree
theorem n9Spine01791_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01791Box n9Spine01791Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01789_ok n9Spine01790_ok

def n9Spine01795Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n9Spine01795Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n9Spine01791Tree n9Spine01794Tree
theorem n9Spine01795_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01795Box n9Spine01795Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine01791_ok n9Spine01794_ok

def n9Spine01803Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01803Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine01795Tree n9Spine01802Tree
theorem n9Spine01803_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01803Box n9Spine01803Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01795_ok n9Spine01802_ok

def n9Spine01804Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine01804Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine01788Tree n9Spine01803Tree
theorem n9Spine01804_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01804Box n9Spine01804Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01788_ok n9Spine01803_ok

def n9Spine01825Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01825Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine01804Tree n9Spine01824Tree
theorem n9Spine01825_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01825Box n9Spine01825Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01804_ok n9Spine01824_ok

def n9Spine01838Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine01838Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine01825Tree n9Spine01837Tree
theorem n9Spine01838_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01838Box n9Spine01838Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01825_ok n9Spine01837_ok

def n9Spine01839Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01839Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01773Tree n9Spine01838Tree
theorem n9Spine01839_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01839Box n9Spine01839Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01773_ok n9Spine01838_ok

def n9Spine01840Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01840Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine01748Tree n9Spine01839Tree
theorem n9Spine01840_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01840Box n9Spine01840Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01748_ok n9Spine01839_ok

def n9Spine01867Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01867Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine01840Tree n9Spine01866Tree
theorem n9Spine01867_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01867Box n9Spine01867Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01840_ok n9Spine01866_ok

def n9Spine01871Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine01871Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine01867Tree n9Spine01870Tree
theorem n9Spine01871_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01871Box n9Spine01871Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01867_ok n9Spine01870_ok

def n9Spine01877Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01877Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine01871Tree n9Spine01876Tree
theorem n9Spine01877_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01877Box n9Spine01877Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01871_ok n9Spine01876_ok

def n9Spine01881Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine01881Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine01877Tree n9Spine01880Tree
theorem n9Spine01881_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01881Box n9Spine01881Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01877_ok n9Spine01880_ok

def n9Spine01925Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine01925Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n9Spine01912Tree n9Spine01924Tree
theorem n9Spine01925_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01925Box n9Spine01925Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01912_ok n9Spine01924_ok

def n9Spine01970Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine01970Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine01925Tree n9Spine01969Tree
theorem n9Spine01970_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine01970Box n9Spine01970Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine01925_ok n9Spine01969_ok

def n9Spine02036Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine02036Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n9Spine02029Tree n9Spine02035Tree
theorem n9Spine02036_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02036Box n9Spine02036Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02029_ok n9Spine02035_ok

def n9Spine02037Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n9Spine02037Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine02022Tree n9Spine02036Tree
theorem n9Spine02037_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02037Box n9Spine02037Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02022_ok n9Spine02036_ok

def n9Spine02052Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine02052Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n9Spine02037Tree n9Spine02051Tree
theorem n9Spine02052_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02052Box n9Spine02052Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02037_ok n9Spine02051_ok

def n9Spine02059Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n9Spine02059Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine02052Tree n9Spine02058Tree
theorem n9Spine02059_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02059Box n9Spine02059Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02052_ok n9Spine02058_ok

def n9Spine02060Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine02060Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine02007Tree n9Spine02059Tree
theorem n9Spine02060_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02060Box n9Spine02060Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02007_ok n9Spine02059_ok

def n9Spine02061Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine02061Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine01970Tree n9Spine02060Tree
theorem n9Spine02061_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02061Box n9Spine02061Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine01970_ok n9Spine02060_ok

def n9Spine02086Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02086Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine02061Tree n9Spine02085Tree
theorem n9Spine02086_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02086Box n9Spine02086Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02061_ok n9Spine02085_ok

def n9Spine02092Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02092Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine02086Tree n9Spine02091Tree
theorem n9Spine02092_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02092Box n9Spine02092Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02086_ok n9Spine02091_ok

def n9Spine02097Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02097Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine02092Tree n9Spine02096Tree
theorem n9Spine02097_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02097Box n9Spine02097Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02092_ok n9Spine02096_ok

def n9Spine02101Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02101Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine02097Tree n9Spine02100Tree
theorem n9Spine02101_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02101Box n9Spine02101Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02097_ok n9Spine02100_ok

def n9Spine02151Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨4392851, 8987040⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine02151Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n9Chunk02159Tree n9Chunk02160Tree
theorem n9Spine02151_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02151Box n9Spine02151Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Chunk02159_ok n9Chunk02160_ok

def n9Spine02153Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨4392851, 8987040⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine02153Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n9Spine02151Tree n9Spine02152Tree
theorem n9Spine02153_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02153Box n9Spine02153Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02151_ok n9Spine02152_ok

def n9Spine02155Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n9Spine02155Tree : CellTree5To9 :=
  .split 0 ⟨4392851, 8987040⟩ n9Spine02153Tree n9Spine02154Tree
theorem n9Spine02155_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02155Box n9Spine02155Tree = true :=
  n9_split_ax0 rfl rfl rfl rfl rfl n9Spine02153_ok n9Spine02154_ok

def n9Spine02162Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine02162Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n9Spine02155Tree n9Spine02161Tree
theorem n9Spine02162_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02162Box n9Spine02162Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02155_ok n9Spine02161_ok

def n9Spine02168Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine02168Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n9Spine02162Tree n9Spine02167Tree
theorem n9Spine02168_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02168Box n9Spine02168Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02162_ok n9Spine02167_ok

def n9Spine02171Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n9Spine02171Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n9Spine02168Tree n9Spine02170Tree
theorem n9Spine02171_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02171Box n9Spine02171Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02168_ok n9Spine02170_ok

def n9Spine02197Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine02197Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Spine02171Tree n9Spine02196Tree
theorem n9Spine02197_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02197Box n9Spine02197Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02171_ok n9Spine02196_ok

def n9Spine02198Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine02198Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n9Spine02150Tree n9Spine02197Tree
theorem n9Spine02198_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02198Box n9Spine02198Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02150_ok n9Spine02197_ok

def n9Spine02212Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02212Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine02198Tree n9Spine02211Tree
theorem n9Spine02212_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02212Box n9Spine02212Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02198_ok n9Spine02211_ok

def n9Spine02217Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02217Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine02212Tree n9Spine02216Tree
theorem n9Spine02217_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02217Box n9Spine02217Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02212_ok n9Spine02216_ok

def n9Spine02222Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02222Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine02217Tree n9Spine02221Tree
theorem n9Spine02222_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02222Box n9Spine02222Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02217_ok n9Spine02221_ok

def n9Spine02226Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02226Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine02222Tree n9Spine02225Tree
theorem n9Spine02226_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02226Box n9Spine02226Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02222_ok n9Spine02225_ok

def n9Spine02270Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine02270Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n9Chunk02279Tree n9Chunk02280Tree
theorem n9Spine02270_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02270Box n9Spine02270Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Chunk02279_ok n9Chunk02280_ok

def n9Spine02271Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n9Spine02271Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n9Spine02270Tree n9Chunk02281Tree
theorem n9Spine02271_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02271Box n9Spine02271Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02270_ok n9Chunk02281_ok

def n9Spine02272Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02272Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Spine02271Tree n9Chunk02282Tree
theorem n9Spine02272_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02272Box n9Spine02272Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02271_ok n9Chunk02282_ok

def n9Spine02273Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02273Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine02272Tree n9Chunk02283Tree
theorem n9Spine02273_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02273Box n9Spine02273Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02272_ok n9Chunk02283_ok

def n9Spine02274Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02274Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine02269Tree n9Spine02273Tree
theorem n9Spine02274_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02274Box n9Spine02274Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02269_ok n9Spine02273_ok

def n9Spine02383Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02383Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n9Chunk02399Tree n9Chunk02400Tree
theorem n9Spine02383_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02383Box n9Spine02383Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Chunk02399_ok n9Chunk02400_ok

def n9Spine02384Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n9Spine02384Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n9Spine02382Tree n9Spine02383Tree
theorem n9Spine02384_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02384Box n9Spine02384Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02382_ok n9Spine02383_ok

def n9Spine02385Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02385Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n9Spine02384Tree n9Chunk02401Tree
theorem n9Spine02385_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02385Box n9Spine02385Tree = true :=
  n9_split_ax2 rfl rfl rfl rfl rfl n9Spine02384_ok n9Chunk02401_ok

def n9Spine02386Box : CellBox5To9 :=
  ⟨⟨2951443, 4493520⟩, ⟨190757, 280845⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n9Spine02386Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n9Spine02385Tree n9Chunk02402Tree
theorem n9Spine02386_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Spine02386Box n9Spine02386Tree = true :=
  n9_split_ax1 rfl rfl rfl rfl rfl n9Spine02385_ok n9Chunk02402_ok

def n9Panel00Box : CellBox5To9 := n9Spine00054Box
def n9Panel00Tree : CellTree5To9 := n9Spine00054Tree
theorem n9Panel00_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel00Box n9Panel00Tree = true :=
  n9Spine00054_ok

def n9Panel01Box : CellBox5To9 := n9Spine00380Box
def n9Panel01Tree : CellTree5To9 := n9Spine00380Tree
theorem n9Panel01_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel01Box n9Panel01Tree = true :=
  n9Spine00380_ok

def n9Panel02Box : CellBox5To9 := n9Spine01150Box
def n9Panel02Tree : CellTree5To9 := n9Spine01150Tree
theorem n9Panel02_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel02Box n9Panel02Tree = true :=
  n9Spine01150_ok

def n9Panel03Box : CellBox5To9 := n9Spine01528Box
def n9Panel03Tree : CellTree5To9 := n9Spine01528Tree
theorem n9Panel03_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel03Box n9Panel03Tree = true :=
  n9Spine01528_ok

def n9Panel04Box : CellBox5To9 := n9Spine01686Box
def n9Panel04Tree : CellTree5To9 := n9Spine01686Tree
theorem n9Panel04_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel04Box n9Panel04Tree = true :=
  n9Spine01686_ok

def n9Panel05Box : CellBox5To9 := n9Spine01881Box
def n9Panel05Tree : CellTree5To9 := n9Spine01881Tree
theorem n9Panel05_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel05Box n9Panel05Tree = true :=
  n9Spine01881_ok

def n9Panel06Box : CellBox5To9 := n9Spine02101Box
def n9Panel06Tree : CellTree5To9 := n9Spine02101Tree
theorem n9Panel06_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel06Box n9Panel06Tree = true :=
  n9Spine02101_ok

def n9Panel07Box : CellBox5To9 := n9Spine02226Box
def n9Panel07Tree : CellTree5To9 := n9Spine02226Tree
theorem n9Panel07_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel07Box n9Panel07Tree = true :=
  n9Spine02226_ok

def n9Panel08Box : CellBox5To9 := n9Spine02274Box
def n9Panel08Tree : CellTree5To9 := n9Spine02274Tree
theorem n9Panel08_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel08Box n9Panel08Tree = true :=
  n9Spine02274_ok

def n9Panel09Box : CellBox5To9 := n9Spine02304Box
def n9Panel09Tree : CellTree5To9 := n9Spine02304Tree
theorem n9Panel09_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel09Box n9Panel09Tree = true :=
  n9Spine02304_ok

def n9Panel10Box : CellBox5To9 := n9Spine02325Box
def n9Panel10Tree : CellTree5To9 := n9Spine02325Tree
theorem n9Panel10_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel10Box n9Panel10Tree = true :=
  n9Spine02325_ok

def n9Panel11Box : CellBox5To9 := n9Spine02345Box
def n9Panel11Tree : CellTree5To9 := n9Spine02345Tree
theorem n9Panel11_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel11Box n9Panel11Tree = true :=
  n9Spine02345_ok

def n9Panel12Box : CellBox5To9 := n9Spine02360Box
def n9Panel12Tree : CellTree5To9 := n9Spine02360Tree
theorem n9Panel12_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel12Box n9Panel12Tree = true :=
  n9Spine02360_ok

def n9Panel13Box : CellBox5To9 := n9Spine02372Box
def n9Panel13Tree : CellTree5To9 := n9Spine02372Tree
theorem n9Panel13_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel13Box n9Panel13Tree = true :=
  n9Spine02372_ok

def n9Panel14Box : CellBox5To9 := n9Spine02380Box
def n9Panel14Tree : CellTree5To9 := n9Spine02380Tree
theorem n9Panel14_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel14Box n9Panel14Tree = true :=
  n9Spine02380_ok

def n9Panel15Box : CellBox5To9 := n9Spine02386Box
def n9Panel15Tree : CellTree5To9 := n9Spine02386Tree
theorem n9Panel15_ok :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel15Box n9Panel15Tree = true :=
  n9Spine02386_ok

def n9PanelBoxes : List CellBox5To9 :=
  [n9Panel00Box,
   n9Panel01Box,
   n9Panel02Box,
   n9Panel03Box,
   n9Panel04Box,
   n9Panel05Box,
   n9Panel06Box,
   n9Panel07Box,
   n9Panel08Box,
   n9Panel09Box,
   n9Panel10Box,
   n9Panel11Box,
   n9Panel12Box,
   n9Panel13Box,
   n9Panel14Box,
   n9Panel15Box]

theorem n9PanelBoxes_cover_ok :
    checkPanelBoxesCover5To9 ⟨90088, 280845⟩ ⟨190757, 280845⟩ n9PanelBoxes = true := by
  prawitz_kernel_rfl

end BerryEsseen
