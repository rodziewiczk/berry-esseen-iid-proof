module

public import BerryEsseen.Certificates.FiveToNineCellCerts
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile000
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile001
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile002
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile003
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile004
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile005
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile006
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile007
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile008
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile009
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile010
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile011
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile012
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile013
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile014
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile015
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile016
public import BerryEsseen.Certificates.Data.FiveToNine.N7.ChunkFile017

/-! # Assembled 16-Panel Certificate Chain for `n = 7` (`j:finite:numerical539`) -/

@[expose] public section

namespace BerryEsseen

private theorem n7_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 7 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 7 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n7_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 7 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 7 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n7_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 7 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 7 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n7Spine00116Box : CellBox5To9 :=
  ⟨⟨198899, 599136⟩, ⟨1542077, 4493520⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n7Spine00116Tree : CellTree5To9 :=
  .split 0 ⟨6067639, 17974080⟩ n7Chunk00119Tree n7Spine00115Tree
theorem n7Spine00116_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00116Box n7Spine00116Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Chunk00119_ok n7Spine00115_ok

def n7Spine00117Box : CellBox5To9 :=
  ⟨⟨198899, 599136⟩, ⟨1542077, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n7Spine00117Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n7Spine00114Tree n7Spine00116Tree
theorem n7Spine00117_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00117Box n7Spine00117Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00114_ok n7Spine00116_ok

def n7Spine00122Box : CellBox5To9 :=
  ⟨⟨198899, 599136⟩, ⟨1542077, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00122Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n7Spine00117Tree n7Spine00121Tree
theorem n7Spine00122_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00122Box n7Spine00122Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00117_ok n7Spine00121_ok

def n7Spine00123Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00123Tree : CellTree5To9 :=
  .split 0 ⟨198899, 599136⟩ n7Spine00113Tree n7Spine00122Tree
theorem n7Spine00123_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00123Box n7Spine00123Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00113_ok n7Spine00122_ok

def n7Spine00128Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00128Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine00123Tree n7Spine00127Tree
theorem n7Spine00128_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00128Box n7Spine00128Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00123_ok n7Spine00127_ok

def n7Spine00129Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00129Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n7Spine00111Tree n7Spine00128Tree
theorem n7Spine00129_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00129Box n7Spine00129Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00111_ok n7Spine00128_ok

def n7Spine00141Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00141Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n7Spine00129Tree n7Spine00140Tree
theorem n7Spine00141_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00141Box n7Spine00141Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00129_ok n7Spine00140_ok

def n7Spine00152Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00152Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine00141Tree n7Spine00151Tree
theorem n7Spine00152_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00152Box n7Spine00152Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00141_ok n7Spine00151_ok

def n7Spine00153Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00153Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine00092Tree n7Spine00152Tree
theorem n7Spine00153_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00153Box n7Spine00153Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00092_ok n7Spine00152_ok

def n7Spine00157Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00157Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine00153Tree n7Spine00156Tree
theorem n7Spine00157_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00157Box n7Spine00157Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00153_ok n7Spine00156_ok

def n7Spine00166Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00166Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine00157Tree n7Spine00165Tree
theorem n7Spine00166_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00166Box n7Spine00166Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00157_ok n7Spine00165_ok

def n7Spine00167Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine00167Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine00166Tree n7Chunk00168Tree
theorem n7Spine00167_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00167Box n7Spine00167Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00166_ok n7Chunk00168_ok

def n7Spine00168Box : CellBox5To9 :=
  ⟨⟨90088, 280845⟩, ⟨1542077, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine00168Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine00167Tree n7Chunk00169Tree
theorem n7Spine00168_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00168Box n7Spine00168Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00167_ok n7Chunk00169_ok

def n7Spine00237Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n7Spine00237Tree : CellTree5To9 :=
  .split 0 ⟨696553, 1997120⟩ n7Spine00235Tree n7Spine00236Tree
theorem n7Spine00237_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00237Box n7Spine00237Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00235_ok n7Spine00236_ok

def n7Spine00238Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00238Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n7Spine00234Tree n7Spine00237Tree
theorem n7Spine00238_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00238Box n7Spine00238Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00234_ok n7Spine00237_ok

def n7Spine00246Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00246Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n7Spine00238Tree n7Spine00245Tree
theorem n7Spine00246_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00246Box n7Spine00246Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00238_ok n7Spine00245_ok

def n7Spine00262Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00262Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n7Spine00246Tree n7Spine00261Tree
theorem n7Spine00262_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00262Box n7Spine00262Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00246_ok n7Spine00261_ok

def n7Spine00294Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00294Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine00262Tree n7Spine00293Tree
theorem n7Spine00294_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00294Box n7Spine00294Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00262_ok n7Spine00293_ok

def n7Spine00295Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00295Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine00231Tree n7Spine00294Tree
theorem n7Spine00295_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00295Box n7Spine00295Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00231_ok n7Spine00294_ok

def n7Spine00354Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n7Spine00354Tree : CellTree5To9 :=
  .split 0 ⟨696553, 1997120⟩ n7Chunk00359Tree n7Chunk00360Tree
theorem n7Spine00354_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00354Box n7Spine00354Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Chunk00359_ok n7Chunk00360_ok

def n7Spine00355Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine00355Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n7Spine00354Tree n7Chunk00361Tree
theorem n7Spine00355_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00355Box n7Spine00355Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00354_ok n7Chunk00361_ok

def n7Spine00356Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine00356Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n7Spine00353Tree n7Spine00355Tree
theorem n7Spine00356_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00356Box n7Spine00356Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00353_ok n7Spine00355_ok

def n7Spine00364Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine00364Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n7Spine00356Tree n7Spine00363Tree
theorem n7Spine00364_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00364Box n7Spine00364Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00356_ok n7Spine00363_ok

def n7Spine00365Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine00365Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine00351Tree n7Spine00364Tree
theorem n7Spine00365_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00365Box n7Spine00365Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00351_ok n7Spine00364_ok

def n7Spine00366Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n7Spine00366Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n7Spine00335Tree n7Spine00365Tree
theorem n7Spine00366_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00366Box n7Spine00366Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00335_ok n7Spine00365_ok

def n7Spine00389Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n7Spine00389Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n7Spine00366Tree n7Spine00388Tree
theorem n7Spine00389_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00389Box n7Spine00389Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00366_ok n7Spine00388_ok

def n7Spine00390Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00390Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine00295Tree n7Spine00389Tree
theorem n7Spine00390_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00390Box n7Spine00390Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00295_ok n7Spine00389_ok

def n7Spine00479Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00479Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n7Spine00475Tree n7Spine00478Tree
theorem n7Spine00479_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00479Box n7Spine00479Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00475_ok n7Spine00478_ok

def n7Spine00482Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨3184823, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00482Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n7Spine00479Tree n7Spine00481Tree
theorem n7Spine00482_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00482Box n7Spine00482Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00479_ok n7Spine00481_ok

def n7Spine00493Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00493Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n7Spine00482Tree n7Spine00492Tree
theorem n7Spine00493_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00493Box n7Spine00493Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00482_ok n7Spine00492_ok

def n7Spine00504Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00504Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine00493Tree n7Spine00503Tree
theorem n7Spine00504_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00504Box n7Spine00504Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00493_ok n7Spine00503_ok

def n7Spine00505Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00505Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n7Spine00471Tree n7Spine00504Tree
theorem n7Spine00505_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00505Box n7Spine00505Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00471_ok n7Spine00504_ok

def n7Spine00545Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00545Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine00505Tree n7Spine00544Tree
theorem n7Spine00545_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00545Box n7Spine00545Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00505_ok n7Spine00544_ok

def n7Spine00546Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00546Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine00390Tree n7Spine00545Tree
theorem n7Spine00546_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00546Box n7Spine00546Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00390_ok n7Spine00545_ok

def n7Spine00565Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00565Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine00546Tree n7Spine00564Tree
theorem n7Spine00565_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00565Box n7Spine00565Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00546_ok n7Spine00564_ok

def n7Spine00580Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00580Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine00565Tree n7Spine00579Tree
theorem n7Spine00580_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00580Box n7Spine00580Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00565_ok n7Spine00579_ok

def n7Spine00581Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine00581Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine00580Tree n7Chunk00583Tree
theorem n7Spine00581_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00581Box n7Spine00581Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00580_ok n7Chunk00583_ok

def n7Spine00585Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine00585Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine00581Tree n7Spine00584Tree
theorem n7Spine00585_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00585Box n7Spine00585Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00581_ok n7Spine00584_ok

def n7Spine00595Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨6671653, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n7Spine00595Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n7Chunk00599Tree n7Chunk00600Tree
theorem n7Spine00595_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00595Box n7Spine00595Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Chunk00599_ok n7Chunk00600_ok

def n7Spine00597Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n7Spine00597Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n7Spine00595Tree n7Spine00596Tree
theorem n7Spine00597_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00597Box n7Spine00597Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00595_ok n7Spine00596_ok

def n7Spine00598Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00598Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n7Spine00594Tree n7Spine00597Tree
theorem n7Spine00598_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00598Box n7Spine00598Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00594_ok n7Spine00597_ok

def n7Spine00599Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00599Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n7Spine00591Tree n7Spine00598Tree
theorem n7Spine00599_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00599Box n7Spine00599Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00591_ok n7Spine00598_ok

def n7Spine00606Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine00606Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n7Spine00599Tree n7Spine00605Tree
theorem n7Spine00606_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00606Box n7Spine00606Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine00599_ok n7Spine00605_ok

def n7Spine00627Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00627Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine00606Tree n7Spine00626Tree
theorem n7Spine00627_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00627Box n7Spine00627Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00606_ok n7Spine00626_ok

def n7Spine00671Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00671Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine00627Tree n7Spine00670Tree
theorem n7Spine00671_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00671Box n7Spine00671Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00627_ok n7Spine00670_ok

def n7Spine00727Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine00727Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine00714Tree n7Spine00726Tree
theorem n7Spine00727_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00727Box n7Spine00727Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00714_ok n7Spine00726_ok

def n7Spine00728Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n7Spine00728Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n7Spine00700Tree n7Spine00727Tree
theorem n7Spine00728_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00728Box n7Spine00728Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00700_ok n7Spine00727_ok

def n7Spine00762Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n7Spine00762Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n7Spine00728Tree n7Spine00761Tree
theorem n7Spine00762_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00762Box n7Spine00762Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00728_ok n7Spine00761_ok

def n7Spine00763Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00763Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine00671Tree n7Spine00762Tree
theorem n7Spine00763_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00763Box n7Spine00763Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00671_ok n7Spine00762_ok

def n7Spine00843Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00843Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine00834Tree n7Spine00842Tree
theorem n7Spine00843_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00843Box n7Spine00843Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00834_ok n7Spine00842_ok

def n7Spine00844Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine00844Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n7Spine00821Tree n7Spine00843Tree
theorem n7Spine00844_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00844Box n7Spine00844Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00821_ok n7Spine00843_ok

def n7Spine00910Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00910Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine00844Tree n7Spine00909Tree
theorem n7Spine00910_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00910Box n7Spine00910Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00844_ok n7Spine00909_ok

def n7Spine00911Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine00911Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine00763Tree n7Spine00910Tree
theorem n7Spine00911_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00911Box n7Spine00911Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00763_ok n7Spine00910_ok

def n7Spine00943Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00943Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine00911Tree n7Spine00942Tree
theorem n7Spine00943_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00943Box n7Spine00943Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00911_ok n7Spine00942_ok

def n7Spine00960Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00960Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine00955Tree n7Spine00959Tree
theorem n7Spine00960_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00960Box n7Spine00960Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00955_ok n7Spine00959_ok

def n7Spine00961Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine00961Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine00943Tree n7Spine00960Tree
theorem n7Spine00961_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00961Box n7Spine00961Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00943_ok n7Spine00960_ok

def n7Spine00962Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine00962Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine00961Tree n7Chunk00965Tree
theorem n7Spine00962_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00962Box n7Spine00962Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine00961_ok n7Chunk00965_ok

def n7Spine00967Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine00967Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine00962Tree n7Spine00966Tree
theorem n7Spine00967_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine00967Box n7Spine00967Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine00962_ok n7Spine00966_ok

def n7Spine01071Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨11, 1024⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n7Spine01071Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n7Chunk01079Tree n7Chunk01080Tree
theorem n7Spine01071_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01071Box n7Spine01071Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Chunk01079_ok n7Chunk01080_ok

def n7Spine01072Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n7Spine01072Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n7Spine01070Tree n7Spine01071Tree
theorem n7Spine01072_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01072Box n7Spine01072Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01070_ok n7Spine01071_ok

def n7Spine01076Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n7Spine01076Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n7Spine01072Tree n7Spine01075Tree
theorem n7Spine01076_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01076Box n7Spine01076Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01072_ok n7Spine01075_ok

def n7Spine01077Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n7Spine01077Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n7Spine01069Tree n7Spine01076Tree
theorem n7Spine01077_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01077Box n7Spine01077Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine01069_ok n7Spine01076_ok

def n7Spine01084Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n7Spine01084Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n7Spine01077Tree n7Spine01083Tree
theorem n7Spine01084_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01084Box n7Spine01084Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01077_ok n7Spine01083_ok

def n7Spine01085Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n7Spine01085Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n7Spine01064Tree n7Spine01084Tree
theorem n7Spine01085_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01085Box n7Spine01085Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01064_ok n7Spine01084_ok

def n7Spine01092Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n7Spine01092Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n7Spine01085Tree n7Spine01091Tree
theorem n7Spine01092_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01092Box n7Spine01092Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01085_ok n7Spine01091_ok

def n7Spine01093Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01093Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine01040Tree n7Spine01092Tree
theorem n7Spine01093_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01093Box n7Spine01093Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01040_ok n7Spine01092_ok

def n7Spine01094Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01094Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01013Tree n7Spine01093Tree
theorem n7Spine01094_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01094Box n7Spine01094Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01013_ok n7Spine01093_ok

def n7Spine01148Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01148Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine01094Tree n7Spine01147Tree
theorem n7Spine01148_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01148Box n7Spine01148Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01094_ok n7Spine01147_ok

def n7Spine01163Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01163Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine01148Tree n7Spine01162Tree
theorem n7Spine01163_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01163Box n7Spine01163Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01148_ok n7Spine01162_ok

def n7Spine01165Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01165Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine01163Tree n7Spine01164Tree
theorem n7Spine01165_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01165Box n7Spine01165Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01163_ok n7Spine01164_ok

def n7Spine01170Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01170Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine01165Tree n7Spine01169Tree
theorem n7Spine01170_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01170Box n7Spine01170Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01165_ok n7Spine01169_ok

def n7Spine01191Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine01191Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n7Chunk01199Tree n7Chunk01200Tree
theorem n7Spine01191_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01191Box n7Spine01191Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Chunk01199_ok n7Chunk01200_ok

def n7Spine01192Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine01192Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n7Spine01190Tree n7Spine01191Tree
theorem n7Spine01192_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01192Box n7Spine01192Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01190_ok n7Spine01191_ok

def n7Spine01193Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine01193Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n7Spine01189Tree n7Spine01192Tree
theorem n7Spine01193_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01193Box n7Spine01193Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine01189_ok n7Spine01192_ok

def n7Spine01200Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine01200Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine01193Tree n7Spine01199Tree
theorem n7Spine01200_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01200Box n7Spine01200Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01193_ok n7Spine01199_ok

def n7Spine01201Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n7Spine01201Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n7Spine01188Tree n7Spine01200Tree
theorem n7Spine01201_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01201Box n7Spine01201Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01188_ok n7Spine01200_ok

def n7Spine01234Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n7Spine01234Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n7Spine01201Tree n7Spine01233Tree
theorem n7Spine01234_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01234Box n7Spine01234Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01201_ok n7Spine01233_ok

def n7Spine01235Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01235Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine01180Tree n7Spine01234Tree
theorem n7Spine01235_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01235Box n7Spine01235Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01180_ok n7Spine01234_ok

def n7Spine01289Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01289Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01235Tree n7Spine01288Tree
theorem n7Spine01289_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01289Box n7Spine01289Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01235_ok n7Spine01288_ok

def n7Spine01313Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨11, 256⟩, ⟨7, 128⟩⟩
def n7Spine01313Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n7Chunk01319Tree n7Chunk01320Tree
theorem n7Spine01313_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01313Box n7Spine01313Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Chunk01319_ok n7Chunk01320_ok

def n7Spine01319Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨11, 256⟩, ⟨7, 128⟩⟩
def n7Spine01319Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n7Spine01313Tree n7Spine01318Tree
theorem n7Spine01319_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01319Box n7Spine01319Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine01313_ok n7Spine01318_ok

def n7Spine01320Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n7Spine01320Tree : CellTree5To9 :=
  .split 2 ⟨11, 256⟩ n7Spine01312Tree n7Spine01319Tree
theorem n7Spine01320_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01320Box n7Spine01320Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01312_ok n7Spine01319_ok

def n7Spine01347Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n7Spine01347Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine01320Tree n7Spine01346Tree
theorem n7Spine01347_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01347Box n7Spine01347Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01320_ok n7Spine01346_ok

def n7Spine01349Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n7Spine01349Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n7Spine01347Tree n7Spine01348Tree
theorem n7Spine01349_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01349Box n7Spine01349Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01347_ok n7Spine01348_ok

def n7Spine01354Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n7Spine01354Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n7Spine01349Tree n7Spine01353Tree
theorem n7Spine01354_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01354Box n7Spine01354Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01349_ok n7Spine01353_ok

def n7Spine01371Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n7Spine01371Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01354Tree n7Spine01370Tree
theorem n7Spine01371_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01371Box n7Spine01371Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01354_ok n7Spine01370_ok

def n7Spine01372Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01372Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine01289Tree n7Spine01371Tree
theorem n7Spine01372_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01372Box n7Spine01372Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01289_ok n7Spine01371_ok

def n7Spine01386Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01386Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine01372Tree n7Spine01385Tree
theorem n7Spine01386_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01386Box n7Spine01386Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01372_ok n7Spine01385_ok

def n7Spine01396Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01396Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine01386Tree n7Spine01395Tree
theorem n7Spine01396_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01396Box n7Spine01396Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01386_ok n7Spine01395_ok

def n7Spine01403Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01403Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine01396Tree n7Spine01402Tree
theorem n7Spine01403_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01403Box n7Spine01403Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01396_ok n7Spine01402_ok

def n7Spine01432Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n7Spine01432Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n7Chunk01439Tree n7Chunk01440Tree
theorem n7Spine01432_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01432Box n7Spine01432Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Chunk01439_ok n7Chunk01440_ok

def n7Spine01433Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine01433Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine01431Tree n7Spine01432Tree
theorem n7Spine01433_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01433Box n7Spine01433Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01431_ok n7Spine01432_ok

def n7Spine01434Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine01434Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Spine01427Tree n7Spine01433Tree
theorem n7Spine01434_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01434Box n7Spine01434Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01427_ok n7Spine01433_ok

def n7Spine01457Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01457Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine01434Tree n7Spine01456Tree
theorem n7Spine01457_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01457Box n7Spine01457Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01434_ok n7Spine01456_ok

def n7Spine01525Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01525Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01457Tree n7Spine01524Tree
theorem n7Spine01525_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01525Box n7Spine01525Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01457_ok n7Spine01524_ok

def n7Spine01552Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n7Spine01552Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Chunk01559Tree n7Chunk01560Tree
theorem n7Spine01552_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01552Box n7Spine01552Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Chunk01559_ok n7Chunk01560_ok

def n7Spine01553Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n7Spine01553Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n7Spine01551Tree n7Spine01552Tree
theorem n7Spine01553_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01553Box n7Spine01553Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01551_ok n7Spine01552_ok

def n7Spine01569Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n7Spine01569Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01553Tree n7Spine01568Tree
theorem n7Spine01569_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01569Box n7Spine01569Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01553_ok n7Spine01568_ok

def n7Spine01570Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01570Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine01525Tree n7Spine01569Tree
theorem n7Spine01570_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01570Box n7Spine01570Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01525_ok n7Spine01569_ok

def n7Spine01583Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01583Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine01570Tree n7Spine01582Tree
theorem n7Spine01583_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01583Box n7Spine01583Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01570_ok n7Spine01582_ok

def n7Spine01598Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01598Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine01583Tree n7Spine01597Tree
theorem n7Spine01598_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01598Box n7Spine01598Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01583_ok n7Spine01597_ok

def n7Spine01605Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01605Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine01598Tree n7Spine01604Tree
theorem n7Spine01605_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01605Box n7Spine01605Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01598_ok n7Spine01604_ok

def n7Spine01671Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n7Spine01671Tree : CellTree5To9 :=
  .split 0 ⟨1397171, 2995680⟩ n7Spine01670Tree n7Chunk01680Tree
theorem n7Spine01671_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01671Box n7Spine01671Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Spine01670_ok n7Chunk01680_ok

def n7Spine01675Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine01675Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n7Spine01671Tree n7Spine01674Tree
theorem n7Spine01675_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01675Box n7Spine01675Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01671_ok n7Spine01674_ok

def n7Spine01676Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine01676Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n7Spine01669Tree n7Spine01675Tree
theorem n7Spine01676_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01676Box n7Spine01676Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01669_ok n7Spine01675_ok

def n7Spine01680Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine01680Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n7Spine01676Tree n7Spine01679Tree
theorem n7Spine01680_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01680Box n7Spine01680Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01676_ok n7Spine01679_ok

def n7Spine01708Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01708Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine01680Tree n7Spine01707Tree
theorem n7Spine01708_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01708Box n7Spine01708Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01680_ok n7Spine01707_ok

def n7Spine01709Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01709Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01659Tree n7Spine01708Tree
theorem n7Spine01709_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01709Box n7Spine01709Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01659_ok n7Spine01708_ok

def n7Spine01736Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01736Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine01709Tree n7Spine01735Tree
theorem n7Spine01736_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01736Box n7Spine01736Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01709_ok n7Spine01735_ok

def n7Spine01748Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01748Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine01736Tree n7Spine01747Tree
theorem n7Spine01748_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01748Box n7Spine01748Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01736_ok n7Spine01747_ok

def n7Spine01762Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01762Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine01748Tree n7Spine01761Tree
theorem n7Spine01762_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01762Box n7Spine01762Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01748_ok n7Spine01761_ok

def n7Spine01769Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01769Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine01762Tree n7Spine01768Tree
theorem n7Spine01769_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01769Box n7Spine01769Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01762_ok n7Spine01768_ok

def n7Spine01789Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine01789Tree : CellTree5To9 :=
  .split 0 ⟨4392851, 8987040⟩ n7Chunk01799Tree n7Chunk01800Tree
theorem n7Spine01789_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01789Box n7Spine01789Tree = true :=
  n7_split_ax0 rfl rfl rfl rfl rfl n7Chunk01799_ok n7Chunk01800_ok

def n7Spine01790Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n7Spine01790Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n7Chunk01798Tree n7Spine01789Tree
theorem n7Spine01790_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01790Box n7Spine01790Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Chunk01798_ok n7Spine01789_ok

def n7Spine01791Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n7Spine01791Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n7Spine01788Tree n7Spine01790Tree
theorem n7Spine01791_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01791Box n7Spine01791Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01788_ok n7Spine01790_ok

def n7Spine01794Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n7Spine01794Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n7Spine01791Tree n7Spine01793Tree
theorem n7Spine01794_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01794Box n7Spine01794Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01791_ok n7Spine01793_ok

def n7Spine01795Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01795Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine01786Tree n7Spine01794Tree
theorem n7Spine01795_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01795Box n7Spine01795Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01786_ok n7Spine01794_ok

def n7Spine01815Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01815Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01795Tree n7Spine01814Tree
theorem n7Spine01815_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01815Box n7Spine01815Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01795_ok n7Spine01814_ok

def n7Spine01828Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01828Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine01815Tree n7Spine01827Tree
theorem n7Spine01828_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01828Box n7Spine01828Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01815_ok n7Spine01827_ok

def n7Spine01838Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01838Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine01828Tree n7Spine01837Tree
theorem n7Spine01838_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01838Box n7Spine01838Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01828_ok n7Spine01837_ok

def n7Spine01847Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01847Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine01838Tree n7Spine01846Tree
theorem n7Spine01847_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01847Box n7Spine01847Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01838_ok n7Spine01846_ok

def n7Spine01854Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01854Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine01847Tree n7Spine01853Tree
theorem n7Spine01854_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01854Box n7Spine01854Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01847_ok n7Spine01853_ok

def n7Spine01909Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n7Spine01909Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n7Spine01908Tree n7Chunk01920Tree
theorem n7Spine01909_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01909Box n7Spine01909Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01908_ok n7Chunk01920_ok

def n7Spine01911Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01911Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n7Spine01909Tree n7Spine01910Tree
theorem n7Spine01911_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01911Box n7Spine01911Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01909_ok n7Spine01910_ok

def n7Spine01912Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n7Spine01912Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n7Spine01907Tree n7Spine01911Tree
theorem n7Spine01912_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01912Box n7Spine01912Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01907_ok n7Spine01911_ok

def n7Spine01917Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01917Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n7Spine01912Tree n7Spine01916Tree
theorem n7Spine01917_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01917Box n7Spine01917Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01912_ok n7Spine01916_ok

def n7Spine01923Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n7Spine01923Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine01917Tree n7Spine01922Tree
theorem n7Spine01923_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01923Box n7Spine01923Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01917_ok n7Spine01922_ok

def n7Spine01930Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01930Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine01923Tree n7Spine01929Tree
theorem n7Spine01930_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01930Box n7Spine01930Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine01923_ok n7Spine01929_ok

def n7Spine01938Box : CellBox5To9 :=
  ⟨⟨2347429, 4493520⟩, ⟨1224049, 2246760⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine01938Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine01930Tree n7Spine01937Tree
theorem n7Spine01938_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine01938Box n7Spine01938Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine01930_ok n7Spine01937_ok

def n7Spine02025Box : CellBox5To9 :=
  ⟨⟨550021, 898704⟩, ⟨475129, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n7Spine02025Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n7Spine02024Tree n7Chunk02040Tree
theorem n7Spine02025_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine02025Box n7Spine02025Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine02024_ok n7Chunk02040_ok

def n7Spine02026Box : CellBox5To9 :=
  ⟨⟨550021, 898704⟩, ⟨475129, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine02026Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n7Spine02022Tree n7Spine02025Tree
theorem n7Spine02026_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine02026Box n7Spine02026Tree = true :=
  n7_split_ax2 rfl rfl rfl rfl rfl n7Spine02022_ok n7Spine02025_ok

def n7Spine02027Box : CellBox5To9 :=
  ⟨⟨550021, 898704⟩, ⟨475129, 748920⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n7Spine02027Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n7Spine02026Tree n7Chunk02041Tree
theorem n7Spine02027_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Spine02027Box n7Spine02027Tree = true :=
  n7_split_ax1 rfl rfl rfl rfl rfl n7Spine02026_ok n7Chunk02041_ok

def n7Panel00Box : CellBox5To9 := n7Spine00168Box
def n7Panel00Tree : CellTree5To9 := n7Spine00168Tree
theorem n7Panel00_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel00Box n7Panel00Tree = true :=
  n7Spine00168_ok

def n7Panel01Box : CellBox5To9 := n7Spine00585Box
def n7Panel01Tree : CellTree5To9 := n7Spine00585Tree
theorem n7Panel01_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel01Box n7Panel01Tree = true :=
  n7Spine00585_ok

def n7Panel02Box : CellBox5To9 := n7Spine00967Box
def n7Panel02Tree : CellTree5To9 := n7Spine00967Tree
theorem n7Panel02_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel02Box n7Panel02Tree = true :=
  n7Spine00967_ok

def n7Panel03Box : CellBox5To9 := n7Spine01170Box
def n7Panel03Tree : CellTree5To9 := n7Spine01170Tree
theorem n7Panel03_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel03Box n7Panel03Tree = true :=
  n7Spine01170_ok

def n7Panel04Box : CellBox5To9 := n7Spine01403Box
def n7Panel04Tree : CellTree5To9 := n7Spine01403Tree
theorem n7Panel04_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel04Box n7Panel04Tree = true :=
  n7Spine01403_ok

def n7Panel05Box : CellBox5To9 := n7Spine01605Box
def n7Panel05Tree : CellTree5To9 := n7Spine01605Tree
theorem n7Panel05_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel05Box n7Panel05Tree = true :=
  n7Spine01605_ok

def n7Panel06Box : CellBox5To9 := n7Spine01769Box
def n7Panel06Tree : CellTree5To9 := n7Spine01769Tree
theorem n7Panel06_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel06Box n7Panel06Tree = true :=
  n7Spine01769_ok

def n7Panel07Box : CellBox5To9 := n7Spine01854Box
def n7Panel07Tree : CellTree5To9 := n7Spine01854Tree
theorem n7Panel07_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel07Box n7Panel07Tree = true :=
  n7Spine01854_ok

def n7Panel08Box : CellBox5To9 := n7Spine01905Box
def n7Panel08Tree : CellTree5To9 := n7Spine01905Tree
theorem n7Panel08_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel08Box n7Panel08Tree = true :=
  n7Spine01905_ok

def n7Panel09Box : CellBox5To9 := n7Spine01938Box
def n7Panel09Tree : CellTree5To9 := n7Spine01938Tree
theorem n7Panel09_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel09Box n7Panel09Tree = true :=
  n7Spine01938_ok

def n7Panel10Box : CellBox5To9 := n7Spine01966Box
def n7Panel10Tree : CellTree5To9 := n7Spine01966Tree
theorem n7Panel10_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel10Box n7Panel10Tree = true :=
  n7Spine01966_ok

def n7Panel11Box : CellBox5To9 := n7Spine01993Box
def n7Panel11Tree : CellTree5To9 := n7Spine01993Tree
theorem n7Panel11_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel11Box n7Panel11Tree = true :=
  n7Spine01993_ok

def n7Panel12Box : CellBox5To9 := n7Spine02012Box
def n7Panel12Tree : CellTree5To9 := n7Spine02012Tree
theorem n7Panel12_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel12Box n7Panel12Tree = true :=
  n7Spine02012_ok

def n7Panel13Box : CellBox5To9 := n7Spine02027Box
def n7Panel13Tree : CellTree5To9 := n7Spine02027Tree
theorem n7Panel13_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel13Box n7Panel13Tree = true :=
  n7Spine02027_ok

def n7Panel14Box : CellBox5To9 := n7Spine02037Box
def n7Panel14Tree : CellTree5To9 := n7Spine02037Tree
theorem n7Panel14_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel14Box n7Panel14Tree = true :=
  n7Spine02037_ok

def n7Panel15Box : CellBox5To9 := n7Spine02045Box
def n7Panel15Tree : CellTree5To9 := n7Spine02045Tree
theorem n7Panel15_ok :
    checkCellTree5To9 7 none ⟨237, 200⟩ 12 n7Panel15Box n7Panel15Tree = true :=
  n7Spine02045_ok

def n7PanelBoxes : List CellBox5To9 :=
  [n7Panel00Box,
   n7Panel01Box,
   n7Panel02Box,
   n7Panel03Box,
   n7Panel04Box,
   n7Panel05Box,
   n7Panel06Box,
   n7Panel07Box,
   n7Panel08Box,
   n7Panel09Box,
   n7Panel10Box,
   n7Panel11Box,
   n7Panel12Box,
   n7Panel13Box,
   n7Panel14Box,
   n7Panel15Box]

theorem n7PanelBoxes_cover_ok :
    checkPanelBoxesCover5To9 ⟨90088, 280845⟩ ⟨190757, 280845⟩ n7PanelBoxes = true := by
  prawitz_kernel_rfl

end BerryEsseen
