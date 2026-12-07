module

public import BerryEsseen.Certificates.FiveToNineCellCerts
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile000
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile001
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile002
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile003
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile004
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile005
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile006
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile007
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile008
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile009
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile010
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile011
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile012
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile013
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile014
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile015
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile016
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile017
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile018
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile019
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile020
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile021
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile022
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile023
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile024
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile025
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile026
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile027
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile028
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile029
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile030
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile031
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile032
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile033
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile034
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile035
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile036
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile037
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile038
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile039
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile040
public import BerryEsseen.Certificates.Data.FiveToNine.N6.ChunkFile041

/-! # Assembled 16-Panel Certificate Chain for `n = 6` (`j:finite:numerical539`) -/

@[expose] public section

namespace BerryEsseen

private theorem n6_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n6Spine00114Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine00114Tree : CellTree5To9 :=
  .split 0 ⟨1294063, 3594816⟩ n6Chunk00119Tree n6Chunk00120Tree
theorem n6Spine00114_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00114Box n6Spine00114Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk00119_ok n6Chunk00120_ok

def n6Spine00115Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine00115Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine00113Tree n6Spine00114Tree
theorem n6Spine00115_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00115Box n6Spine00115Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00113_ok n6Spine00114_ok

def n6Spine00116Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine00116Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine00112Tree n6Spine00115Tree
theorem n6Spine00116_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00116Box n6Spine00116Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00112_ok n6Spine00115_ok

def n6Spine00117Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine00117Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n6Spine00109Tree n6Spine00116Tree
theorem n6Spine00117_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00117Box n6Spine00117Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00109_ok n6Spine00116_ok

def n6Spine00127Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine00127Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine00117Tree n6Spine00126Tree
theorem n6Spine00127_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00127Box n6Spine00127Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00117_ok n6Spine00126_ok

def n6Spine00146Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine00146Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine00127Tree n6Spine00145Tree
theorem n6Spine00146_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00146Box n6Spine00146Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00127_ok n6Spine00145_ok

def n6Spine00164Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine00164Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine00146Tree n6Spine00163Tree
theorem n6Spine00164_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00164Box n6Spine00164Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00146_ok n6Spine00163_ok

def n6Spine00165Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine00165Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine00107Tree n6Spine00164Tree
theorem n6Spine00165_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00165Box n6Spine00165Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00107_ok n6Spine00164_ok

def n6Spine00232Box : CellBox5To9 :=
  ⟨⟨1294063, 3594816⟩, ⟨273791, 748920⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine00232Tree : CellTree5To9 :=
  .split 1 ⟨29, 1024⟩ n6Chunk00239Tree n6Chunk00240Tree
theorem n6Spine00232_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00232Box n6Spine00232Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk00239_ok n6Chunk00240_ok

def n6Spine00233Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine00233Tree : CellTree5To9 :=
  .split 0 ⟨1294063, 3594816⟩ n6Spine00231Tree n6Spine00232Tree
theorem n6Spine00233_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00233Box n6Spine00233Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00231_ok n6Spine00232_ok

def n6Spine00234Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨13, 512⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine00234Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine00230Tree n6Spine00233Tree
theorem n6Spine00234_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00234Box n6Spine00234Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00230_ok n6Spine00233_ok

def n6Spine00235Box : CellBox5To9 :=
  ⟨⟨3184823, 8987040⟩, ⟨273791, 748920⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine00235Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Spine00227Tree n6Spine00234Tree
theorem n6Spine00235_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00235Box n6Spine00235Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00227_ok n6Spine00234_ok

def n6Spine00236Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine00236Tree : CellTree5To9 :=
  .split 0 ⟨3184823, 8987040⟩ n6Spine00220Tree n6Spine00235Tree
theorem n6Spine00236_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00236Box n6Spine00236Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00220_ok n6Spine00235_ok

def n6Spine00260Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine00260Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine00236Tree n6Spine00259Tree
theorem n6Spine00260_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00260Box n6Spine00260Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00236_ok n6Spine00259_ok

def n6Spine00261Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine00261Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine00211Tree n6Spine00260Tree
theorem n6Spine00261_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00261Box n6Spine00261Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00211_ok n6Spine00260_ok

def n6Spine00332Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine00332Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine00261Tree n6Spine00331Tree
theorem n6Spine00332_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00332Box n6Spine00332Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00261_ok n6Spine00331_ok

def n6Spine00333Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine00333Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine00165Tree n6Spine00332Tree
theorem n6Spine00333_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00333Box n6Spine00333Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00165_ok n6Spine00332_ok

def n6Spine00360Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine00360Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n6Spine00355Tree n6Spine00359Tree
theorem n6Spine00360_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00360Box n6Spine00360Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00355_ok n6Spine00359_ok

def n6Spine00374Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine00374Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine00360Tree n6Spine00373Tree
theorem n6Spine00374_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00374Box n6Spine00374Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00360_ok n6Spine00373_ok

def n6Spine00375Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine00375Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine00374Tree n6Chunk00379Tree
theorem n6Spine00375_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00375Box n6Spine00375Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00374_ok n6Chunk00379_ok

def n6Spine00376Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine00376Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine00342Tree n6Spine00375Tree
theorem n6Spine00376_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00376Box n6Spine00376Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00342_ok n6Spine00375_ok

def n6Spine00377Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine00377Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine00333Tree n6Spine00376Tree
theorem n6Spine00377_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00377Box n6Spine00377Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00333_ok n6Spine00376_ok

def n6Spine00410Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine00410Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine00377Tree n6Spine00409Tree
theorem n6Spine00410_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00410Box n6Spine00410Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00377_ok n6Spine00409_ok

def n6Spine00411Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine00411Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine00410Tree n6Chunk00413Tree
theorem n6Spine00411_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00411Box n6Spine00411Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00410_ok n6Chunk00413_ok

def n6Spine00415Box : CellBox5To9 :=
  ⟨⟨1542077, 4493520⟩, ⟨273791, 748920⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine00415Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine00411Tree n6Spine00414Tree
theorem n6Spine00415_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00415Box n6Spine00415Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00411_ok n6Spine00414_ok

def n6Spine00475Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨2290997, 5991360⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine00475Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk00479Tree n6Chunk00480Tree
theorem n6Spine00475_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00475Box n6Spine00475Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk00479_ok n6Chunk00480_ok

def n6Spine00477Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine00477Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Spine00475Tree n6Spine00476Tree
theorem n6Spine00477_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00477Box n6Spine00477Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00475_ok n6Spine00476_ok

def n6Spine00481Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine00481Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine00477Tree n6Spine00480Tree
theorem n6Spine00481_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00481Box n6Spine00481Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00477_ok n6Spine00480_ok

def n6Spine00498Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine00498Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine00481Tree n6Spine00497Tree
theorem n6Spine00498_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00498Box n6Spine00498Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00481_ok n6Spine00497_ok

def n6Spine00499Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine00499Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine00474Tree n6Spine00498Tree
theorem n6Spine00499_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00499Box n6Spine00499Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00474_ok n6Spine00498_ok

def n6Spine00500Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine00500Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine00459Tree n6Spine00499Tree
theorem n6Spine00500_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00500Box n6Spine00500Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00459_ok n6Spine00499_ok

def n6Spine00591Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine00591Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine00500Tree n6Spine00590Tree
theorem n6Spine00591_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00591Box n6Spine00591Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00500_ok n6Spine00590_ok

def n6Spine00594Box : CellBox5To9 :=
  ⟨⟨6671653, 17974080⟩, ⟨3386161, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine00594Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Chunk00599Tree n6Chunk00600Tree
theorem n6Spine00594_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00594Box n6Spine00594Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk00599_ok n6Chunk00600_ok

def n6Spine00595Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine00595Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n6Chunk00598Tree n6Spine00594Tree
theorem n6Spine00595_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00595Box n6Spine00595Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk00598_ok n6Spine00594_ok

def n6Spine00596Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine00596Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine00593Tree n6Spine00595Tree
theorem n6Spine00596_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00596Box n6Spine00596Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00593_ok n6Spine00595_ok

def n6Spine00602Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine00602Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine00596Tree n6Spine00601Tree
theorem n6Spine00602_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00602Box n6Spine00602Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00596_ok n6Spine00601_ok

def n6Spine00657Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine00657Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine00602Tree n6Spine00656Tree
theorem n6Spine00657_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00657Box n6Spine00657Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00602_ok n6Spine00656_ok

def n6Spine00699Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine00699Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine00657Tree n6Spine00698Tree
theorem n6Spine00699_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00699Box n6Spine00699Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00657_ok n6Spine00698_ok

def n6Spine00711Box : CellBox5To9 :=
  ⟨⟨13846651, 35948160⟩, ⟨348683, 898704⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨31, 2048⟩⟩
def n6Spine00711Tree : CellTree5To9 :=
  .split 1 ⟨3, 2048⟩ n6Chunk00719Tree n6Chunk00720Tree
theorem n6Spine00711_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00711Box n6Spine00711Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk00719_ok n6Chunk00720_ok

def n6Spine00712Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨31, 2048⟩⟩
def n6Spine00712Tree : CellTree5To9 :=
  .split 0 ⟨13846651, 35948160⟩ n6Chunk00718Tree n6Spine00711Tree
theorem n6Spine00712_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00712Box n6Spine00712Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk00718_ok n6Spine00711_ok

def n6Spine00715Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine00715Tree : CellTree5To9 :=
  .split 2 ⟨31, 2048⟩ n6Spine00712Tree n6Spine00714Tree
theorem n6Spine00715_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00715Box n6Spine00715Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00712_ok n6Spine00714_ok

def n6Spine00716Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine00716Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk00717Tree n6Spine00715Tree
theorem n6Spine00716_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00716Box n6Spine00716Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk00717_ok n6Spine00715_ok

def n6Spine00717Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine00717Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Spine00710Tree n6Spine00716Tree
theorem n6Spine00717_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00717Box n6Spine00717Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00710_ok n6Spine00716_ok

def n6Spine00725Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine00725Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine00717Tree n6Spine00724Tree
theorem n6Spine00725_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00725Box n6Spine00725Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00717_ok n6Spine00724_ok

def n6Spine00741Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine00741Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine00725Tree n6Spine00740Tree
theorem n6Spine00741_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00741Box n6Spine00741Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00725_ok n6Spine00740_ok

def n6Spine00742Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine00742Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine00708Tree n6Spine00741Tree
theorem n6Spine00742_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00742Box n6Spine00742Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00708_ok n6Spine00741_ok

def n6Spine00771Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine00771Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine00742Tree n6Spine00770Tree
theorem n6Spine00771_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00771Box n6Spine00771Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00742_ok n6Spine00770_ok

def n6Spine00772Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine00772Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine00699Tree n6Spine00771Tree
theorem n6Spine00772_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00772Box n6Spine00772Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00699_ok n6Spine00771_ok

def n6Spine00831Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine00831Tree : CellTree5To9 :=
  .split 2 ⟨23, 1024⟩ n6Chunk00839Tree n6Chunk00840Tree
theorem n6Spine00831_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00831Box n6Spine00831Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk00839_ok n6Chunk00840_ok

def n6Spine00832Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine00832Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Spine00830Tree n6Spine00831Tree
theorem n6Spine00832_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00832Box n6Spine00832Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00830_ok n6Spine00831_ok

def n6Spine00833Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine00833Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine00829Tree n6Spine00832Tree
theorem n6Spine00833_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00833Box n6Spine00833Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00829_ok n6Spine00832_ok

def n6Spine00841Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine00841Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n6Spine00833Tree n6Spine00840Tree
theorem n6Spine00841_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00841Box n6Spine00841Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00833_ok n6Spine00840_ok

def n6Spine00842Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine00842Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine00825Tree n6Spine00841Tree
theorem n6Spine00842_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00842Box n6Spine00842Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00825_ok n6Spine00841_ok

def n6Spine00843Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine00843Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine00810Tree n6Spine00842Tree
theorem n6Spine00843_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00843Box n6Spine00843Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00810_ok n6Spine00842_ok

def n6Spine00844Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine00844Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine00772Tree n6Spine00843Tree
theorem n6Spine00844_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00844Box n6Spine00844Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00772_ok n6Spine00843_ok

def n6Spine00845Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine00845Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine00591Tree n6Spine00844Tree
theorem n6Spine00845_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00845Box n6Spine00845Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00591_ok n6Spine00844_ok

def n6Spine00953Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine00953Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩ n6Spine00951Tree n6Spine00952Tree
theorem n6Spine00953_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00953Box n6Spine00953Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00951_ok n6Spine00952_ok

def n6Spine00954Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine00954Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Spine00950Tree n6Spine00953Tree
theorem n6Spine00954_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00954Box n6Spine00954Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00950_ok n6Spine00953_ok

def n6Spine00958Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine00958Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Spine00954Tree n6Spine00957Tree
theorem n6Spine00958_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00958Box n6Spine00958Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00954_ok n6Spine00957_ok

def n6Spine00968Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine00968Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine00958Tree n6Spine00967Tree
theorem n6Spine00968_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00968Box n6Spine00968Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00958_ok n6Spine00967_ok

def n6Spine00969Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine00969Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine00949Tree n6Spine00968Tree
theorem n6Spine00969_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00969Box n6Spine00969Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine00949_ok n6Spine00968_ok

def n6Spine00970Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine00970Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine00942Tree n6Spine00969Tree
theorem n6Spine00970_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00970Box n6Spine00970Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine00942_ok n6Spine00969_ok

def n6Spine00971Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine00971Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine00915Tree n6Spine00970Tree
theorem n6Spine00971_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine00971Box n6Spine00971Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00915_ok n6Spine00970_ok

def n6Spine01074Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01074Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine00971Tree n6Spine01073Tree
theorem n6Spine01074_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01074Box n6Spine01074Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00971_ok n6Spine01073_ok

def n6Spine01075Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01075Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n6Chunk01079Tree n6Chunk01080Tree
theorem n6Spine01075_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01075Box n6Spine01075Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk01079_ok n6Chunk01080_ok

def n6Spine01077Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01077Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine01075Tree n6Spine01076Tree
theorem n6Spine01077_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01077Box n6Spine01077Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01075_ok n6Spine01076_ok

def n6Spine01079Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01079Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Spine01077Tree n6Spine01078Tree
theorem n6Spine01079_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01079Box n6Spine01079Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01077_ok n6Spine01078_ok

def n6Spine01105Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01105Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01079Tree n6Spine01104Tree
theorem n6Spine01105_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01105Box n6Spine01105Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01079_ok n6Spine01104_ok

def n6Spine01124Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine01124Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine01105Tree n6Spine01123Tree
theorem n6Spine01124_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01124Box n6Spine01124Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01105_ok n6Spine01123_ok

def n6Spine01159Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine01159Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine01124Tree n6Spine01158Tree
theorem n6Spine01159_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01159Box n6Spine01159Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01124_ok n6Spine01158_ok

def n6Spine01190Box : CellBox5To9 :=
  ⟨⟨2290997, 5991360⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩
def n6Spine01190Tree : CellTree5To9 :=
  .split 2 ⟨29, 1024⟩ n6Chunk01199Tree n6Chunk01200Tree
theorem n6Spine01190_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01190Box n6Spine01190Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk01199_ok n6Chunk01200_ok

def n6Spine01191Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩
def n6Spine01191Tree : CellTree5To9 :=
  .split 0 ⟨2290997, 5991360⟩ n6Chunk01198Tree n6Spine01190Tree
theorem n6Spine01191_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01191Box n6Spine01191Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk01198_ok n6Spine01190_ok

def n6Spine01192Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨1, 32⟩⟩
def n6Spine01192Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Spine01191Tree n6Chunk01201Tree
theorem n6Spine01192_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01192Box n6Spine01192Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01191_ok n6Chunk01201_ok

def n6Spine01193Box : CellBox5To9 :=
  ⟨⟨3386161, 8987040⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine01193Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n6Spine01189Tree n6Spine01192Tree
theorem n6Spine01193_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01193Box n6Spine01193Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01189_ok n6Spine01192_ok

def n6Spine01194Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine01194Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01182Tree n6Spine01193Tree
theorem n6Spine01194_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01194Box n6Spine01194Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01182_ok n6Spine01193_ok

def n6Spine01195Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine01195Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine01175Tree n6Spine01194Tree
theorem n6Spine01195_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01195Box n6Spine01195Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01175_ok n6Spine01194_ok

def n6Spine01196Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine01196Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine01159Tree n6Spine01195Tree
theorem n6Spine01196_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01196Box n6Spine01196Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01159_ok n6Spine01195_ok

def n6Spine01292Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine01292Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine01196Tree n6Spine01291Tree
theorem n6Spine01292_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01292Box n6Spine01292Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01196_ok n6Spine01291_ok

def n6Spine01293Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine01293Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine01074Tree n6Spine01292Tree
theorem n6Spine01293_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01293Box n6Spine01293Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01074_ok n6Spine01292_ok

def n6Spine01294Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine01294Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine00845Tree n6Spine01293Tree
theorem n6Spine01294_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01294Box n6Spine01294Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine00845_ok n6Spine01293_ok

def n6Spine01315Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 32⟩, ⟨19, 512⟩⟩
def n6Spine01315Tree : CellTree5To9 :=
  .split 0 ⟨6671653, 17974080⟩ n6Chunk01319Tree n6Chunk01320Tree
theorem n6Spine01315_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01315Box n6Spine01315Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk01319_ok n6Chunk01320_ok

def n6Spine01316Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 32⟩, ⟨11, 256⟩⟩
def n6Spine01316Tree : CellTree5To9 :=
  .split 2 ⟨19, 512⟩ n6Spine01315Tree n6Chunk01321Tree
theorem n6Spine01316_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01316Box n6Spine01316Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01315_ok n6Chunk01321_ok

def n6Spine01319Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨3386161, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨11, 256⟩⟩
def n6Spine01319Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine01316Tree n6Spine01318Tree
theorem n6Spine01319_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01319Box n6Spine01319Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01316_ok n6Spine01318_ok

def n6Spine01327Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨11, 256⟩⟩
def n6Spine01327Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Spine01319Tree n6Spine01326Tree
theorem n6Spine01327_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01327Box n6Spine01327Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01319_ok n6Spine01326_ok

def n6Spine01335Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n6Spine01335Tree : CellTree5To9 :=
  .split 2 ⟨11, 256⟩ n6Spine01327Tree n6Spine01334Tree
theorem n6Spine01335_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01335Box n6Spine01335Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01327_ok n6Spine01334_ok

def n6Spine01336Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n6Spine01336Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine01314Tree n6Spine01335Tree
theorem n6Spine01336_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01336Box n6Spine01336Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01314_ok n6Spine01335_ok

def n6Spine01373Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine01373Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n6Spine01336Tree n6Spine01372Tree
theorem n6Spine01373_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01373Box n6Spine01373Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01336_ok n6Spine01372_ok

def n6Spine01374Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine01374Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine01373Tree n6Chunk01378Tree
theorem n6Spine01374_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01374Box n6Spine01374Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01373_ok n6Chunk01378_ok

def n6Spine01433Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨7, 128⟩⟩
def n6Spine01433Tree : CellTree5To9 :=
  .split 0 ⟨3386161, 8987040⟩ n6Chunk01439Tree n6Chunk01440Tree
theorem n6Spine01433_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01433Box n6Spine01433Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk01439_ok n6Chunk01440_ok

def n6Spine01434Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n6Spine01434Tree : CellTree5To9 :=
  .split 2 ⟨11, 256⟩ n6Spine01432Tree n6Spine01433Tree
theorem n6Spine01434_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01434Box n6Spine01434Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01432_ok n6Spine01433_ok

def n6Spine01440Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine01440Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n6Spine01434Tree n6Spine01439Tree
theorem n6Spine01440_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01440Box n6Spine01440Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01434_ok n6Spine01439_ok

def n6Spine01441Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine01441Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine01431Tree n6Spine01440Tree
theorem n6Spine01441_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01441Box n6Spine01441Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01431_ok n6Spine01440_ok

def n6Spine01452Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine01452Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine01441Tree n6Spine01451Tree
theorem n6Spine01452_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01452Box n6Spine01452Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01441_ok n6Spine01451_ok

def n6Spine01453Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine01453Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine01374Tree n6Spine01452Tree
theorem n6Spine01453_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01453Box n6Spine01453Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01374_ok n6Spine01452_ok

def n6Spine01454Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine01454Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine01294Tree n6Spine01453Tree
theorem n6Spine01454_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01454Box n6Spine01454Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01294_ok n6Spine01453_ok

def n6Spine01500Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine01500Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine01454Tree n6Spine01499Tree
theorem n6Spine01500_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01500Box n6Spine01500Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01454_ok n6Spine01499_ok

def n6Spine01501Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine01501Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine01500Tree n6Chunk01504Tree
theorem n6Spine01501_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01501Box n6Spine01501Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01500_ok n6Chunk01504_ok

def n6Spine01507Box : CellBox5To9 :=
  ⟨⟨273791, 748920⟩, ⟨348683, 898704⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine01507Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine01501Tree n6Spine01506Tree
theorem n6Spine01507_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01507Box n6Spine01507Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01501_ok n6Spine01506_ok

def n6Spine01555Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01555Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Spine01553Tree n6Spine01554Tree
theorem n6Spine01555_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01555Box n6Spine01555Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01553_ok n6Spine01554_ok

def n6Spine01556Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01556Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine01552Tree n6Spine01555Tree
theorem n6Spine01556_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01556Box n6Spine01556Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01552_ok n6Spine01555_ok

def n6Spine01561Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01561Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine01556Tree n6Spine01560Tree
theorem n6Spine01561_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01561Box n6Spine01561Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01556_ok n6Spine01560_ok

def n6Spine01573Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01573Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine01561Tree n6Spine01572Tree
theorem n6Spine01573_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01573Box n6Spine01573Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01561_ok n6Spine01572_ok

def n6Spine01574Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01574Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine01548Tree n6Spine01573Tree
theorem n6Spine01574_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01574Box n6Spine01574Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01548_ok n6Spine01573_ok

def n6Spine01638Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01638Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine01574Tree n6Spine01637Tree
theorem n6Spine01638_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01638Box n6Spine01638Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01574_ok n6Spine01637_ok

def n6Spine01673Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01673Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk01679Tree n6Chunk01680Tree
theorem n6Spine01673_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01673Box n6Spine01673Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk01679_ok n6Chunk01680_ok

def n6Spine01674Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01674Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Spine01672Tree n6Spine01673Tree
theorem n6Spine01674_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01674Box n6Spine01674Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01672_ok n6Spine01673_ok

def n6Spine01676Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine01676Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine01674Tree n6Spine01675Tree
theorem n6Spine01676_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01676Box n6Spine01676Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01674_ok n6Spine01675_ok

def n6Spine01682Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01682Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine01676Tree n6Spine01681Tree
theorem n6Spine01682_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01682Box n6Spine01682Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01676_ok n6Spine01681_ok

def n6Spine01694Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01694Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine01682Tree n6Spine01693Tree
theorem n6Spine01694_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01694Box n6Spine01694Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01682_ok n6Spine01693_ok

def n6Spine01695Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine01695Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine01671Tree n6Spine01694Tree
theorem n6Spine01695_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01695Box n6Spine01695Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01671_ok n6Spine01694_ok

def n6Spine01778Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01778Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine01695Tree n6Spine01777Tree
theorem n6Spine01778_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01778Box n6Spine01778Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01695_ok n6Spine01777_ok

def n6Spine01779Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine01779Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine01638Tree n6Spine01778Tree
theorem n6Spine01779_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01779Box n6Spine01779Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01638_ok n6Spine01778_ok

def n6Spine01793Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨19, 2048⟩, ⟨41, 4096⟩⟩
def n6Spine01793Tree : CellTree5To9 :=
  .split 1 ⟨5, 2048⟩ n6Chunk01799Tree n6Chunk01800Tree
theorem n6Spine01793_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01793Box n6Spine01793Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk01799_ok n6Chunk01800_ok

def n6Spine01795Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨4682663, 11982720⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine01795Tree : CellTree5To9 :=
  .split 2 ⟨41, 4096⟩ n6Spine01793Tree n6Spine01794Tree
theorem n6Spine01795_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01795Box n6Spine01795Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01793_ok n6Spine01794_ok

def n6Spine01799Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine01799Tree : CellTree5To9 :=
  .split 0 ⟨4682663, 11982720⟩ n6Spine01795Tree n6Spine01798Tree
theorem n6Spine01799_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01799Box n6Spine01799Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01795_ok n6Spine01798_ok

def n6Spine01804Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine01804Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine01799Tree n6Spine01803Tree
theorem n6Spine01804_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01804Box n6Spine01804Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01799_ok n6Spine01803_ok

def n6Spine01805Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01805Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Spine01792Tree n6Spine01804Tree
theorem n6Spine01805_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01805Box n6Spine01805Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01792_ok n6Spine01804_ok

def n6Spine01825Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01825Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine01805Tree n6Spine01824Tree
theorem n6Spine01825_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01825Box n6Spine01825Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01805_ok n6Spine01824_ok

def n6Spine01826Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01826Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine01783Tree n6Spine01825Tree
theorem n6Spine01826_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01826Box n6Spine01826Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01783_ok n6Spine01825_ok

def n6Spine01902Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01902Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine01826Tree n6Spine01901Tree
theorem n6Spine01902_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01902Box n6Spine01902Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01826_ok n6Spine01901_ok

def n6Spine01911Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨2890133, 7189632⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine01911Tree : CellTree5To9 :=
  .split 2 ⟨41, 4096⟩ n6Spine01910Tree n6Chunk01920Tree
theorem n6Spine01911_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01911Box n6Spine01911Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01910_ok n6Chunk01920_ok

def n6Spine01913Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine01913Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩ n6Spine01911Tree n6Spine01912Tree
theorem n6Spine01913_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01913Box n6Spine01913Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01911_ok n6Spine01912_ok

def n6Spine01914Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine01914Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine01909Tree n6Spine01913Tree
theorem n6Spine01914_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01914Box n6Spine01914Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01909_ok n6Spine01913_ok

def n6Spine01915Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01915Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Spine01907Tree n6Spine01914Tree
theorem n6Spine01915_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01915Box n6Spine01915Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01907_ok n6Spine01914_ok

def n6Spine01922Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01922Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine01915Tree n6Spine01921Tree
theorem n6Spine01922_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01922Box n6Spine01922Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01915_ok n6Spine01921_ok

def n6Spine01923Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine01923Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine01903Tree n6Spine01922Tree
theorem n6Spine01923_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01923Box n6Spine01923Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01903_ok n6Spine01922_ok

def n6Spine01963Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01963Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine01923Tree n6Spine01962Tree
theorem n6Spine01963_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01963Box n6Spine01963Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01923_ok n6Spine01962_ok

def n6Spine01964Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine01964Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine01902Tree n6Spine01963Tree
theorem n6Spine01964_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine01964Box n6Spine01964Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine01902_ok n6Spine01963_ok

def n6Spine02032Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨2890133, 7189632⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩
def n6Spine02032Tree : CellTree5To9 :=
  .split 2 ⟨35, 4096⟩ n6Chunk02039Tree n6Chunk02040Tree
theorem n6Spine02032_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02032Box n6Spine02032Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk02039_ok n6Chunk02040_ok

def n6Spine02033Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩
def n6Spine02033Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩ n6Spine02032Tree n6Chunk02041Tree
theorem n6Spine02033_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02033Box n6Spine02033Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02032_ok n6Chunk02041_ok

def n6Spine02034Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩
def n6Spine02034Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Spine02031Tree n6Spine02033Tree
theorem n6Spine02034_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02034Box n6Spine02034Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02031_ok n6Spine02033_ok

def n6Spine02039Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine02039Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Spine02034Tree n6Spine02038Tree
theorem n6Spine02039_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02039Box n6Spine02039Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02034_ok n6Spine02038_ok

def n6Spine02043Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine02043Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine02039Tree n6Spine02042Tree
theorem n6Spine02043_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02043Box n6Spine02043Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02039_ok n6Spine02042_ok

def n6Spine02051Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine02051Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine02043Tree n6Spine02050Tree
theorem n6Spine02051_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02051Box n6Spine02051Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02043_ok n6Spine02050_ok

def n6Spine02072Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine02072Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine02051Tree n6Spine02071Tree
theorem n6Spine02072_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02072Box n6Spine02072Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02051_ok n6Spine02071_ok

def n6Spine02073Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine02073Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02029Tree n6Spine02072Tree
theorem n6Spine02073_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02073Box n6Spine02073Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02029_ok n6Spine02072_ok

def n6Spine02074Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine02074Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine01964Tree n6Spine02073Tree
theorem n6Spine02074_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02074Box n6Spine02074Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine01964_ok n6Spine02073_ok

def n6Spine02150Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨31, 2048⟩, ⟨17, 1024⟩⟩
def n6Spine02150Tree : CellTree5To9 :=
  .split 0 ⟨14249327, 35948160⟩ n6Chunk02159Tree n6Chunk02160Tree
theorem n6Spine02150_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02150Box n6Spine02150Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk02159_ok n6Chunk02160_ok

def n6Spine02151Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02151Tree : CellTree5To9 :=
  .split 2 ⟨31, 2048⟩ n6Spine02149Tree n6Spine02150Tree
theorem n6Spine02151_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02151Box n6Spine02151Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02149_ok n6Spine02150_ok

def n6Spine02152Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02152Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Spine02144Tree n6Spine02151Tree
theorem n6Spine02152_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02152Box n6Spine02152Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02144_ok n6Spine02151_ok

def n6Spine02153Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02153Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine02131Tree n6Spine02152Tree
theorem n6Spine02153_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02153Box n6Spine02153Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02131_ok n6Spine02152_ok

def n6Spine02168Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02168Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine02153Tree n6Spine02167Tree
theorem n6Spine02168_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02168Box n6Spine02168Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02153_ok n6Spine02167_ok

def n6Spine02169Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02169Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine02116Tree n6Spine02168Tree
theorem n6Spine02169_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02169Box n6Spine02169Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02116_ok n6Spine02168_ok

def n6Spine02231Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02231Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02169Tree n6Spine02230Tree
theorem n6Spine02231_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02231Box n6Spine02231Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02169_ok n6Spine02230_ok

def n6Spine02270Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨3, 512⟩, ⟨7, 1024⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02270Tree : CellTree5To9 :=
  .split 2 ⟨31, 2048⟩ n6Chunk02279Tree n6Chunk02280Tree
theorem n6Spine02270_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02270Box n6Spine02270Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk02279_ok n6Chunk02280_ok

def n6Spine02272Box : CellBox5To9 :=
  ⟨⟨7275667, 17974080⟩, ⟨461021, 1123380⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02272Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩ n6Spine02270Tree n6Spine02271Tree
theorem n6Spine02272_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02272Box n6Spine02272Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02270_ok n6Spine02271_ok

def n6Spine02273Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02273Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine02269Tree n6Spine02272Tree
theorem n6Spine02273_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02273Box n6Spine02273Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02269_ok n6Spine02272_ok

def n6Spine02277Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02277Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine02273Tree n6Spine02276Tree
theorem n6Spine02277_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02277Box n6Spine02277Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02273_ok n6Spine02276_ok

def n6Spine02278Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02278Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine02266Tree n6Spine02277Tree
theorem n6Spine02278_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02278Box n6Spine02278Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02266_ok n6Spine02277_ok

def n6Spine02279Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02279Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02255Tree n6Spine02278Tree
theorem n6Spine02279_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02279Box n6Spine02279Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02255_ok n6Spine02278_ok

def n6Spine02280Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02280Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine02231Tree n6Spine02279Tree
theorem n6Spine02280_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02280Box n6Spine02280Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02231_ok n6Spine02279_ok

def n6Spine02281Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine02281Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine02074Tree n6Spine02280Tree
theorem n6Spine02281_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02281Box n6Spine02281Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02074_ok n6Spine02280_ok

def n6Spine02384Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine02384Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine02281Tree n6Spine02383Tree
theorem n6Spine02384_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02384Box n6Spine02384Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02281_ok n6Spine02383_ok

def n6Spine02385Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine02385Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine01779Tree n6Spine02384Tree
theorem n6Spine02385_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02385Box n6Spine02385Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine01779_ok n6Spine02384_ok

def n6Spine02395Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine02395Tree : CellTree5To9 :=
  .split 1 ⟨19, 2048⟩ n6Spine02393Tree n6Spine02394Tree
theorem n6Spine02395_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02395Box n6Spine02395Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02393_ok n6Spine02394_ok

def n6Spine02399Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine02399Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine02395Tree n6Spine02398Tree
theorem n6Spine02399_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02399Box n6Spine02399Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02395_ok n6Spine02398_ok

def n6Spine02400Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02400Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine02392Tree n6Spine02399Tree
theorem n6Spine02400_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02400Box n6Spine02400Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02392_ok n6Spine02399_ok

def n6Spine02416Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02416Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Spine02400Tree n6Spine02415Tree
theorem n6Spine02416_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02416Box n6Spine02416Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02400_ok n6Spine02415_ok

def n6Spine02448Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02448Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02416Tree n6Spine02447Tree
theorem n6Spine02448_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02448Box n6Spine02448Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02416_ok n6Spine02447_ok

def n6Spine02512Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine02512Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine02448Tree n6Spine02511Tree
theorem n6Spine02512_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02512Box n6Spine02512Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02448_ok n6Spine02511_ok

def n6Spine02515Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine02515Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Spine02513Tree n6Spine02514Tree
theorem n6Spine02515_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02515Box n6Spine02515Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02513_ok n6Spine02514_ok

def n6Spine02519Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨7, 512⟩, ⟨17, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine02519Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine02515Tree n6Spine02518Tree
theorem n6Spine02519_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02519Box n6Spine02519Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02515_ok n6Spine02518_ok

def n6Spine02523Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine02523Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Spine02519Tree n6Spine02522Tree
theorem n6Spine02523_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02523Box n6Spine02523Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02519_ok n6Spine02522_ok

def n6Spine02535Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02535Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine02523Tree n6Spine02534Tree
theorem n6Spine02535_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02535Box n6Spine02535Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02523_ok n6Spine02534_ok

def n6Spine02556Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02556Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02535Tree n6Spine02555Tree
theorem n6Spine02556_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02556Box n6Spine02556Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02535_ok n6Spine02555_ok

def n6Spine02601Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine02601Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine02556Tree n6Spine02600Tree
theorem n6Spine02601_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02601Box n6Spine02601Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02556_ok n6Spine02600_ok

def n6Spine02602Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine02602Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine02512Tree n6Spine02601Tree
theorem n6Spine02602_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02602Box n6Spine02602Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02512_ok n6Spine02601_ok

def n6Spine02632Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨23, 1024⟩, ⟨13, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine02632Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk02639Tree n6Chunk02640Tree
theorem n6Spine02632_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02632Box n6Spine02632Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk02639_ok n6Chunk02640_ok

def n6Spine02633Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine02633Tree : CellTree5To9 :=
  .split 1 ⟨23, 1024⟩ n6Spine02631Tree n6Spine02632Tree
theorem n6Spine02633_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02633Box n6Spine02633Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02631_ok n6Spine02632_ok

def n6Spine02637Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine02637Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine02633Tree n6Spine02636Tree
theorem n6Spine02637_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02637Box n6Spine02637Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02633_ok n6Spine02636_ok

def n6Spine02645Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02645Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine02637Tree n6Spine02644Tree
theorem n6Spine02645_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02645Box n6Spine02645Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02637_ok n6Spine02644_ok

def n6Spine02656Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02656Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Spine02645Tree n6Spine02655Tree
theorem n6Spine02656_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02656Box n6Spine02656Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02645_ok n6Spine02655_ok

def n6Spine02657Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine02657Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02630Tree n6Spine02656Tree
theorem n6Spine02657_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02657Box n6Spine02657Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02630_ok n6Spine02656_ok

def n6Spine02711Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine02711Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine02657Tree n6Spine02710Tree
theorem n6Spine02711_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02711Box n6Spine02711Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02657_ok n6Spine02710_ok

def n6Spine02712Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine02712Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine02602Tree n6Spine02711Tree
theorem n6Spine02712_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02712Box n6Spine02712Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02602_ok n6Spine02711_ok

def n6Spine02753Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine02753Tree : CellTree5To9 :=
  .split 1 ⟨19, 2048⟩ n6Spine02751Tree n6Spine02752Tree
theorem n6Spine02753_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02753Box n6Spine02753Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02751_ok n6Spine02752_ok

def n6Spine02757Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine02757Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine02753Tree n6Spine02756Tree
theorem n6Spine02757_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02757Box n6Spine02757Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02753_ok n6Spine02756_ok

def n6Spine02758Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨11, 1024⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine02758Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine02750Tree n6Spine02757Tree
theorem n6Spine02758_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02758Box n6Spine02758Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02750_ok n6Spine02757_ok

def n6Spine02773Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine02773Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Spine02758Tree n6Spine02772Tree
theorem n6Spine02773_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02773Box n6Spine02773Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02758_ok n6Spine02772_ok

def n6Spine02774Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine02774Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02743Tree n6Spine02773Tree
theorem n6Spine02774_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02774Box n6Spine02774Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02743_ok n6Spine02773_ok

def n6Spine02818Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine02818Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine02774Tree n6Spine02817Tree
theorem n6Spine02818_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02818Box n6Spine02818Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02774_ok n6Spine02817_ok

def n6Spine02870Box : CellBox5To9 :=
  ⟨⟨7074329, 17974080⟩, ⟨398611, 998560⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02870Tree : CellTree5To9 :=
  .split 2 ⟨31, 2048⟩ n6Chunk02879Tree n6Chunk02880Tree
theorem n6Spine02870_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02870Box n6Spine02870Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk02879_ok n6Chunk02880_ok

def n6Spine02871Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨7, 512⟩, ⟨17, 1024⟩⟩
def n6Spine02871Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine02869Tree n6Spine02870Tree
theorem n6Spine02871_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02871Box n6Spine02871Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02869_ok n6Spine02870_ok

def n6Spine02873Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨17, 1024⟩, ⟨5, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02873Tree : CellTree5To9 :=
  .split 2 ⟨17, 1024⟩ n6Spine02871Tree n6Spine02872Tree
theorem n6Spine02873_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02873Box n6Spine02873Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02871_ok n6Spine02872_ok

def n6Spine02874Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02874Tree : CellTree5To9 :=
  .split 1 ⟨17, 1024⟩ n6Spine02868Tree n6Spine02873Tree
theorem n6Spine02874_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02874Box n6Spine02874Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02868_ok n6Spine02873_ok

def n6Spine02885Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨7, 512⟩, ⟨5, 256⟩⟩
def n6Spine02885Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02874Tree n6Spine02884Tree
theorem n6Spine02885_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02885Box n6Spine02885Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02874_ok n6Spine02884_ok

def n6Spine02886Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine02886Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine02861Tree n6Spine02885Tree
theorem n6Spine02886_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02886Box n6Spine02886Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02861_ok n6Spine02885_ok

def n6Spine02887Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine02887Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine02818Tree n6Spine02886Tree
theorem n6Spine02887_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02887Box n6Spine02887Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02818_ok n6Spine02886_ok

def n6Spine02954Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine02954Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine02887Tree n6Spine02953Tree
theorem n6Spine02954_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02954Box n6Spine02954Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02887_ok n6Spine02953_ok

def n6Spine02991Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨2890133, 7189632⟩, ⟨23, 1024⟩, ⟨13, 512⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩
def n6Spine02991Tree : CellTree5To9 :=
  .split 2 ⟨35, 4096⟩ n6Chunk02999Tree n6Chunk03000Tree
theorem n6Spine02991_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02991Box n6Spine02991Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk02999_ok n6Chunk03000_ok

def n6Spine02992Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨23, 1024⟩, ⟨13, 512⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩
def n6Spine02992Tree : CellTree5To9 :=
  .split 0 ⟨2890133, 7189632⟩ n6Spine02991Tree n6Chunk03001Tree
theorem n6Spine02992_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02992Box n6Spine02992Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02991_ok n6Chunk03001_ok

def n6Spine02994Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨23, 1024⟩, ⟨13, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine02994Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Spine02992Tree n6Spine02993Tree
theorem n6Spine02994_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02994Box n6Spine02994Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02992_ok n6Spine02993_ok

def n6Spine02995Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine02995Tree : CellTree5To9 :=
  .split 1 ⟨23, 1024⟩ n6Spine02990Tree n6Spine02994Tree
theorem n6Spine02995_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02995Box n6Spine02995Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02990_ok n6Spine02994_ok

def n6Spine02999Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine02999Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine02995Tree n6Spine02998Tree
theorem n6Spine02999_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine02999Box n6Spine02999Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02995_ok n6Spine02998_ok

def n6Spine03009Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine03009Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine02999Tree n6Spine03008Tree
theorem n6Spine03009_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03009Box n6Spine03009Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02999_ok n6Spine03008_ok

def n6Spine03012Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine03012Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Spine03009Tree n6Spine03011Tree
theorem n6Spine03012_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03012Box n6Spine03012Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03009_ok n6Spine03011_ok

def n6Spine03013Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine03013Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine02989Tree n6Spine03012Tree
theorem n6Spine03013_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03013Box n6Spine03013Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine02989_ok n6Spine03012_ok

def n6Spine03068Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine03068Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine03013Tree n6Spine03067Tree
theorem n6Spine03068_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03068Box n6Spine03068Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03013_ok n6Spine03067_ok

def n6Spine03097Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03097Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine03068Tree n6Spine03096Tree
theorem n6Spine03097_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03097Box n6Spine03097Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03068_ok n6Spine03096_ok

def n6Spine03098Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03098Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine02954Tree n6Spine03097Tree
theorem n6Spine03098_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03098Box n6Spine03098Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02954_ok n6Spine03097_ok

def n6Spine03099Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03099Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine02712Tree n6Spine03098Tree
theorem n6Spine03099_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03099Box n6Spine03099Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine02712_ok n6Spine03098_ok

def n6Spine03100Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03100Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine02385Tree n6Spine03099Tree
theorem n6Spine03100_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03100Box n6Spine03100Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine02385_ok n6Spine03099_ok

def n6Spine03112Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨19, 512⟩, ⟨11, 256⟩⟩
def n6Spine03112Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Chunk03119Tree n6Chunk03120Tree
theorem n6Spine03112_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03112Box n6Spine03112Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Chunk03119_ok n6Chunk03120_ok

def n6Spine03113Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 32⟩, ⟨11, 256⟩⟩
def n6Spine03113Tree : CellTree5To9 :=
  .split 2 ⟨19, 512⟩ n6Spine03111Tree n6Spine03112Tree
theorem n6Spine03113_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03113Box n6Spine03113Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03111_ok n6Spine03112_ok

def n6Spine03114Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 32⟩, ⟨11, 256⟩⟩
def n6Spine03114Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03110Tree n6Spine03113Tree
theorem n6Spine03114_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03114Box n6Spine03114Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03110_ok n6Spine03113_ok

def n6Spine03115Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 32⟩, ⟨11, 256⟩⟩
def n6Spine03115Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine03107Tree n6Spine03114Tree
theorem n6Spine03115_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03115Box n6Spine03115Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03107_ok n6Spine03114_ok

def n6Spine03131Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n6Spine03131Tree : CellTree5To9 :=
  .split 2 ⟨11, 256⟩ n6Spine03115Tree n6Spine03130Tree
theorem n6Spine03131_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03131Box n6Spine03131Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03115_ok n6Spine03130_ok

def n6Spine03163Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩
def n6Spine03163Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine03131Tree n6Spine03162Tree
theorem n6Spine03163_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03163Box n6Spine03163Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03131_ok n6Spine03162_ok

def n6Spine03234Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨7074329, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨17, 256⟩, ⟨5, 64⟩⟩
def n6Spine03234Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Spine03231Tree n6Spine03233Tree
theorem n6Spine03234_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03234Box n6Spine03234Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03231_ok n6Spine03233_ok

def n6Spine03240Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨17, 256⟩, ⟨5, 64⟩⟩
def n6Spine03240Tree : CellTree5To9 :=
  .split 0 ⟨7074329, 17974080⟩ n6Spine03234Tree n6Spine03239Tree
theorem n6Spine03240_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03240Box n6Spine03240Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03234_ok n6Spine03239_ok

def n6Spine03248Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨17, 256⟩, ⟨5, 64⟩⟩
def n6Spine03248Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03240Tree n6Spine03247Tree
theorem n6Spine03248_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03248Box n6Spine03248Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03240_ok n6Spine03247_ok

def n6Spine03249Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨398611, 998560⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine03249Tree : CellTree5To9 :=
  .split 2 ⟨17, 256⟩ n6Spine03230Tree n6Spine03248Tree
theorem n6Spine03249_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03249Box n6Spine03249Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03230_ok n6Spine03248_ok

def n6Spine03264Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine03264Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine03249Tree n6Spine03263Tree
theorem n6Spine03264_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03264Box n6Spine03264Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03249_ok n6Spine03263_ok

def n6Spine03265Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩
def n6Spine03265Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine03220Tree n6Spine03264Tree
theorem n6Spine03265_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03265Box n6Spine03265Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03220_ok n6Spine03264_ok

def n6Spine03266Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine03266Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n6Spine03163Tree n6Spine03265Tree
theorem n6Spine03266_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03266Box n6Spine03266Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03163_ok n6Spine03265_ok

def n6Spine03351Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨7275667, 17974080⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨23, 256⟩⟩
def n6Spine03351Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩ n6Chunk03359Tree n6Chunk03360Tree
theorem n6Spine03351_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03351Box n6Spine03351Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk03359_ok n6Chunk03360_ok

def n6Spine03352Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨23, 256⟩⟩
def n6Spine03352Tree : CellTree5To9 :=
  .split 0 ⟨7275667, 17974080⟩ n6Spine03351Tree n6Chunk03361Tree
theorem n6Spine03352_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03352Box n6Spine03352Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03351_ok n6Chunk03361_ok

def n6Spine03355Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine03355Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩ n6Spine03352Tree n6Spine03354Tree
theorem n6Spine03355_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03355Box n6Spine03355Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03352_ok n6Spine03354_ok

def n6Spine03356Box : CellBox5To9 :=
  ⟨⟨398611, 998560⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine03356Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03350Tree n6Spine03355Tree
theorem n6Spine03356_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03356Box n6Spine03356Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03350_ok n6Spine03355_ok

def n6Spine03357Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine03357Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩ n6Spine03343Tree n6Spine03356Tree
theorem n6Spine03357_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03357Box n6Spine03357Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03343_ok n6Spine03356_ok

def n6Spine03358Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine03358Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine03357Tree n6Chunk03365Tree
theorem n6Spine03358_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03358Box n6Spine03358Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03357_ok n6Chunk03365_ok

def n6Spine03359Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine03359Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine03330Tree n6Spine03358Tree
theorem n6Spine03359_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03359Box n6Spine03359Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03330_ok n6Spine03358_ok

def n6Spine03360Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine03360Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine03266Tree n6Spine03359Tree
theorem n6Spine03360_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03360Box n6Spine03360Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03266_ok n6Spine03359_ok

def n6Spine03449Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine03449Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine03360Tree n6Spine03448Tree
theorem n6Spine03449_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03449Box n6Spine03449Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03360_ok n6Spine03448_ok

def n6Spine03450Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine03450Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine03100Tree n6Spine03449Tree
theorem n6Spine03450_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03450Box n6Spine03450Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03100_ok n6Spine03449_ok

def n6Spine03476Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03476Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine03473Tree n6Spine03475Tree
theorem n6Spine03476_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03476Box n6Spine03476Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03473_ok n6Spine03475_ok

def n6Spine03477Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03477Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine03476Tree n6Chunk03483Tree
theorem n6Spine03477_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03477Box n6Spine03477Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03476_ok n6Chunk03483_ok

def n6Spine03478Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03478Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine03468Tree n6Spine03477Tree
theorem n6Spine03478_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03478Box n6Spine03478Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03468_ok n6Spine03477_ok

def n6Spine03486Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine03486Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine03478Tree n6Spine03485Tree
theorem n6Spine03486_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03486Box n6Spine03486Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03478_ok n6Spine03485_ok

def n6Spine03487Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine03487Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine03450Tree n6Spine03486Tree
theorem n6Spine03487_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03487Box n6Spine03487Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03450_ok n6Spine03486_ok

def n6Spine03489Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine03489Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine03487Tree n6Spine03488Tree
theorem n6Spine03489_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03489Box n6Spine03489Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03487_ok n6Spine03488_ok

def n6Spine03496Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine03496Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine03489Tree n6Spine03495Tree
theorem n6Spine03496_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03496Box n6Spine03496Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03489_ok n6Spine03495_ok

def n6Spine03592Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨25, 2048⟩⟩
def n6Spine03592Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03599Tree n6Chunk03600Tree
theorem n6Spine03592_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03592Box n6Spine03592Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Chunk03599_ok n6Chunk03600_ok

def n6Spine03594Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine03594Tree : CellTree5To9 :=
  .split 2 ⟨25, 2048⟩ n6Spine03592Tree n6Spine03593Tree
theorem n6Spine03594_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03594Box n6Spine03594Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03592_ok n6Spine03593_ok

def n6Spine03596Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine03596Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03594Tree n6Spine03595Tree
theorem n6Spine03596_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03596Box n6Spine03596Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03594_ok n6Spine03595_ok

def n6Spine03597Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine03597Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03591Tree n6Spine03596Tree
theorem n6Spine03597_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03597Box n6Spine03597Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03591_ok n6Spine03596_ok

def n6Spine03598Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine03598Tree : CellTree5To9 :=
  .split 2 ⟨11, 1024⟩ n6Spine03590Tree n6Spine03597Tree
theorem n6Spine03598_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03598Box n6Spine03598Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03590_ok n6Spine03597_ok

def n6Spine03605Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine03605Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03598Tree n6Spine03604Tree
theorem n6Spine03605_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03605Box n6Spine03605Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03598_ok n6Spine03604_ok

def n6Spine03633Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨7, 512⟩⟩
def n6Spine03633Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine03605Tree n6Spine03632Tree
theorem n6Spine03633_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03633Box n6Spine03633Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03605_ok n6Spine03632_ok

def n6Spine03680Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩
def n6Spine03680Tree : CellTree5To9 :=
  .split 2 ⟨7, 512⟩ n6Spine03633Tree n6Spine03679Tree
theorem n6Spine03680_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03680Box n6Spine03680Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03633_ok n6Spine03679_ok

def n6Spine03712Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine03712Tree : CellTree5To9 :=
  .split 2 ⟨23, 1024⟩ n6Chunk03719Tree n6Chunk03720Tree
theorem n6Spine03712_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03712Box n6Spine03712Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk03719_ok n6Chunk03720_ok

def n6Spine03714Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine03714Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03712Tree n6Spine03713Tree
theorem n6Spine03714_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03714Box n6Spine03714Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03712_ok n6Spine03713_ok

def n6Spine03718Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨13, 512⟩⟩
def n6Spine03718Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03714Tree n6Spine03717Tree
theorem n6Spine03718_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03718Box n6Spine03718Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03714_ok n6Spine03717_ok

def n6Spine03726Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine03726Tree : CellTree5To9 :=
  .split 2 ⟨13, 512⟩ n6Spine03718Tree n6Spine03725Tree
theorem n6Spine03726_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03726Box n6Spine03726Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03718_ok n6Spine03725_ok

def n6Spine03740Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine03740Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03726Tree n6Spine03739Tree
theorem n6Spine03740_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03740Box n6Spine03740Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03726_ok n6Spine03739_ok

def n6Spine03741Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine03741Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine03711Tree n6Spine03740Tree
theorem n6Spine03741_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03741Box n6Spine03741Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03711_ok n6Spine03740_ok

def n6Spine03742Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03742Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine03680Tree n6Spine03741Tree
theorem n6Spine03742_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03742Box n6Spine03742Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03680_ok n6Spine03741_ok

def n6Spine03743Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03743Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine03583Tree n6Spine03742Tree
theorem n6Spine03743_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03743Box n6Spine03743Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03583_ok n6Spine03742_ok

def n6Spine03835Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨5, 256⟩, ⟨13, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03835Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine03831Tree n6Spine03834Tree
theorem n6Spine03835_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03835Box n6Spine03835Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03831_ok n6Spine03834_ok

def n6Spine03838Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03838Tree : CellTree5To9 :=
  .split 1 ⟨13, 512⟩ n6Spine03835Tree n6Spine03837Tree
theorem n6Spine03838_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03838Box n6Spine03838Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03835_ok n6Spine03837_ok

def n6Spine03842Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03842Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03838Tree n6Spine03841Tree
theorem n6Spine03842_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03842Box n6Spine03842Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine03838_ok n6Spine03841_ok

def n6Spine03843Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine03843Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine03828Tree n6Spine03842Tree
theorem n6Spine03843_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03843Box n6Spine03843Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03828_ok n6Spine03842_ok

def n6Spine03844Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine03844Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine03808Tree n6Spine03843Tree
theorem n6Spine03844_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03844Box n6Spine03844Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03808_ok n6Spine03843_ok

def n6Spine03969Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨5, 256⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03969Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Spine03951Tree n6Spine03968Tree
theorem n6Spine03969_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03969Box n6Spine03969Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03951_ok n6Spine03968_ok

def n6Spine03970Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03970Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine03922Tree n6Spine03969Tree
theorem n6Spine03970_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03970Box n6Spine03970Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03922_ok n6Spine03969_ok

def n6Spine03971Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03971Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine03844Tree n6Spine03970Tree
theorem n6Spine03971_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03971Box n6Spine03971Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03844_ok n6Spine03970_ok

def n6Spine03972Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03972Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine03743Tree n6Spine03971Tree
theorem n6Spine03972_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03972Box n6Spine03972Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine03743_ok n6Spine03971_ok

def n6Spine04073Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨23, 256⟩, ⟨13, 128⟩⟩
def n6Spine04073Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine04071Tree n6Spine04072Tree
theorem n6Spine04073_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04073Box n6Spine04073Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine04071_ok n6Spine04072_ok

def n6Spine04074Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine04074Tree : CellTree5To9 :=
  .split 2 ⟨23, 256⟩ n6Spine04068Tree n6Spine04073Tree
theorem n6Spine04074_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04074Box n6Spine04074Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04068_ok n6Spine04073_ok

def n6Spine04082Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine04082Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine04074Tree n6Spine04081Tree
theorem n6Spine04082_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04082Box n6Spine04082Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04074_ok n6Spine04081_ok

def n6Spine04093Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩
def n6Spine04093Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04082Tree n6Spine04092Tree
theorem n6Spine04093_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04093Box n6Spine04093Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine04082_ok n6Spine04092_ok

def n6Spine04110Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04110Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine04093Tree n6Spine04109Tree
theorem n6Spine04110_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04110Box n6Spine04110Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04093_ok n6Spine04109_ok

def n6Spine04135Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04135Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine04110Tree n6Spine04134Tree
theorem n6Spine04135_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04135Box n6Spine04135Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04110_ok n6Spine04134_ok

def n6Spine04136Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04136Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine04064Tree n6Spine04135Tree
theorem n6Spine04136_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04136Box n6Spine04136Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04064_ok n6Spine04135_ok

def n6Spine04191Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04191Tree : CellTree5To9 :=
  .split 1 ⟨11, 1024⟩ n6Spine04190Tree n6Chunk04200Tree
theorem n6Spine04191_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04191Box n6Spine04191Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04190_ok n6Chunk04200_ok

def n6Spine04193Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04193Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine04191Tree n6Spine04192Tree
theorem n6Spine04193_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04193Box n6Spine04193Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine04191_ok n6Spine04192_ok

def n6Spine04194Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨7, 512⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04194Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine04189Tree n6Spine04193Tree
theorem n6Spine04194_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04194Box n6Spine04194Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04189_ok n6Spine04193_ok

def n6Spine04201Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04201Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine04194Tree n6Spine04200Tree
theorem n6Spine04201_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04201Box n6Spine04201Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04194_ok n6Spine04200_ok

def n6Spine04207Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04207Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine04201Tree n6Spine04206Tree
theorem n6Spine04207_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04207Box n6Spine04207Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04201_ok n6Spine04206_ok

def n6Spine04208Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04208Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine04182Tree n6Spine04207Tree
theorem n6Spine04208_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04208Box n6Spine04208Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04182_ok n6Spine04207_ok

def n6Spine04209Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04209Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine04136Tree n6Spine04208Tree
theorem n6Spine04209_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04209Box n6Spine04209Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04136_ok n6Spine04208_ok

def n6Spine04210Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04210Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine03972Tree n6Spine04209Tree
theorem n6Spine04210_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04210Box n6Spine04210Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine03972_ok n6Spine04209_ok

def n6Spine04235Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04235Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04210Tree n6Spine04234Tree
theorem n6Spine04235_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04235Box n6Spine04235Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04210_ok n6Spine04234_ok

def n6Spine04245Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04245Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04235Tree n6Spine04244Tree
theorem n6Spine04245_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04245Box n6Spine04245Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04235_ok n6Spine04244_ok

def n6Spine04253Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04253Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine04245Tree n6Spine04252Tree
theorem n6Spine04253_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04253Box n6Spine04253Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04245_ok n6Spine04252_ok

def n6Spine04312Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine04312Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04311Tree n6Chunk04320Tree
theorem n6Spine04312_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04312Box n6Spine04312Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine04311_ok n6Chunk04320_ok

def n6Spine04317Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨7, 512⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04317Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine04312Tree n6Spine04316Tree
theorem n6Spine04317_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04317Box n6Spine04317Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04312_ok n6Spine04316_ok

def n6Spine04318Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨5, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04318Tree : CellTree5To9 :=
  .split 1 ⟨7, 512⟩ n6Spine04310Tree n6Spine04317Tree
theorem n6Spine04318_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04318Box n6Spine04318Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04310_ok n6Spine04317_ok

def n6Spine04324Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine04324Tree : CellTree5To9 :=
  .split 1 ⟨5, 256⟩ n6Spine04318Tree n6Spine04323Tree
theorem n6Spine04324_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04324Box n6Spine04324Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04318_ok n6Spine04323_ok

def n6Spine04366Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04366Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Spine04324Tree n6Spine04365Tree
theorem n6Spine04366_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04366Box n6Spine04366Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04324_ok n6Spine04365_ok

def n6Spine04367Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04367Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine04303Tree n6Spine04366Tree
theorem n6Spine04367_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04367Box n6Spine04367Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04303_ok n6Spine04366_ok

def n6Spine04431Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩
def n6Spine04431Tree : CellTree5To9 :=
  .split 0 ⟨798035, 1797408⟩ n6Spine04429Tree n6Spine04430Tree
theorem n6Spine04431_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04431Box n6Spine04431Tree = true :=
  n6_split_ax0 rfl rfl rfl rfl rfl n6Spine04429_ok n6Spine04430_ok

def n6Spine04432Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04432Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Spine04428Tree n6Spine04431Tree
theorem n6Spine04432_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04432Box n6Spine04432Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04428_ok n6Spine04431_ok

def n6Spine04433Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine04433Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine04426Tree n6Spine04432Tree
theorem n6Spine04433_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04433Box n6Spine04433Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04426_ok n6Spine04432_ok

def n6Spine04434Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04434Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine04411Tree n6Spine04433Tree
theorem n6Spine04434_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04434Box n6Spine04434Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04411_ok n6Spine04433_ok

def n6Spine04478Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04478Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine04434Tree n6Spine04477Tree
theorem n6Spine04478_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04478Box n6Spine04478Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04434_ok n6Spine04477_ok

def n6Spine04479Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04479Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine04367Tree n6Spine04478Tree
theorem n6Spine04479_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04479Box n6Spine04479Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04367_ok n6Spine04478_ok

def n6Spine04496Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04496Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04479Tree n6Spine04495Tree
theorem n6Spine04496_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04496Box n6Spine04496Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04479_ok n6Spine04495_ok

def n6Spine04525Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04525Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04496Tree n6Spine04524Tree
theorem n6Spine04525_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04525Box n6Spine04525Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04496_ok n6Spine04524_ok

def n6Spine04533Box : CellBox5To9 :=
  ⟨⟨648251, 1497840⟩, ⟨1022711, 2246760⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04533Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine04525Tree n6Spine04532Tree
theorem n6Spine04533_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04533Box n6Spine04533Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04525_ok n6Spine04532_ok

def n6Spine04615Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04615Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine04552Tree n6Spine04614Tree
theorem n6Spine04615_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04615Box n6Spine04615Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04552_ok n6Spine04614_ok

def n6Spine04628Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04628Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04615Tree n6Spine04627Tree
theorem n6Spine04628_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04628Box n6Spine04628Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04615_ok n6Spine04627_ok

def n6Spine04659Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04659Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04628Tree n6Spine04658Tree
theorem n6Spine04659_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04659Box n6Spine04659Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04628_ok n6Spine04658_ok

def n6Spine04667Box : CellBox5To9 :=
  ⟨⟨1022711, 2246760⟩, ⟨2146091, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04667Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine04659Tree n6Spine04666Tree
theorem n6Spine04667_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04667Box n6Spine04667Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04659_ok n6Spine04666_ok

def n6Spine04674Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04674Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Chunk04679Tree n6Spine04673Tree
theorem n6Spine04674_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04674Box n6Spine04674Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Chunk04679_ok n6Spine04673_ok

def n6Spine04675Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine04675Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine04670Tree n6Spine04674Tree
theorem n6Spine04675_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04675Box n6Spine04675Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04670_ok n6Spine04674_ok

def n6Spine04706Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04706Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine04675Tree n6Spine04705Tree
theorem n6Spine04706_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04706Box n6Spine04706Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04675_ok n6Spine04705_ok

def n6Spine04718Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04718Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04706Tree n6Spine04717Tree
theorem n6Spine04718_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04718Box n6Spine04718Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04706_ok n6Spine04717_ok

def n6Spine04739Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04739Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04718Tree n6Spine04738Tree
theorem n6Spine04739_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04739Box n6Spine04739Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04718_ok n6Spine04738_ok

def n6Spine04747Box : CellBox5To9 :=
  ⟨⟨2146091, 4493520⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04747Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine04739Tree n6Spine04746Tree
theorem n6Spine04747_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04747Box n6Spine04747Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04739_ok n6Spine04746_ok

def n6Spine04790Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n6Spine04790Tree : CellTree5To9 :=
  .split 2 ⟨5, 16⟩ n6Spine04789Tree n6Chunk04800Tree
theorem n6Spine04790_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04790Box n6Spine04790Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04789_ok n6Chunk04800_ok

def n6Spine04794Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n6Spine04794Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04790Tree n6Spine04793Tree
theorem n6Spine04794_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04794Box n6Spine04794Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04790_ok n6Spine04793_ok

def n6Spine04795Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04795Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04779Tree n6Spine04794Tree
theorem n6Spine04795_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04795Box n6Spine04795Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04779_ok n6Spine04794_ok

def n6Spine04803Box : CellBox5To9 :=
  ⟨⟨1, 2⟩, ⟨2347429, 4493520⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04803Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine04795Tree n6Spine04802Tree
theorem n6Spine04803_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04803Box n6Spine04803Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04795_ok n6Spine04802_ok

def n6Spine04907Box : CellBox5To9 :=
  ⟨⟨849589, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04907Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine04906Tree n6Chunk04920Tree
theorem n6Spine04907_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04907Box n6Spine04907Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04906_ok n6Chunk04920_ok

def n6Spine04909Box : CellBox5To9 :=
  ⟨⟨849589, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine04909Tree : CellTree5To9 :=
  .split 1 ⟨1, 128⟩ n6Spine04907Tree n6Spine04908Tree
theorem n6Spine04909_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04909Box n6Spine04909Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04907_ok n6Spine04908_ok

def n6Spine04910Box : CellBox5To9 :=
  ⟨⟨849589, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04910Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine04905Tree n6Spine04909Tree
theorem n6Spine04910_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04910Box n6Spine04910Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04905_ok n6Spine04909_ok

def n6Spine04922Box : CellBox5To9 :=
  ⟨⟨849589, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine04922Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Spine04910Tree n6Spine04921Tree
theorem n6Spine04922_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04922Box n6Spine04922Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04910_ok n6Spine04921_ok

def n6Spine04929Box : CellBox5To9 :=
  ⟨⟨849589, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04929Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine04922Tree n6Spine04928Tree
theorem n6Spine04929_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04929Box n6Spine04929Tree = true :=
  n6_split_ax2 rfl rfl rfl rfl rfl n6Spine04922_ok n6Spine04928_ok

def n6Spine04940Box : CellBox5To9 :=
  ⟨⟨849589, 1497840⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine04940Tree : CellTree5To9 :=
  .split 1 ⟨1, 8⟩ n6Spine04929Tree n6Spine04939Tree
theorem n6Spine04940_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine04940Box n6Spine04940Tree = true :=
  n6_split_ax1 rfl rfl rfl rfl rfl n6Spine04929_ok n6Spine04939_ok

def n6Panel00Box : CellBox5To9 := n6Spine00051Box
def n6Panel00Tree : CellTree5To9 := n6Spine00051Tree
theorem n6Panel00_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel00Box n6Panel00Tree = true :=
  n6Spine00051_ok

def n6Panel01Box : CellBox5To9 := n6Spine00415Box
def n6Panel01Tree : CellTree5To9 := n6Spine00415Tree
theorem n6Panel01_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel01Box n6Panel01Tree = true :=
  n6Spine00415_ok

def n6Panel02Box : CellBox5To9 := n6Spine01507Box
def n6Panel02Tree : CellTree5To9 := n6Spine01507Tree
theorem n6Panel02_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel02Box n6Panel02Tree = true :=
  n6Spine01507_ok

def n6Panel03Box : CellBox5To9 := n6Spine03496Box
def n6Panel03Tree : CellTree5To9 := n6Spine03496Tree
theorem n6Panel03_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel03Box n6Panel03Tree = true :=
  n6Spine03496_ok

def n6Panel04Box : CellBox5To9 := n6Spine04253Box
def n6Panel04Tree : CellTree5To9 := n6Spine04253Tree
theorem n6Panel04_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel04Box n6Panel04Tree = true :=
  n6Spine04253_ok

def n6Panel05Box : CellBox5To9 := n6Spine04533Box
def n6Panel05Tree : CellTree5To9 := n6Spine04533Tree
theorem n6Panel05_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel05Box n6Panel05Tree = true :=
  n6Spine04533_ok

def n6Panel06Box : CellBox5To9 := n6Spine04667Box
def n6Panel06Tree : CellTree5To9 := n6Spine04667Tree
theorem n6Panel06_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel06Box n6Panel06Tree = true :=
  n6Spine04667_ok

def n6Panel07Box : CellBox5To9 := n6Spine04747Box
def n6Panel07Tree : CellTree5To9 := n6Spine04747Tree
theorem n6Panel07_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel07Box n6Panel07Tree = true :=
  n6Spine04747_ok

def n6Panel08Box : CellBox5To9 := n6Spine04803Box
def n6Panel08Tree : CellTree5To9 := n6Spine04803Tree
theorem n6Panel08_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel08Box n6Panel08Tree = true :=
  n6Spine04803_ok

def n6Panel09Box : CellBox5To9 := n6Spine04853Box
def n6Panel09Tree : CellTree5To9 := n6Spine04853Tree
theorem n6Panel09_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel09Box n6Panel09Tree = true :=
  n6Spine04853_ok

def n6Panel10Box : CellBox5To9 := n6Spine04899Box
def n6Panel10Tree : CellTree5To9 := n6Spine04899Tree
theorem n6Panel10_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel10Box n6Panel10Tree = true :=
  n6Spine04899_ok

def n6Panel11Box : CellBox5To9 := n6Spine04940Box
def n6Panel11Tree : CellTree5To9 := n6Spine04940Tree
theorem n6Panel11_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel11Box n6Panel11Tree = true :=
  n6Spine04940_ok

def n6Panel12Box : CellBox5To9 := n6Spine04966Box
def n6Panel12Tree : CellTree5To9 := n6Spine04966Tree
theorem n6Panel12_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel12Box n6Panel12Tree = true :=
  n6Spine04966_ok

def n6Panel13Box : CellBox5To9 := n6Spine04986Box
def n6Panel13Tree : CellTree5To9 := n6Spine04986Tree
theorem n6Panel13_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel13Box n6Panel13Tree = true :=
  n6Spine04986_ok

def n6Panel14Box : CellBox5To9 := n6Spine04997Box
def n6Panel14Tree : CellTree5To9 := n6Spine04997Tree
theorem n6Panel14_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel14Box n6Panel14Tree = true :=
  n6Spine04997_ok

def n6Panel15Box : CellBox5To9 := n6Spine05003Box
def n6Panel15Tree : CellTree5To9 := n6Spine05003Tree
theorem n6Panel15_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Panel15Box n6Panel15Tree = true :=
  n6Spine05003_ok

def n6PanelBoxes : List CellBox5To9 :=
  [n6Panel00Box,
   n6Panel01Box,
   n6Panel02Box,
   n6Panel03Box,
   n6Panel04Box,
   n6Panel05Box,
   n6Panel06Box,
   n6Panel07Box,
   n6Panel08Box,
   n6Panel09Box,
   n6Panel10Box,
   n6Panel11Box,
   n6Panel12Box,
   n6Panel13Box,
   n6Panel14Box,
   n6Panel15Box]

theorem n6PanelBoxes_cover_ok :
    checkPanelBoxesCover5To9 ⟨90088, 280845⟩ ⟨190757, 280845⟩ n6PanelBoxes = true := by
  prawitz_kernel_rfl

end BerryEsseen
