module

public import UniformTail.Multi269.Band00
public import UniformTail.Multi269.Band01
public import UniformTail.Multi269.Band02
public import UniformTail.Multi269.Band03
public import UniformTail.Multi269.Band04
public import UniformTail.Multi269.Band05
public import UniformTail.Multi269.Band06
public import UniformTail.Multi269.Band07
public import UniformTail.Multi269.Band08
public import UniformTail.Multi269.Band09
public import UniformTail.Multi269.Band10
public import UniformTail.Multi269.Band11
public import UniformTail.Multi269.Band12
public import UniformTail.Multi269.Band13
public import UniformTail.Multi269.Band14
public import UniformTail.Multi269.Band15
public import UniformTail.Multi269.Band16
public import UniformTail.Multi269.Band17
public import UniformTail.Multi269.Band18
public import UniformTail.Multi269.Band19
public import UniformTail.Multi269.Band20
public import UniformTail.Multi269.Band21
public import UniformTail.Multi269.Band22
public import UniformTail.Multi269.Band23
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Multi269
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checked {a : ProjectedCell} (member : a ∈ stripRows Windows.allWindows 269) : NoisyRowExcluded 269 a := by
  refine @excludes_from_bands [Windows.band00,Windows.band01,Windows.band02,Windows.band03,Windows.band04,Windows.band05,Windows.band06,Windows.band07,Windows.band08,Windows.band09,Windows.band10,Windows.band11,Windows.band12,Windows.band13,Windows.band14,Windows.band15,Windows.band16,Windows.band17,Windows.band18,Windows.band19,Windows.band20,Windows.band21,Windows.band22,Windows.band23] 269 ?_ a member
  intro band hb
  simp only [List.mem_cons,List.not_mem_nil] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst band; exact rows00
  · subst band; exact rows01
  · subst band; exact rows02
  · subst band; exact rows03
  · subst band; exact rows04
  · subst band; exact rows05
  · subst band; exact rows06
  · subst band; exact rows07
  · subst band; exact rows08
  · subst band; exact rows09
  · subst band; exact rows10
  · subst band; exact rows11
  · subst band; exact rows12
  · subst band; exact rows13
  · subst band; exact rows14
  · subst band; exact rows15
  · subst band; exact rows16
  · subst band; exact rows17
  · subst band; exact rows18
  · subst band; exact rows19
  · subst band; exact rows20
  · subst band; exact rows21
  · subst band; exact rows22
  · subst band; exact rows23
  · exact h.elim

#print axioms Sharp.UniformTail.Multi269.checked

end Sharp.UniformTail.Multi269
