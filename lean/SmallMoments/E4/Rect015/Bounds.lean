module

public import SmallMoments.E4.Rect015.Window
public import SmallMoments.E4.Rect015.Stage01
public import SmallMoments.E4.Rect015.Stage02
public import SmallMoments.E4.Rect015.Stage03
public import SmallMoments.E4.Rect015.Stage04
public import SmallMoments.E4.Rect015.Stage05
public import SmallMoments.E4.Rect015.Stage06
public import SmallMoments.E4.Rect015.Stage07
public import SmallMoments.E4.Rect015.Stage08
public import SmallMoments.E4.Rect015.Stage09
public import SmallMoments.E4.Rect015.Stage10
public import SmallMoments.E4.Rect015.Stage11
public import SmallMoments.E4.Rect015.Stage12

@[expose] public section
namespace Sharp.SmallMoments.Compact.Rect015

theorem cdf_bounds : TableBounds box := by
  intro P law support hg hr t
  have hd : 0 < mesh := by decide
  have hc : 0 ≤ charge := by decide
  have h0 := start_sound P charge hd
  have h1 := stage law support box hg hr height0 hd hc h0 grid1 checked1
  have h2 := stage law support box hg hr height1 hd hc h1 grid2 checked2
  have h3 := stage law support box hg hr height2 hd hc h2 grid3 checked3
  have h4 := stage law support box hg hr height3 hd hc h3 grid4 checked4
  have h5 := stage law support box hg hr height4 hd hc h4 grid5 checked5
  have h6 := stage law support box hg hr height5 hd hc h5 grid6 checked6
  have h7 := stage law support box hg hr height6 hd hc h6 grid7 checked7
  have h8 := stage law support box hg hr height7 hd hc h7 grid8 checked8
  have h9 := stage law support box hg hr height8 hd hc h8 grid9 checked9
  have h10 := stage law support box hg hr height9 hd hc h9 grid10 checked10
  have h11 := stage law support box hg hr height10 hd hc h10 grid11 checked11
  have h12 := stage law support box hg hr height11 hd hc h11 grid12 checked12
  exact ⟨bounds_of_spans (targetFor 10) valid10 law box hr height10 hd h10 spans10 terminal10 t,
    bounds_of_spans (targetFor 11) valid11 law box hr height11 hd h11 spans11 terminal11 t,
    bounds_of_spans (targetFor 12) valid12 law box hr height12 hd h12 spans12 terminal12 t⟩

end Sharp.SmallMoments.Compact.Rect015
