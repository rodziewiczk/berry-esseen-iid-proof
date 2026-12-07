module

public import BerryEsseen.Certificates.FiveToNineCellDefs

/-! # Whole-Cell Count Certificate Chunks for `n = 6` (Slice 029) -/

@[expose] public section

namespace BerryEsseen

private theorem n6f029_split_ax0 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.pl cutU = true) (h2 : URat.leVal cutU box.pu = true)
    (heL : boxL = { box with pu := cutU }) (heR : boxR = { box with pl := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 0 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6f029_split_ax1 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s0l cutU = true) (h2 : URat.leVal cutU box.s0u = true)
    (heL : boxL = { box with s0u := cutU }) (heR : boxR = { box with s0l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 1 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨h1, h2, heL, heR⟩) hL hR

private theorem n6f029_split_ax2 {box boxL boxR : CellBox5To9} {cutU : URat} {left right : CellTree5To9}
    (hc : cutU.valid = true)
    (h1 : URat.leVal box.s1l cutU = true) (h2 : URat.leVal cutU box.s1u = true)
    (heL : boxL = { box with s1u := cutU }) (heR : boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxL left = true)
    (hR : checkCellTree5To9 6 none ⟨237, 200⟩ 12 boxR right = true) :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 box (.split 2 cutU left right) = true :=
  checkCellTree5To9_split_of_children hc (by dsimp; exact ⟨rfl, h1, h2, heL, heR⟩) hL hR

def n6Chunk03480Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk03480Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65996, 65536⟩, ⟨0, 1⟩), (⟨65392, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109393, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨398611, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨1195833, 7988480⟩ .keep .keep) (.splitA0 ⟨1195833, 7988480⟩ .keep .keep))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨398611, 7988480⟩ .pruneRho .keep) (.splitA0 ⟨398611, 7988480⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨1195833, 7988480⟩ .keep .keep) (.splitA0 ⟨1195833, 7988480⟩ .keep .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨398611, 1597696⟩ .keep .keep) (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))) (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨398611, 1597696⟩ .keep .keep) (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨398611, 7988480⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨206485, 100000⟩⟩), (some ⟨(.splitA0 ⟨3587499, 15976960⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4384721, 31953920⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨1195833, 12781568⟩ .pruneRho .keep) (.splitA0 ⟨1195833, 12781568⟩ .pruneRho .pruneDef)) (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1993055, 6390784⟩ (.splitA1 ⟨550021, 3594816⟩ .keep .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨22720827, 63907840⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨1993055, 6390784⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨22720827, 63907840⟩ .pruneDef .keep))))), ⟨1195833, 12781568⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65996, 65536⟩, ⟨0, 65536⟩), (⟨65392, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109393, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1617920⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨43448599, 255631360⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨67365259, 511262720⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨106429137, 511262720⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨82512477, 255631360⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨29098603, 102252544⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨184556893, 511262720⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨82512477, 255631360⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨184556893, 511262720⟩ .pruneDef .keep))))), ⟨1195833, 12781568⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨205447, 100000⟩⟩), (some ⟨(.splitA0 ⟨398611, 1617920⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨43448599, 255631360⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨67365259, 511262720⟩ (.splitA1 ⟨550021, 7189632⟩ .pruneRho (.splitA0 ⟨115198579, 1022525440⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨154262457, 1022525440⟩ .pruneRho .keep) (.splitA0 ⟨154262457, 1022525440⟩ .keep .pruneDef))) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨106429137, 511262720⟩ (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨38665267, 204505088⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨232390213, 1022525440⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨82512477, 255631360⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨29098603, 102252544⟩ (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨271454091, 1022525440⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨310517969, 1022525440⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨184556893, 511262720⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA0 ⟨82512477, 255631360⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨184556893, 511262720⟩ .pruneDef (.splitA1 ⟨3850147, 7189632⟩ .pruneDef (.splitA0 ⟨77729145, 204505088⟩ .pruneDef .keep))))))), ⟨115198579, 1022525440⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨244245, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65996, 65536⟩, ⟨0, 65536⟩), (⟨65392, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨109393, 100000⟩, (some ⟨(.splitA0 ⟨523376243, 2045050880⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨753773401, 4090101760⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨1214567717, 8180203520⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨1800525887, 8180203520⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1339731571, 4090101760⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨2386484057, 8180203520⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ .pruneDef .pruneDef)) (.splitA0 ⟨1339731571, 4090101760⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨2972442227, 8180203520⟩ .pruneDef .keep))))), ⟨115198579, 1022525440⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨216549, 100000⟩⟩), (some ⟨(.splitA0 ⟨523376243, 2045050880⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨753773401, 4090101760⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨1214567717, 8180203520⟩ (.splitA1 ⟨550021, 7189632⟩ .pruneRho (.splitA0 ⟨2136156349, 16360407040⟩ .pruneRho .pruneDef)) (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨2722114519, 16360407040⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨1800525887, 8180203520⟩ (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨3308072689, 16360407040⟩ .keep .keep) .pruneDef) (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨3894030859, 16360407040⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1339731571, 4090101760⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨2386484057, 8180203520⟩ (.splitA1 ⟨550021, 7189632⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨1214567717, 8180203520⟩, ⟨523376243, 2045050880⟩, ⟨0, 1⟩, ⟨550021, 7189632⟩, ⟨243299, 100000⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65667, 65536⟩, ⟨0, 65536⟩) ⟨116316, 100000⟩ 2621867017208113185976982654058680788013804053382677336719345535990575684321343248501004894228722695197441658555820680013621264836725942970583857712205825780932762993064385560607104610475613769736944095052432170811511260499667201193838309929600480298079387037591532716470506542454782015622593413031842545286168272565567830182814975158707814902883047820486548602078805452261120248606120610762651342625638361562417515440900944282560806400162598882366001144679948168957771634886723074498380770135349887316714962348977688950444741333216862302058593651920668079659234525316553396400031751515473633425812682052000981976625293831330206113957663315586833872)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨65984, 65536⟩, ⟨0, 1⟩), (⟨65389, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108354, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨461021, 4493520⟩ (.splitA1 ⟨599949, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 8987040⟩ .pruneRho .keep)) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨461021, 2995680⟩ .keep .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep))) (.splitA0 ⟨461021, 4493520⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨461021, 8987040⟩ .pruneRho .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 2995680⟩ .keep .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 8987040⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨207283, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1997120⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨5071231, 35948160⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨461021, 4793088⟩ .pruneRho .keep) (.splitA0 ⟨461021, 4793088⟩ .pruneDef .pruneDef)) (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2305105, 7189632⟩ (.splitA1 ⟨599949, 3994240⟩ .keep .pruneDef) (.splitA1 ⟨599949, 3994240⟩ .pruneDef .pruneDef)) (.splitA0 ⟨2305105, 7189632⟩ .pruneDef (.splitA1 ⟨1799847, 3994240⟩ .pruneDef (.splitA0 ⟨8759399, 23965440⟩ .pruneDef .keep))))), ⟨461021, 4793088⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65984, 65536⟩, ⟨0, 65536⟩), (⟨65389, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108354, 100000⟩, (some ⟨(.splitA0 ⟨461021, 1820160⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨50251289, 287585280⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨77912549, 575170560⟩ .keep .keep) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨41030869, 191723520⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨10603483, 31953920⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨33654533, 115034112⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ .pruneDef .pruneDef)) (.splitA0 ⟨10603483, 31953920⟩ .pruneDef (.splitA1 ⟨1799847, 3994240⟩ .pruneDef (.splitA0 ⟨213452723, 575170560⟩ .pruneDef .keep))))), ⟨461021, 4793088⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨206057, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1820160⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨50251289, 287585280⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨77912549, 575170560⟩ (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨133235069, 1150341120⟩ .pruneRho .keep) (.splitA0 ⟨133235069, 1150341120⟩ .keep .keep)) (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨19823903, 127815680⟩ .keep .keep) (.splitA0 ⟨19823903, 127815680⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨41030869, 191723520⟩ (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨44719037, 230068224⟩ .keep .keep) .pruneDef) (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨268775243, 1150341120⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨10603483, 31953920⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨33654533, 115034112⟩ (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨104651767, 383447040⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ .pruneDef .pruneDef)) (.splitA0 ⟨10603483, 31953920⟩ .pruneDef (.splitA1 ⟨1799847, 3994240⟩ .pruneDef (.splitA0 ⟨213452723, 575170560⟩ .pruneDef (.splitA1 ⟨4199643, 7988480⟩ .pruneDef (.splitA0 ⟨29966365, 76689408⟩ .pruneDef .keep))))))), ⟨461021, 4793088⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨225728, 100000⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65984, 65536⟩, ⟨0, 65536⟩), (⟨65389, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨108354, 100000⟩, (some ⟨(.splitA0 ⟨461021, 1820160⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨50251289, 287585280⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨77912549, 575170560⟩ .keep .keep) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨41030869, 191723520⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨10603483, 31953920⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨33654533, 115034112⟩ .keep .pruneDef) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ .pruneDef .pruneDef)) (.splitA0 ⟨10603483, 31953920⟩ .pruneDef (.splitA1 ⟨1799847, 3994240⟩ .pruneDef (.splitA0 ⟨213452723, 575170560⟩ .pruneDef .keep))))), ⟨461021, 4793088⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨206057, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1820160⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨50251289, 287585280⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨77912549, 575170560⟩ (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨133235069, 1150341120⟩ .pruneRho .keep) (.splitA0 ⟨133235069, 1150341120⟩ .keep .keep)) (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨19823903, 127815680⟩ .keep .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨41030869, 191723520⟩ (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨44719037, 230068224⟩ .keep .keep) .pruneDef) (.splitA1 ⟨599949, 7988480⟩ (.splitA0 ⟨268775243, 1150341120⟩ .keep .keep) .pruneDef)) .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨10603483, 31953920⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨33654533, 115034112⟩ (.splitA1 ⟨599949, 7988480⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨461021, 4793088⟩, ⟨461021, 1820160⟩, ⟨0, 1⟩, ⟨599949, 3994240⟩, ⟨225728, 100000⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨65778, 65536⟩, ⟨0, 65536⟩) ⟨114231, 100000⟩ 913587317112338075190258265624708787795184757548629612094887847796905058749425472995870562226034995042872571326523637758623905640374518579560902121717563818408314677382353763308336512725181793577684459600698096780929459209394140262031438182540643430511327904963107053004250739273824276289818488551840099461724112154714376628654910669227285061120677903127314831153055422071767219761068809319234475794132092617319784494343390285371787692825266433105173374084245067575472554779470123019032482770157137950117377524572092887757105151845361650693650291253854135891663403098962570681832531488056216252935965271752181212599343105699087996671681294278503462059824888603298758783987023105344677969008)

theorem n6Chunk03480_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03480Box n6Chunk03480Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03481Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk03481Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66372, 65536⟩, ⟨0, 1⟩), (⟨65452, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨108759, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep))) (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 2995680⟩ .keep .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 4493520⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨250351, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1797408⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨3227147, 17974080⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨5071231, 35948160⟩ .pruneRho .keep) .pruneDef) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨7837357, 35948160⟩ .keep .pruneDef) .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨5993273, 17974080⟩ (.splitA1 ⟨550021, 3594816⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨5071231, 35948160⟩, ⟨7837357, 35948160⟩, ⟨0, 1⟩, ⟨550021, 3594816⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨3227147, 17974080⟩ (.splitA1 ⟨550021, 7189632⟩ .pruneRho .pruneDef) (.splitA1 ⟨550021, 7189632⟩ (.splitA0 ⟨14291651, 71896320⟩ .pruneRho .pruneDef) .pruneDef)))

theorem n6Chunk03481_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03481Box n6Chunk03481Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03482Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk03482Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66293, 65536⟩, ⟨0, 1⟩), (⟨65688, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109683, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep) (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2995680⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨275977, 100000⟩⟩), none⟩] ((.splitA0 ⟨5071231, 17974080⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨7837357, 35948160⟩ (.splitA1 ⟨550021, 3594816⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) .pruneDef))

theorem n6Chunk03482_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03482Box n6Chunk03482Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03483Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩

def n6Chunk03483Tree : CellTree5To9 :=
  .pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66294, 65536⟩, ⟨0, 1⟩), (⟨65921, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110839, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep) (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep) (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 1797408⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨267707, 100000⟩⟩), (some ⟨(.splitA0 ⟨5993273, 17974080⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨10603483, 35948160⟩ .pruneDef .pruneDef) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨13369609, 35948160⟩ .pruneDef .pruneDef) (.splitA0 ⟨13369609, 35948160⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨28122281, 71896320⟩ .pruneDef .keep))))), ⟨28122281, 71896320⟩, ⟨461021, 1123380⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15811, 65536⟩), (⟨0, 65536⟩, ⟨15838, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110839, 100000⟩, (some ⟨(.splitA0 ⟨11525525, 28758528⟩ .pruneDef (.splitA1 ⟨3850147, 7189632⟩ .pruneDef (.splitA0 ⟨116638313, 287585280⟩ .pruneDef (.splitA1 ⟨2750105, 4793088⟩ .pruneDef .keep)))), ⟨116638313, 287585280⟩, ⟨461021, 1123380⟩, ⟨2750105, 4793088⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)

theorem n6Chunk03483_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03483Box n6Chunk03483Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03484Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 32⟩, ⟨7, 128⟩⟩

def n6Chunk03484Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩
    (.split 2 ⟨11, 256⟩
      (.split 0 ⟨398611, 998560⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨65261, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110837, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨398611, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨1195833, 7988480⟩ .pruneRho .keep))) (.splitA0 ⟨398611, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨398611, 7988480⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨1195833, 7988480⟩ .keep .keep) (.splitA0 ⟨1195833, 7988480⟩ .keep .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨398611, 1597696⟩ .pruneRho .keep) (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))) (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨398611, 1597696⟩ .keep .keep) (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨398611, 7988480⟩, ⟨398611, 998560⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨286592, 100000⟩⟩), none⟩] ((.splitA0 ⟨3587499, 15976960⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨4384721, 31953920⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1993055, 6390784⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨17140273, 63907840⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef) .pruneDef))))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨65259, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨109741, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨599949, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 2995680⟩ .keep .keep))) (.splitA0 ⟨461021, 4493520⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨461021, 8987040⟩ .pruneRho .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 2995680⟩ .keep .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 8987040⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨599949, 998560⟩, ⟨273519, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1997120⟩ (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨5071231, 35948160⟩ (.splitA1 ⟨599949, 3994240⟩ .pruneRho .pruneDef) (.splitA1 ⟨599949, 3994240⟩ (.splitA0 ⟨13369609, 71896320⟩ .pruneRho .keep) .pruneDef)) .pruneDef) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨2305105, 7189632⟩ (.splitA1 ⟨599949, 3994240⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)), ⟨13369609, 71896320⟩, ⟨461021, 1997120⟩, ⟨0, 1⟩, ⟨599949, 3994240⟩, ⟨0, 1⟩⟩)⟩] ((.splitA0 ⟨5993273, 28758528⟩ .pruneRho .pruneDef))))
      (.split 0 ⟨398611, 998560⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨65141, 65536⟩, ⟨0, 1⟩), (⟨65238, 65536⟩, ⟨0, 1⟩), ⟨112279, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨398611, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨1195833, 7988480⟩ .pruneRho .keep) (.splitA0 ⟨1195833, 7988480⟩ .keep .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨398611, 1597696⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))) (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨398611, 1597696⟩ .keep .keep) (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨398611, 3994240⟩, ⟨398611, 998560⟩, ⟨550021, 3594816⟩, ⟨550021, 898704⟩, ⟨287829, 100000⟩⟩), none⟩] ((.splitA0 ⟨398611, 1597696⟩ (.splitA1 ⟨2750105, 7189632⟩ .pruneDef .pruneDef) .pruneDef)))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨65142, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111159, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 8987040⟩ .pruneRho .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 2995680⟩ .keep .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨599949, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨599949, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 8987040⟩, ⟨461021, 1123380⟩, ⟨599949, 3994240⟩, ⟨599949, 998560⟩, ⟨288646, 100000⟩⟩), none⟩] ((.splitA0 ⟨461021, 1997120⟩ (.splitA1 ⟨599949, 1597696⟩ (.splitA0 ⟨5071231, 35948160⟩ .pruneRho .pruneDef) .pruneDef) .pruneDef)))))
    (.split 2 ⟨11, 256⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66550, 65536⟩, ⟨0, 1⟩), (⟨65244, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110011, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 4493520⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨280461, 100000⟩⟩), none⟩] ((.splitA0 ⟨461021, 1797408⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨3227147, 17974080⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨5993273, 17974080⟩ .pruneDef .pruneDef) .pruneDef))))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66758, 65536⟩, ⟨0, 1⟩), (⟨65055, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨111193, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep) (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 4493520⟩, ⟨461021, 1123380⟩, ⟨550021, 3594816⟩, ⟨550021, 898704⟩, ⟨281095, 100000⟩⟩), none⟩] ((.splitA0 ⟨461021, 1797408⟩ .pruneDef .pruneDef))))

theorem n6Chunk03484_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03484Box n6Chunk03484Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03485Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨7, 128⟩, ⟨5, 64⟩⟩

def n6Chunk03485Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩
    (.split 0 ⟨398611, 998560⟩
      (.split 2 ⟨17, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨65033, 65536⟩, ⟨0, 1⟩), (⟨65316, 65536⟩, ⟨0, 1⟩), ⟨113681, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨398611, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨1195833, 7988480⟩ .pruneRho .keep)))) (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨398611, 1597696⟩ .pruneRho .keep) (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨1195833, 7988480⟩, ⟨398611, 998560⟩, ⟨550021, 1797408⟩, ⟨550021, 898704⟩, ⟨289191, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨64937, 65536⟩, ⟨0, 1⟩), (⟨65375, 65536⟩, ⟨0, 1⟩), ⟨115179, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨2790277, 7988480⟩ .pruneRho .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨398611, 1997120⟩, ⟨398611, 998560⟩, ⟨550021, 1797408⟩, ⟨550021, 898704⟩, ⟨290667, 100000⟩⟩), none⟩] (.pruneDef)))
      (.split 2 ⟨17, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨65036, 65536⟩, ⟨0, 1⟩), (⟨65334, 65536⟩, ⟨0, 1⟩), ⟨112570, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 2995680⟩ .keep .keep)))) (.splitA1 ⟨599949, 1997120⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨599949, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 4493520⟩, ⟨461021, 1123380⟩, ⟨599949, 3994240⟩, ⟨599949, 998560⟩, ⟨289865, 100000⟩⟩), none⟩] ((.splitA0 ⟨461021, 1797408⟩ (.splitA1 ⟨599949, 1597696⟩ .pruneRho .pruneDef) .pruneDef)))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨64943, 65536⟩, ⟨0, 1⟩), (⟨65394, 65536⟩, ⟨0, 1⟩), ⟨114033, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep)))) (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2995680⟩, ⟨461021, 1123380⟩, ⟨599949, 1997120⟩, ⟨599949, 998560⟩, ⟨291210, 100000⟩⟩), none⟩] (.pruneDef))))
    (.split 0 ⟨398611, 998560⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨65095, 65536⟩, ⟨0, 1⟩), (⟨65346, 65536⟩, ⟨0, 1⟩), ⟨114012, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨398611, 1597696⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨2790277, 7988480⟩ .keep .keep) (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨398611, 1997120⟩, ⟨398611, 998560⟩, ⟨550021, 1797408⟩, ⟨550021, 898704⟩, ⟨288883, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨65097, 65536⟩, ⟨0, 1⟩), (⟨65360, 65536⟩, ⟨0, 1⟩), ⟨112880, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep)))) (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2995680⟩, ⟨461021, 1123380⟩, ⟨599949, 1997120⟩, ⟨599949, 998560⟩, ⟨289449, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk03485_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03485Box n6Chunk03485Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03486Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩

def n6Chunk03486Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66496, 65536⟩, ⟨0, 1⟩), (⟨65382, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨110695, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨461021, 4493520⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨461021, 2995680⟩ .pruneRho .keep)))) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .keep .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2995680⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨271036, 100000⟩⟩), (some ⟨(.splitA0 ⟨5071231, 17974080⟩ (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨7837357, 35948160⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho .pruneDef)) .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨1383063, 3994240⟩ .pruneDef .pruneDef) (.splitA0 ⟨1383063, 3994240⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨27200239, 71896320⟩ .pruneDef .keep))))), ⟨27200239, 71896320⟩, ⟨461021, 1123380⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15644, 65536⟩), (⟨0, 65536⟩, ⟨15708, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨110695, 100000⟩, (some ⟨(.splitA0 ⟨18901861, 47930880⟩ .pruneDef (.splitA1 ⟨3850147, 7189632⟩ .pruneDef (.splitA0 ⟨115716271, 287585280⟩ .pruneDef (.splitA1 ⟨2750105, 4793088⟩ .pruneDef (.splitA0 ⟨77912549, 191723520⟩ .pruneDef .keep))))), ⟨77912549, 191723520⟩, ⟨461021, 1123380⟩, ⟨2750105, 4793088⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66758, 65536⟩, ⟨0, 1⟩), (⟨65142, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨113007, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep) (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2246760⟩, ⟨461021, 1123380⟩, ⟨550021, 3594816⟩, ⟨550021, 898704⟩, ⟨272361, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1497840⟩ .pruneDef (.splitA1 ⟨2750105, 7189632⟩ .pruneDef (.splitA0 ⟨3227147, 8987040⟩ .pruneDef (.splitA1 ⟨7150273, 14379264⟩ .pruneDef (.splitA0 ⟨461021, 1198272⟩ .pruneDef (.splitA1 ⟨15950609, 28758528⟩ .pruneDef .keep)))))), ⟨461021, 1198272⟩, ⟨461021, 1123380⟩, ⟨15950609, 28758528⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨62605, 65536⟩, ⟨505, 65536⟩), (⟨0, 65536⟩, ⟨15650, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨113007, 100000⟩, (some ⟨(.splitA0 ⟨14291651, 35948160⟩ (.splitA1 ⟨33551281, 57517056⟩ .pruneDef (.splitA0 ⟨28122281, 71896320⟩ .pruneDef (.splitA1 ⟨68752625, 115034112⟩ .pruneDef (.splitA0 ⟨18901861, 47930880⟩ .pruneDef .keep)))) (.splitA1 ⟨33551281, 57517056⟩ .pruneDef (.splitA0 ⟨3227147, 7988480⟩ (.splitA1 ⟨68752625, 115034112⟩ .pruneDef .keep) (.splitA1 ⟨68752625, 115034112⟩ (.splitA0 ⟨58549667, 143792640⟩ .pruneDef .keep) .keep)))), ⟨18901861, 47930880⟩, ⟨461021, 1123380⟩, ⟨33551281, 57517056⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))

theorem n6Chunk03486_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03486Box n6Chunk03486Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03487Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨5, 64⟩, ⟨13, 128⟩⟩

def n6Chunk03487Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩
    (.split 1 ⟨19, 512⟩
      (.split 2 ⟨23, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨64931, 65536⟩, ⟨0, 1⟩), (⟨65457, 65536⟩, ⟨0, 1⟩), ⟨116673, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨398611, 1597696⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨398611, 1597696⟩, ⟨398611, 998560⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨297500, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨64931, 65536⟩, ⟨0, 1⟩), (⟨65493, 65536⟩, ⟨0, 1⟩), ⟨118102, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨2790277, 7988480⟩ .pruneRho .keep))))), ⟨2790277, 7988480⟩, ⟨398611, 998560⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨299130, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨64931, 65536⟩, ⟨0, 1⟩), (⟨65477, 65536⟩, ⟨0, 1⟩), ⟨116649, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨1195833, 3994240⟩, ⟨398611, 998560⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨293568, 100000⟩⟩), (some ⟨(.splitA0 ⟨2790277, 7988480⟩ .pruneDef (.splitA1 ⟨3850147, 7189632⟩ .pruneRho (.splitA0 ⟨1195833, 3195392⟩ .pruneDef (.splitA1 ⟨2750105, 4793088⟩ .pruneDef (.splitA0 ⟨12356941, 31953920⟩ .pruneDef (.splitA1 ⟨17050651, 28758528⟩ .pruneDef (.splitA0 ⟨25112493, 63907840⟩ .pruneDef .keep))))))), ⟨25112493, 63907840⟩, ⟨398611, 998560⟩, ⟨17050651, 28758528⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨65618, 65536⟩, ⟨126, 65536⟩), (⟨0, 65536⟩, ⟨15600, 65536⟩), (⟨65477, 65536⟩, ⟨0, 65536⟩), ⟨116649, 100000⟩, (some ⟨(.splitA0 ⟨50623597, 127815680⟩ .pruneDef (.splitA1 ⟨3850147, 6390784⟩ .pruneDef (.splitA0 ⟨20329161, 51126272⟩ .pruneDef (.splitA1 ⟨69852667, 115034112⟩ .pruneDef (.splitA0 ⟨203690221, 511262720⟩ .pruneDef .keep))))), ⟨203690221, 511262720⟩, ⟨398611, 998560⟩, ⟨69852667, 115034112⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))
    (.split 1 ⟨19, 512⟩
      (.split 2 ⟨23, 256⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨64919, 65536⟩, ⟨0, 1⟩), (⟨65476, 65536⟩, ⟨0, 1⟩), ⟨115454, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2246760⟩, ⟨461021, 1123380⟩, ⟨1799847, 3994240⟩, ⟨599949, 998560⟩, ⟨297786, 100000⟩⟩), none⟩] (.pruneDef))
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨64919, 65536⟩, ⟨0, 1⟩), (⟨65514, 65536⟩, ⟨0, 1⟩), ⟨116990, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 1797408⟩, ⟨461021, 1123380⟩, ⟨1799847, 3994240⟩, ⟨599949, 998560⟩, ⟨299303, 100000⟩⟩), none⟩] (.pruneDef)))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨64919, 65536⟩, ⟨0, 1⟩), (⟨65495, 65536⟩, ⟨0, 1⟩), ⟨115487, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .keep .keep)) (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 2246760⟩, ⟨461021, 1123380⟩, ⟨1799847, 3994240⟩, ⟨599949, 998560⟩, ⟨293751, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk03487_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03487Box n6Chunk03487Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03488Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨13, 128⟩, ⟨1, 8⟩⟩

def n6Chunk03488Tree : CellTree5To9 :=
  .split 0 ⟨398611, 998560⟩
    (.pruneTangent [])
    (.split 1 ⟨19, 512⟩
      (.split 0 ⟨7275667, 17974080⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨64919, 65536⟩, ⟨0, 1⟩), (⟨65559, 65536⟩, ⟨0, 1⟩), ⟨118433, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨1799847, 3994240⟩, ⟨599949, 998560⟩, ⟨296771, 100000⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk03488_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03488Box n6Chunk03488Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03489Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨11, 256⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk03489Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.split 0 ⟨398611, 998560⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨64954, 65536⟩, ⟨0, 1⟩), (⟨65440, 65536⟩, ⟨0, 1⟩), ⟨116710, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨1195833, 3994240⟩, ⟨398611, 998560⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨291537, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨64961, 65536⟩, ⟨0, 1⟩), (⟨65455, 65536⟩, ⟨0, 1⟩), ⟨115657, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 1797408⟩, ⟨461021, 1123380⟩, ⟨1799847, 3994240⟩, ⟨599949, 998560⟩, ⟨291869, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨398611, 998560⟩
      (.pruneTangent [])
      (.pruneTangent []))

theorem n6Chunk03489_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03489Box n6Chunk03489Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03490Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩

def n6Chunk03490Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩
    (.split 0 ⟨398611, 998560⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66141, 65536⟩, ⟨0, 1⟩), (⟨65244, 65536⟩, ⟨0, 1⟩), (⟨65374, 65536⟩, ⟨0, 1⟩), ⟨117077, 100000⟩, (some ⟨(.splitA0 ⟨398611, 1997120⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨1195833, 3994240⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨2790277, 7988480⟩ .keep .keep))))), ⟨1195833, 3994240⟩, ⟨398611, 998560⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨288238, 100000⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66153, 65536⟩, ⟨0, 1⟩), (⟨65247, 65536⟩, ⟨0, 1⟩), (⟨65386, 65536⟩, ⟨0, 1⟩), ⟨116010, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨599949, 1997120⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨1799847, 3994240⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 1497840⟩, ⟨461021, 1123380⟩, ⟨1799847, 3994240⟩, ⟨599949, 998560⟩, ⟨288805, 100000⟩⟩), none⟩] (.pruneDef)))
    (.split 0 ⟨398611, 998560⟩
      (.pruneTangent [])
      (.pruneTangent []))

theorem n6Chunk03490_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03490Box n6Chunk03490Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03491Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 64⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk03491Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩
    (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66504, 65536⟩, ⟨0, 1⟩), (⟨65551, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨112429, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))) (.splitA0 ⟨461021, 1497840⟩ (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep) (.splitA0 ⟨461021, 1797408⟩ .pruneRho .keep)) (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .keep .keep) (.splitA0 ⟨3227147, 8987040⟩ .keep .keep))))), ⟨461021, 1797408⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨257102, 100000⟩⟩), (some ⟨(.splitA0 ⟨5993273, 17974080⟩ (.splitA1 ⟨550021, 1797408⟩ .pruneRho .pruneDef) (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨13369609, 35948160⟩ .pruneDef .pruneDef) (.splitA0 ⟨13369609, 35948160⟩ .pruneDef (.splitA1 ⟨550021, 1198272⟩ .pruneDef (.splitA0 ⟨28122281, 71896320⟩ (.splitA1 ⟨3850147, 7189632⟩ .pruneDef (.splitA0 ⟨54861499, 143792640⟩ .pruneDef .keep)) (.splitA1 ⟨3850147, 7189632⟩ .pruneDef .keep)))))), ⟨54861499, 143792640⟩, ⟨461021, 1123380⟩, ⟨3850147, 7189632⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15671, 65536⟩), (⟨0, 65536⟩, ⟨15749, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112429, 100000⟩, (some ⟨(.splitA0 ⟨113872187, 287585280⟩ (.splitA1 ⟨2750105, 4793088⟩ .pruneDef (.splitA0 ⟨44719037, 115034112⟩ (.splitA1 ⟨17050651, 28758528⟩ .pruneDef (.splitA0 ⟨443041181, 1150341120⟩ .keep .keep)) (.splitA1 ⟨17050651, 28758528⟩ .pruneDef (.splitA0 ⟨451339559, 1150341120⟩ .keep .keep)))) (.splitA1 ⟨2750105, 4793088⟩ .pruneDef (.splitA0 ⟨231893563, 575170560⟩ (.splitA1 ⟨17050651, 28758528⟩ (.splitA0 ⟨459637937, 1150341120⟩ .pruneDef .keep) (.splitA0 ⟨459637937, 1150341120⟩ .keep .keep)) (.splitA1 ⟨17050651, 28758528⟩ (.splitA0 ⟨93587263, 230068224⟩ .keep .keep) (.splitA0 ⟨93587263, 230068224⟩ .keep .keep))))), ⟨54861499, 143792640⟩, ⟨461021, 1123380⟩, ⟨2750105, 4793088⟩, ⟨550021, 898704⟩, ⟨257102, 100000⟩⟩), (some ⟨(.splitA0 ⟨113872187, 287585280⟩ .pruneDef (.splitA1 ⟨17050651, 28758528⟩ .pruneDef (.splitA0 ⟨231893563, 575170560⟩ .pruneDef (.splitA1 ⟨3850147, 6390784⟩ .pruneDef (.splitA0 ⟨93587263, 230068224⟩ .pruneDef .keep))))), ⟨93587263, 230068224⟩, ⟨461021, 1123380⟩, ⟨3850147, 6390784⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨15671, 65536⟩), (⟨0, 65536⟩, ⟨15749, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨112429, 100000⟩, (some ⟨(.splitA0 ⟨940021819, 2300682240⟩ .pruneDef (.splitA1 ⟨69852667, 115034112⟩ .pruneDef (.splitA0 ⟨1884192827, 4601364480⟩ (.splitA1 ⟨46751785, 76689408⟩ .pruneDef (.splitA0 ⟨752847293, 1840545792⟩ .keep .keep)) (.splitA1 ⟨46751785, 76689408⟩ .pruneDef (.splitA0 ⟨3772534843, 9202728960⟩ .keep .keep))))), ⟨940021819, 2300682240⟩, ⟨461021, 1123380⟩, ⟨46751785, 76689408⟩, ⟨550021, 898704⟩, ⟨257102, 100000⟩⟩), none⟩] (.pruneDef))
    (.split 1 ⟨13, 128⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66758, 65536⟩, ⟨0, 1⟩), (⟨65046, 65536⟩, ⟨0, 1⟩), (⟨65383, 65536⟩, ⟨0, 1⟩), ⟨116476, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨275482, 100000⟩⟩), (some ⟨(.splitA0 ⟨461021, 1198272⟩ .pruneDef (.splitA1 ⟨3850147, 7189632⟩ .pruneDef (.splitA0 ⟨14291651, 35948160⟩ .pruneDef (.splitA1 ⟨2750105, 4793088⟩ .pruneDef (.splitA0 ⟨3227147, 7988480⟩ .pruneDef (.splitA1 ⟨17050651, 28758528⟩ .pruneDef .keep)))))), ⟨3227147, 7988480⟩, ⟨461021, 1123380⟩, ⟨17050651, 28758528⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨66278, 65536⟩, ⟨115, 65536⟩), (⟨0, 65536⟩, ⟨15627, 65536⟩), (⟨65383, 65536⟩, ⟨0, 65536⟩), ⟨116476, 100000⟩, (some ⟨(.splitA0 ⟨58549667, 143792640⟩ (.splitA1 ⟨3850147, 6390784⟩ .pruneDef (.splitA0 ⟨116638313, 287585280⟩ .pruneDef (.splitA1 ⟨69852667, 115034112⟩ .pruneDef .keep))) (.splitA1 ⟨3850147, 6390784⟩ .pruneDef (.splitA0 ⟨7837357, 19172352⟩ (.splitA1 ⟨69852667, 115034112⟩ .pruneDef .keep) (.splitA1 ⟨69852667, 115034112⟩ .pruneDef .keep)))), ⟨116638313, 287585280⟩, ⟨461021, 1123380⟩, ⟨69852667, 115034112⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66758, 65536⟩, ⟨0, 1⟩), (⟨65329, 65536⟩, ⟨0, 1⟩), (⟨65441, 65536⟩, ⟨0, 1⟩), ⟨118355, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨550021, 1198272⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef)))

theorem n6Chunk03491_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03491Box n6Chunk03491Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03492Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n6Chunk03492Tree : CellTree5To9 :=
  .split 2 ⟨5, 16⟩
    (.split 1 ⟨1, 128⟩
      (.pruneTangent [])
      (.split 1 ⟨5, 256⟩
        (.pruneTangent [])
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk03492_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03492Box n6Chunk03492Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03493Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n6Chunk03493Tree : CellTree5To9 :=
  .split 2 ⟨5, 16⟩
    (.split 1 ⟨5, 64⟩
      (.split 2 ⟨7, 32⟩
        (.pruneTangent [])
        (.pruneTangent []))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk03493_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03493Box n6Chunk03493Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03494Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩

def n6Chunk03494Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 1 ⟨11, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66392, 65536⟩, ⟨0, 1⟩), (⟨66316, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨115464, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk03494_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03494Box n6Chunk03494Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03495Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 128⟩, ⟨5, 256⟩⟩

def n6Chunk03495Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 2 ⟨7, 512⟩
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66408, 65536⟩, ⟨0, 1⟩), (⟨66276, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨115898, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent []))
      (.split 1 ⟨11, 64⟩
        (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66425, 65536⟩, ⟨0, 1⟩), (⟨66239, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨116187, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
        (.pruneTangent [])))
    (.pruneTangent [])

theorem n6Chunk03495_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03495Box n6Chunk03495Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03496Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩

def n6Chunk03496Tree : CellTree5To9 :=
  .split 1 ⟨7, 32⟩
    (.split 1 ⟨11, 64⟩
      (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66460, 65536⟩, ⟨0, 1⟩), (⟨66163, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨116476, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 3594816⟩ .pruneRho (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))) (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨550021, 3594816⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk03496_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03496Box n6Chunk03496Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03497Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 16⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩

def n6Chunk03497Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk03497_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03497Box n6Chunk03497Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03498Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk03498Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩
    (.split 1 ⟨7, 32⟩
      (.split 2 ⟨7, 128⟩
        (.split 1 ⟨11, 64⟩
          (.pruneRectEmpty [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨66538, 65536⟩, ⟨0, 1⟩), (⟨66020, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨117343, 100000⟩, (some ⟨(.splitA0 ⟨461021, 2246760⟩ .pruneRho (.splitA1 ⟨550021, 1797408⟩ .pruneRho (.splitA0 ⟨461021, 1497840⟩ .pruneRho (.splitA1 ⟨550021, 1198272⟩ (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep) (.splitA0 ⟨3227147, 8987040⟩ .pruneRho .keep))))), ⟨3227147, 8987040⟩, ⟨461021, 1123380⟩, ⟨550021, 1797408⟩, ⟨550021, 898704⟩, ⟨0, 1⟩⟩), none⟩] (.pruneDef))
          (.pruneTangent []))
        (.split 1 ⟨11, 64⟩
          (.pruneTangent [])
          (.pruneTangent [])))
      (.pruneTangent []))
    (.pruneTangent [])

theorem n6Chunk03498_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03498Box n6Chunk03498Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03499Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨5, 16⟩, ⟨1, 2⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩

def n6Chunk03499Tree : CellTree5To9 :=
  .pruneTangent []

theorem n6Chunk03499_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03499Box n6Chunk03499Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03500Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩

def n6Chunk03500Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩
    (.pruneTangent [])
    (.pruneTangent [])

theorem n6Chunk03500_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03500Box n6Chunk03500Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03501Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03501Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104232, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104232, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778630275275605359350403713696577387639067001681201162230093301416398422575727581051889805665870995465580503318164314857529381157243408750143223485380266111777872473943398782765970467012938092431938352502134590214917725432341596072359702002247427454716088084555653670109080302304447492404851537928261174263684895774746109751527994910766878531339239005058680)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104355, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104402, 100000⟩, (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨498467, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨1495401, 12781568⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104438, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652763357311864257119728537290499396049987207103873445517955629496000960357471628564077126362978424120859293550671886580401651015599072810060899157058195481658351799868046018027493584033228580220712833099305771973221392313785388470364056721815873722575574206570410064102873022573247989103574126118528891885478781351935859724386382170280630230181183678310067593009533512818955950393496991253886584)

theorem n6Chunk03501_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03501Box n6Chunk03501Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03502Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03502Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104251, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104298, 100000⟩ 518254520179412206326332165992638255857616289078449250660621273915520392383771351236630443421127771143990387938220707698011635310577780099446310823712958200328705101017593825330136183188424498886656507288478509981503408300217734313237695855432836887434807395287740686461403393823988114382033870012684232074469822263480263969532458572704265087338268154129290091705515798329590201014846190510362757792092396786633318553649394322692343057048031406061405124269347023426909672041393267043055303681654076465627105058414847602683970063531935184431220340861119405474604087160)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104373, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104467, 100000⟩, (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨498467, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨1495401, 12781568⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104503, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140922238512968034021200953169955376819287769858267947328242532052872744532813459779513945305383495810702631619047302719938000140157836989708295027529225766276235144029478268423767882771110929785889279584891608546778622664058662938630459417862566742659299457512296884238992023010498456583548005194491226619769173588189645854776203776777365740529974227757043802584555997438915882272423717262336176668760576561134401400)

theorem n6Chunk03502_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03502Box n6Chunk03502Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03503Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03503Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103701, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103701, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633047436580098762405576861885895282832362091423561800915522459065806354371442088603097097603310508419772516608715400886226482464888726223786242079992969348000768858485043090736785113449632220092435720781220471136239324980650950827060115408351195756700816128150551094133216293690355363735393059674606802784868850169464)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103822, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103916, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633047436580098762405576861885895282832362091423561800915522459065806298436082872801058557626256962982142419581310230197408702358265286414581948725573438796943666447088992416829949300252267807364886188440535107386455739479729167414964422431341718569235372864075024511830272139851591142455879925014269378535825807472504)

theorem n6Chunk03503_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03503Box n6Chunk03503Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03504Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03504Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103725, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103773, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778630275275605359350403713696577387639067001681201162230093301416398422575727581051889541518605427633191965688075921956377104774773478093456936513176271044286234471706411165510528764480263029230466273578328806913648507751969476644120413779648960347788624943831830816366529441317616708137065234192809605499557018761692055231506658676731358436606443997591416)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103846, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103987, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778630275275605359350403713696577387639067001681201162230093301416398422575727581051889780902064848477330659846696021941508232942752801766682686766979600261371761307570990305159637827744766003076338101656044472606706078512161991644570793793418802557463467431610270561757052222499480807067871591442470975724159951741645836971549941275817722652571870141314936)

theorem n6Chunk03504_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03504Box n6Chunk03504Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03505Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03505Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104478, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104572, 100000⟩, (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨498467, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨1495401, 12781568⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104644, 100000⟩ 118471676408022699017876222721649143683711051761834653120801897552352183761258143102375943796931793319837898088703695153542719310953454251280871010342325651351328120862785780302634115583606006875300146484321473009151254090175958349545998853393895292300667111077022688818183530637521397776342091141668594449145272856361555224926790773305185606826205990036917619310833692541904804733304413473789954334458087463735548568655687910913545300217554827946865472503548957128568)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104601, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104743, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ .keep (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104851, 100000⟩ 118471676408022699017876222721649143683711051761834653120801897552352183761258143102375943796931793319837898088703695153542719310953454468608635658244061535727556658345470356861649624662733966638447302934416313687847049376449289670515475630646102553858802711696631380577063069126851821138357475691160118594664542725558617292832223268600534363054656557996542974672598606201746383432131803441316082506309903757438138820784734078534705394307945126036741933191806217320312)

theorem n6Chunk03505_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03505Box n6Chunk03505Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03506Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03506Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104495, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104613, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨24424883, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104705, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535218189568005144007078478425156034510195395935048921479366835963347781929940821350350882677440110110063740876232587684262866597443352052060186362645749765676981864357115663151936754936052434023664556980222980024121021765209313652585730315248076540328184526963132573042797985534967263829614685104075665272632386947451987541579058479010817864360635415460990020889815941609336)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104618, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104783, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ .keep (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104911, 100000⟩ 118471676408022699017876222721649143683711051761834653120801897552352183761258143102375943796931793319837898088703695153542719310953454468608635658244061535727556658345470356861649624662733966638447302934416313687847049376449289670515475606388007361660236372711058432688556804759932900073981727638060252243581930909299191912736366064535819696672072402653973312757634588308327187120445217980755751633374191132154721557924762107449801242609755221072151232008323578951544)

theorem n6Chunk03506_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03506Box n6Chunk03506Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03507Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03507Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103943, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104038, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104109, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633047436580098762405576861885895282832362091423561800915522459065806298436082872801058945755780038159365434067855974754106585008343296470394478465295086091337111214481113442691297631912482289900528111794836364939918680053429787136671454041666369290488939343585068624779953042675460211545745328463436827068330361190264)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104065, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104207, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104314, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006249480457121309822346636383883195280996297304411886185305323621744548491195459664932118247165416820333245941623583024698359453939018217238186860497429126285064471270036398900660690835769055826956689402423113592)

theorem n6Chunk03507_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03507Box n6Chunk03507Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03508Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03508Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103967, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104108, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104179, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320180035198570545355683688637973309086984390612580776918039639936441738287162216094421233882310031736649792789726178758942496964279550407280426255480338492648430739178382761080107035621414749777002808234876985268304105527424235217344645738875120032118648)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104087, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104276, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104383, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320180035198570545355683688637973309086984390653675588648886453959861735657410217811524646001188474124107960158753621447697063660259613154584185861085891848169238869058781490702795898944400483020543426840378117682821204722133953478187459512398548464793464)

theorem n6Chunk03508_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03508Box n6Chunk03508Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03509Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03509Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104271, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104367, 100000⟩, (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨498467, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨1495401, 12781568⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104367, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198230044290568790176409042667477669648145655515517751782102723276343876497037834971768230435725806031247630953471809818231199824984398463993770355734099605732192179377089674246526773747248715238965726333664319434220108157861604153252174508529630173582369143827881358978300068046771560879759275104057367564301829740446772582782936316121639477680719955749367227819223553784429412379374633137090501585535839926192928632)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104393, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104535, 100000⟩, (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨498467, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨1495401, 12781568⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104570, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652763357311864257119733270270093125628052167819004903175408210930995126325347461463389936880591163943647470412067860629204634584475534738055395859549678763035036201793683560526955087055628913767587273199640924616789785990878944914422938838811297527763909645037311700903009715720916389529578391569988735190525777391122147352941860105562278578455530636915265867531808337849151234502895772703881080)

theorem n6Chunk03509_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03509Box n6Chunk03509Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03510Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03510Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104294, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104437, 100000⟩, (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 3195392⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨498467, 6390784⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨498467, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨1495401, 12781568⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨1495401, 6390784⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨2492335, 12781568⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104437, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828449448373489271834630981058553506341101613756070640277397418858722199162102695949436543651688315840126924045141856183160351589534176879203874587413810328244007922678104284105327688354048174230668206626754671117544118317255638381656295708982346897902269434349598809084456230146903566989462571609293670566480803704)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104414, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104532, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨24424883, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104630, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140922238512968034021201651634461549773971400504079243720137427351255220688477968086301269261461881734123293921894333370406124641091358508054664683362114991542351587435622481831440735039350829697277416037763634771091080936543725843782761040624580113235047344310924498234792226260686428978505516035560410451996517936232392795288787890287013003605151334714738281713647954093622699307600720773425646321949537205061384056)

theorem n6Chunk03510_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03510Box n6Chunk03510Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03511Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03511Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103752, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103847, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778630275275605359350403713696577387639067001681201162230093301416398422575727581051889780902064848477330659846696021941508232942752801766682686766979600261371761307570433366607681993367490469433064140312673717173692338286261211307913167430234457384354416703503851428308293296926962581482254047969005796620109544621730505830299760412286517775976258568943480)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103871, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104060, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320122757390733595433274851070105959410002947134236435612982947008533574812856458048473279453614331256398029239359612971058989819049988680631279844762474457208206349181890188118505583550636051195919840437411453699213842590042634979818157511371181526579064)

theorem n6Chunk03511_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03511Box n6Chunk03511Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03512Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03512Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103780, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103923, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444364426290397746433305399641661893186681472283938297661801735348443331920555736833291371773294251536377479364960882138754359465125951277404539128665363527963204788200814260096408141804944218240218557588316268200607614205860181681699293295804632857978521913223139378399288661427136936362177507739875795834800651166270540712414254570796447786922827566249848)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103898, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104135, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444364426290397746433305399641661893186681472283938297661801735348443331920555736833291371773294251536377479364960882138754359471190475075454183406591064654769855686669224792278998273091170612490543020928110528417025715901607028134250052343077848319595081198443687609351952784570998603847367629913909984966309022613414853808941624635780880815473402966407032)

theorem n6Chunk03512_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03512Box n6Chunk03512Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03513Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03513Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104514, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104656, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨24424883, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104768, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535218189568005144007078478425156034510195395935048921479366835963347781929940821350350882677440110110063740876232587684262869785758827351006841950902554898067832658238400054692123807879883111574253082243800077733343029768572034922346647361828588138416776901408589305494663088676361188121479809373033816302566805746763146514472340902975888972871128082992396380859631706535800)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104636, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104824, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105082, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652763357311864257119733270270093125628052167819004903175408210930995126325347461463389936880591163943648717812261319829086919817421182762159188016587450923998475293820206817959373189596739375644553813326403572631750528616239707241592404074820828106337830862061501959268375731296449356638204630888212344808117780438365921024520324669755819506590112711168471318876460083716980393725868832133183352)

theorem n6Chunk03513_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03513Box n6Chunk03513Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03514Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03514Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104535, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104700, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨24424883, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104944, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652763357311864257119733270270093125628052167819004903175408210930995126325347461463389936880591163943647470412067860629204634584475534738092933443693702264184891990271229844833513885023371294599510412967034777538465155178684045999357185196580904793099991435208439244785824625987316118464525410127598759627473475022414670153724950781876103118749763797926175597204966732557554674208896117345056632)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104656, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104978, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105084, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545848954083580738873844963315868257467954562747563323220304900889488063849706074213908737255148118550286294328084683929555272645084976540680605411760400388801535518874729339909752)

theorem n6Chunk03514_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03514Box n6Chunk03514Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03515Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03515Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103991, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104180, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104250, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320180035198570545355683688637973309086984390653675588648888497933258430400868171035047211516538298774499350097415917018387515867184735488939412560687178171367609225130865699896346592745527041798285062717341886386567474793062548182213675243257623003756408)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104112, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104347, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104453, 100000⟩ 802795305872361829380467667879945430621680360531768432240961479707176195008367198906282288893504514678435539045198871524042239738006665694800835975761222407638420141400581443024321903061581695339814521578905167238210471918064474600215076464988937230552838637151791934843772676610838234295889831719207541660713399331945833160277154373123294176756547875733770965285024676483526098625299337831709332687863135125302674877162524467539951805056572422008)

theorem n6Chunk03515_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03515Box n6Chunk03515Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03516Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03516Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104009, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104241, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104310, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135156962700112123162259430196208492541887310464508796318540303339334827588310562223768087179743726078050210182970629969965726867315934558583935662149457756900020870576365918965666376414395223823759876778783360014418666176460435484068035795855750443740043274167211882387568504

theorem n6Chunk03516_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03516Box n6Chunk03516Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03517Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03517Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103083, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103083, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710128640857935434100413023171848110194477633096297114524454034907932061948958414945225837186045035911535197365261532170899527985302943297458519140916095080281743323951746306481867648906608670845451143756446397428428737878664985650747511235788202646351636179717575133923239502463483644545351513720)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103204, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103421, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710128640857935434100413023171848110194477633096297114524454034907925997425160365300949226518893616354743529701019620847918206122377337796579212488125494022871433175571111046469934406869271438739585519195907734758388217317631865855442134808889391215282096273847397287398425865439466903859432486776)

theorem n6Chunk03517_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03517Box n6Chunk03517Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03518Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03518Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103114, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103303, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633047436580098762405576861885895282832362091423561800915522459065806298436082872801058569755304559081430975432712483810711959276640928434188011839537190926508656545180671900446438399777865222024897079187525295590556354871488539574501761456954843364480216192418726178200540190940450943142890565987326901844997469337464)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103357, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103516, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710128640857935434100413023171848110194477633096297114524454034907931682916221036645674694622678883944636278479090177291971249332510155410621786153511274305906352924908303779585639125314578726523763650514197669575616442358181107039409062730418817714215352695075191353741477066111654895919107110776)

theorem n6Chunk03518_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03518Box n6Chunk03518Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03519Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03519Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102625, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102625, 100000⟩ 339997036987492082338123999867879163057830773105128098145498599409455193408436960174483003402514433740335767158818052229000266268909209624415073064106975423570840469186552544551419410279956241385597455826486545545533755926008651780011650250998929775869965084647377431421476244376246582170710851719089322470172312657044196087364846511013034431325200385925542085794720482154136880765032465862206908560953082939885899097038091896)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102743, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102838, 100000⟩ 339997036987492082338123999867879163057830773105128098145498599409455193408436960174483003402514433740335767158818052229000266268909209624415073064106975423570840469186552544551419410279956241385597455826486545545533755926008651779938659833664529967803564788121751098487764824885402747494804708131514265643806584370097880336790393254356959764014825930367386479397670073964456041294323341216523095288200609257501784567973377912)

theorem n6Chunk03519_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03519Box n6Chunk03519Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03520Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03520Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102667, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102737, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710128640857935434100413023171848110194477633096297114524454034907931682916221036645674776812302345637972329119557097293981648560343536947534882166391939335834532707713070526041708891010335448378276190690998287590372076657775235952983229196820943164355798706946830731049128260086808303525560809336

theorem n6Chunk03520_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03520Box n6Chunk03520Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03521Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03521Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103447, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103636, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ .keep (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨53748401, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 383447040⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨53748401, 766894080⟩ .keep (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 511262720⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 255631360⟩ .keep (.splitA1 ⟨5198203, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103636, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710128640857935434100413023171848110194477633096297114524454034907931682916221036645677406880253119824652950564616582234813197019736066618857613620475260976741992591648524414555540090378739568180347954997352723540584741502863258798311522033696036760915240865488025320122396892666301091111637579640)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103567, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103851, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ .keep (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨53748401, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 383447040⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨53748401, 766894080⟩ .keep (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 511262720⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 255631360⟩ .keep (.splitA1 ⟨5198203, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103851, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006331670080583003158397555320079175208584162904615060079073021880126085289488192859867193516416774842590609026166110834030702239343430202037840108098983371949763056948893038348849644070829573548750116715553585016)

theorem n6Chunk03521_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03521Box n6Chunk03521Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03522Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03522Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103476, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103729, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006249480457121309895345964735114296696443680762438184364268665115438014250575490341488849735685847638756665562063381899618361960137289271600193520578126006865722408593703793311200083226897735063326139986826721144)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103595, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103943, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006249480457121309895345964735114296696443680762438184364268665115438014250575490341488849735685847638756665562063381899618361960137289271600193520578126006865722408593703793311200083226897735063326139986826721144)

theorem n6Chunk03522_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03522Box n6Chunk03522Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03523Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03523Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102929, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ .pruneDef .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103110, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 7988480⟩ .keep (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 143792640⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 143792640⟩ (.splitA0 ⟨4537757, 15976960⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 15976960⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4537757, 31953920⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨4537757, 63907840⟩ .keep (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨13613271, 127815680⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨13613271, 63907840⟩ .keep (.splitA1 ⟨10295737, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 15976960⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103110, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006331670080583003231396605202034298720693411078313575184759523077168258119272415708422562150006884158625928219230568418678559316337570864100192971158279727985369316584421115966448922161660919726782743658110613368

theorem n6Chunk03523_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03523Box n6Chunk03523Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03524Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03524Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103270, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103365, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨53748401, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 383447040⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨53748401, 766894080⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 1533788160⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 511262720⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 255631360⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨53748401, 306757632⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103401, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633047436580098762405576861885895282832362091423561800915522459065806298436082872801058557626256962982142419540215418466561888335367418936792543451990679691624089794099849493653289267542512185049043633500721510136379260753771728019851623637529733812142383758967707226312687541768913003851833625930835736415490534766456)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103388, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103612, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320122757390733595433274851070105959410002947175331247343827571060457113529399512003205955432656824847245389544821287798895877369229329816611736240145218652424655677727519487168270897488795480645059300850367615798219402839170070471671936692764560068147064)

theorem n6Chunk03524_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03524Box n6Chunk03524Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03525Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03525Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103303, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103500, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320122757390733595433274851070105959410002947175331247343829615033853808272857463248085309163170377033728323221219958737896574263768502029681562927457294189953430836851041251527782139711362078544041363451458897327685069450360248578472664010419930926643064)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103420, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103656, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨53748401, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 383447040⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨53748401, 766894080⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 1533788160⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 511262720⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 255631360⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨53748401, 306757632⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103710, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633048909250314841614768473732707577201423871270302950453066843005031142582163071464948551766052572109466003101225716968763555813493808391527521764678615217916401109331471014170707596867421580317767361526153957245334391173336814000320463890167815010845794112993907676227215343646690000385426450836697553043598637234040)

theorem n6Chunk03525_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03525Box n6Chunk03525Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03526Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03526Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102704, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102845, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466003619412506347123141725469793674232364657832466919015570768238651947208232117262339335966750267045320425059174750282040164978730272206323112770965448780499017620326573345441103660087064455691224147727972117739384)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102743, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨648251, 2396544⟩ .keep .pruneDef) .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 2396544⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨102956, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466003619412506347123141725469793674232378508334949412869478176491515369000645545370567023094048180177133665676386071208276030066022495881878583923416727387060866705588540501018191560247814869811717667724456824895352)

theorem n6Chunk03526_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03526Box n6Chunk03526Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03527Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03527Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103427, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103608, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨7678343, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103801, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320180035198570545355683688637973309086984390653675588648888497932736300508409575580847928522746017954029929278839713430238548099675958837718257419258065098418161783566582635031656379717579742525383312831531174410281146086607649261271602264334667468994424)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102998, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .pruneDef .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ .pruneDef .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103270, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 7988480⟩ .keep (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 143792640⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 7988480⟩ .keep (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 143792640⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 143792640⟩ (.splitA0 ⟨4537757, 15976960⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 15976960⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103304, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320180035198570545355683688637973309086984390653675588648888497933293239060365408968801856273601843055390600633264693515613932031486225544650686048951624732265958165750519687614846832375562093236384480572342114004531459315574883672346423877946992227743608)

theorem n6Chunk03527_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03527Box n6Chunk03527Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03528Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03528Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104725, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104914, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105058, 100000⟩ 802795305872361829380467667879945430621680360531768432240961479707176195008367198906282288893504514678435539045198864732549594491077419308043694179427329390169185482677832700425973263996117924130570918882863563457914322628932997676523338945626165613087780060049269303427995297024024612384408708119967400744758484817602090102654931950815492607864693137138034366701953926411982920441962544834556023117035329239581360156989595522970681741840100063096)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104849, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105195, 100000⟩ 118471676408022699017876222721649143683711051761834653120801897552352183761258143102375943796931793319837898088703695153542719310953454468608635658244061535727556658345470356861649624662733966638447302934416313687847049376449289670515475606388007361660225599952732061619613975212652761570474680542144070383517678430009707149284365643012130907605775901505860451637417135318450923323196841550444065868723896080174013259846291052912704715233608128147179623428768698693496)

theorem n6Chunk03528_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03528Box n6Chunk03528Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03529Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03529Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104741, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105063, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105226, 100000⟩ 118471676408022699017876222721649143683711051761834653120801897552352183761258143102375943796931793319837898088703695153542719310953454468608635658244061535727556658345470356861649624662733966638447302934416313687847049376449289670515475606388007361660236372752153244419403472785253133533982734816315493737974249170649654051774232112424196951085305064208705138630255173308489037320804771334392224575471626609390959382892480189930707843296609634872001063911250168608632)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104864, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))) (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨13401, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105232, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 76689408⟩ .keep .keep) (.splitA0 ⟨3489269, 76689408⟩ .keep .keep)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .keep) (.splitA0 ⟨3489269, 25563136⟩ .keep .keep))) (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ (.splitA0 ⟨3489269, 76689408⟩ .keep .keep) (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨17446345, 76689408⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨13969, 100000⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105232, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 76689408⟩ .keep .keep) (.splitA0 ⟨3489269, 76689408⟩ .keep .keep)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .keep) (.splitA0 ⟨3489269, 25563136⟩ .keep .keep))) (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ (.splitA0 ⟨3489269, 76689408⟩ .keep .keep) (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨17446345, 76689408⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨13969, 100000⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105411, 100000⟩ 802795305872361829380467667879945430621680360531768432240961479707176195008367198906282288893504514678435539045198864732549594491077419308043694179427329390169185482677832700425973263996117924130570918882863563457914322628932997676523338945626165613087853059377620534529410744407482638682587698277051380731587875387969165201329241721681036522877845070622073598140589316423701547840102725832349892669664366046525086100712883162293810982691605542776)

theorem n6Chunk03529_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03529Box n6Chunk03529Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03530Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03530Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104175, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104360, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ .keep (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104501, 100000⟩ 5439952591799873317409983997886066608925292369682049570327977590551283094534991362791728054440230939845372274541089756082889309808292111394898853006375219181346665967950080557518073287999293102502298874530213983783986191520052455119437225504185787970300187543445627083733514529095355336467452175577945231247775932323151259724225337323580870604879526529920057443350642855983529609728416162915492586651971167418786891620274370424)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104197, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104405, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ .keep (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104565, 100000⟩ 802795305872361829380467667879945430621680360531768432240961479707176195008367198906282288893504514678435539045198871524042239738006665694800835975761222407638420141400581443024321903061581695339814521578905167238210471918064474600215076464988937230552838637151791934843771687289232341877753589709123463071953258806549428312917498120898922587856121748265089699680779704303567707939595273274351927227725908120462804692542116894868285377967977625464)

theorem n6Chunk03530_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03530Box n6Chunk03530Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03531Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03531Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104973, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105365, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105365, 100000⟩ 802795305872361829380467667879945430621680360531768432240961479707176195008367198906282288893504514678435539045198864732549594491077419308043694179427329390169185482677832700425973263996117924130570918882863563457914322628932997676523338945626165613087780060049269303427995297024024612384408734935583260629952683965652086514347186909547133792651448584260921810230014073505936524190558878641411403180751702211683067664755219416110574609138112231288)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105206, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105536, 100000⟩ 802795305872361829380467667879945430621680360531768432240961479707176195008367198906282288893504514678435539045198864732549594491077419308043694179427329390169185482677832700425973263996117924130570918882863563457914322628932997676523338945626165613087853059377620534529411733729088531100723933583231494349049466126353070945765834234222497815581582336310424113770275473158735079160832307544915335045456359568461668374667925971235064840542909593464)

theorem n6Chunk03531_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03531Box n6Chunk03531Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03532Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 1024⟩, ⟨1, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03532Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105076, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨498467, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105076, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨498467, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105352, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135156962700112123162259430196208492542141675028751344470475112138724524006963850428812486752512748363960398371058765959022177985818419997531343571946875711934120022250793690155560608832648878397828463245596188237544628562740248157127967007782615226021399112756388692518991736

theorem n6Chunk03532_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03532Box n6Chunk03532Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03533Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03533Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104436, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104707, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135156962700112123162259430196208492541887310464508796318540303339334827588310562223768087179743726079039535562825472927749089192949104306993351975475525532996701471154255065015956237244512914195457234395941587186858254297710795391879670560518567625581867378529682620377692024

theorem n6Chunk03533_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03533Box n6Chunk03533Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03534Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03534Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104758, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105103, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105286, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535218189568005144007078478425156034510195395935048921479366835963347781929940821350350882677440110110063740876232587684262869785758827351006841950902554898067832658279494866422970475904681215141795487042604794987016113515382513266051113026498582269434221783594972081331852329278462666112139834102004779001877039046792428741636127722356334338865500232658236298483211726976888)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104991, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105271, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545848954083580738873844963315868257467954562747563323220304900889488063849706074213908737255148118550286294328084683929555272645084976540680605411760400388801535518874729339909752)

theorem n6Chunk03534_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03534Box n6Chunk03534Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03535Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03535Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104889, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105145, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528686300104259542144012479115120173589484598129214195657690819668376650189974465488754454928733103661010896187941287425607441074193475507530176295219272216826922249164876245869354813141184738527129434542711229964089090229452559237396083302328532376166221987106338169333184120)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105009, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105312, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528686300104259542144012479115120173589484598129214195657690819668376650189974465488754454928733103666946825823295796243059501578665008068373510383329430276487072926346381649559708035568950193512032886842850504010504783854716867914780405566121263116743526606355973079804900984)

theorem n6Chunk03535_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03535Box n6Chunk03535Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03536Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03536Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104220, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104451, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545848954083580738873844963315868257467954562747563323220304900889488063849706074213908737255148118550286294328084683929555272405632548280385471293268677396565725578446741498721912

theorem n6Chunk03536_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03536Box n6Chunk03536Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03537Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03537Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104257, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104515, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104831, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135156962700112123162259430196208492542141675077267534854872266362130133021417055280590731725961473296433050093016132191814826439091384013652446788236274922582650712944938026594123823237621489584199415693242502118371139714450377826076913439532269529602476699941181982841993080)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104377, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104794, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105032, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373520050956910518218990785706238976147682839141049867270781426735302696240077755964321530431970684032489293693417272057509709966043646365533873510496276212939855311130561385022826829241563767532916572079887420419411807271269441173112)

theorem n6Chunk03537_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03537Box n6Chunk03537Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03538Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03538Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105113, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105440, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545848954083580738873844963315868257467954562747563323220304900889488063849706074213908737255148118550286294328084683929555272645084976540680605411760400388801535518874729339909752)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105235, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105609, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545863793907669125145888593467129436299356670810219077004601467310184589655213599714349687521948764424686783525102241526872036440466381483954216993686612945167709559312295881307768)

theorem n6Chunk03538_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03538Box n6Chunk03538Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03539Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03539Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105130, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105480, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545863793907669125145888633690553226127147969532293898330283967197353327781507223942302162799016187435463202234179173013143659777028932185251865907258354252847179750242416376379000)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105251, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))) (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨24081, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨498467, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105251, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) .pruneDef)) (.splitA0 ⟨498467, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨24081, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105578, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨24838, 100000⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105648, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317678204034154376592555796399031826767101880423408541912825065262086832162524452177270287988082590120188835788090271970651996310887255673690551547677340965623820502412691726808382698570705431698645601259475157949231564793598718234914524036323317084812920)

theorem n6Chunk03539_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03539Box n6Chunk03539Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03540Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03540Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104479, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104864, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104909, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373471534766526121064767380097224522942831060896076418545863793907669125145888633690553226127147969532293898330283967197353327781507223942302162799016187435463202234179173013143659765056310772237109201333768103235389253221016984319608

theorem n6Chunk03540_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03540Box n6Chunk03540Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03541Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03541Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103601, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103906, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ .keep (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104043, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006249480457121309895345964735114296710294183244932038271683621882824777962553385581675079956662719134907578970073169916205310134376001600559746909005816020428652686489952613424527120918717828841819353296036919160)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103158, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103340, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨30887211, 127815680⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103477, 100000⟩ 50174706617022614336279229242496589413855022533235527015060092481698512188022949931642643055844032167402221190324920980886833424963858622478625003067710138620059483107699471305035413294387307970352599291812161547644143868975680381466006249480457121309822346914853159173212035441327689801894933318033975764185743804571685942204229927703711790219330833579734099080576261545659015134957731639516581232886284036083850893449897657837919043098615707512)

theorem n6Chunk03541_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03541Box n6Chunk03541Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03542Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03542Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103958, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104229, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054098691780981647883615503799127980362743057435369993745381579320180035198570545355683688637973309086984390653675588648888497932736300508409574591526322630327881712019845200250953289713151694828599181466033047669164672290693102300978390059476421326894038460825955426071037183276306216423028853698930597907578874197880)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103389, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103662, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103993, 100000⟩ 339997036987492082338123999867879163057830773105128098145498599409455193408436960174483003402514433740335767158818052229000266268909209624415073064106975491192540454551704077650911879594081875798055188450041377924505823805817832954847281705160697113936633454692392413125869724794821174398207504669752090679355264910601135429545056155283678476159596235057257722161013155788786520147392150880645726500210632606960502389467477880)

theorem n6Chunk03542_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03542Box n6Chunk03542Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03543Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03543Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103782, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .keep) (.splitA0 ⟨7678343, 143792640⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 47930880⟩ .keep .keep) (.splitA0 ⟨7678343, 47930880⟩ .keep .keep))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .keep) (.splitA0 ⟨7678343, 143792640⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 47930880⟩ .keep .keep) (.splitA0 ⟨7678343, 47930880⟩ .keep .keep)))) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 28758528⟩ .keep .keep) (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .keep) (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))) (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 28758528⟩ .keep .keep) (.splitA0 ⟨7678343, 28758528⟩ .keep .keep)) (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .keep) (.splitA0 ⟨53748401, 143792640⟩ .keep .keep))))), ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨14607, 100000⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104006, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨53748401, 1150341120⟩ .keep .keep) (.splitA0 ⟨53748401, 1150341120⟩ .keep .keep)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨53748401, 383447040⟩ .keep .keep) (.splitA0 ⟨53748401, 383447040⟩ .keep .keep))) (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ (.splitA0 ⟨53748401, 1150341120⟩ .keep .keep) (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨53748401, 230068224⟩ .keep .keep) .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨376238807, 1150341120⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨15104, 100000⟩⟩), (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨376238807, 1150341120⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨376238807, 1150341120⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104045, 100000⟩, (some ⟨(.splitA0 ⟨376238807, 2300682240⟩ (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨376238807, 4601364480⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨376238807, 9202728960⟩ .keep .keep) (.splitA0 ⟨376238807, 9202728960⟩ .keep .keep)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨376238807, 3067576320⟩ .keep .keep) (.splitA0 ⟨376238807, 3067576320⟩ .keep .keep))) (.splitA0 ⟨376238807, 4601364480⟩ (.splitA1 ⟨5198203, 15976960⟩ (.splitA0 ⟨376238807, 9202728960⟩ .keep .keep) (.splitA0 ⟨376238807, 9202728960⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨376238807, 1533788160⟩ (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨376238807, 1840545792⟩ .keep .keep) (.splitA0 ⟨376238807, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨2633671649, 9202728960⟩ .keep .keep) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨376238807, 1150341120⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨15179, 100000⟩⟩), (some ⟨(.splitA0 ⟨376238807, 2300682240⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨376238807, 4601364480⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep (.splitA0 ⟨376238807, 9202728960⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨376238807, 1533788160⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep (.splitA0 ⟨376238807, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨376238807, 1150341120⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104181, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154763066616215642571164309878717083319745730261000084922245698512534393893385257444045712724496316939020247845092917880598852745808617032497807780732111965575935122634721217579736896174539019222703803532270984921294595214594207755134710641787850791708156184831353483016314675012961331258053851836751233399389671723047175071196134296221304)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103225, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103496, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨30887211, 127815680⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103757, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633048909250314841614768473732707577201423871270302950453066843005031142582163071464948551766052572109466003101225716968763555813215339115549589736216524137355825452668735807633060104303909664443426396741321646742865543072742398545531708159436941805747391596592141210451122850765840800870290053734385013108336500373112)

theorem n6Chunk03543_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03543Box n6Chunk03543Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03544Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03544Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104011, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104325, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154766543860450008998938459898373683042698955205248230188293054722888897094902708303178437304869618074531876232612043681131868132316747086186675544774242749088163007757349432044567643465486157076666057128220166499870075478111607252198052728509151080114125710951147716256673337452649316283777123544861829077735956035492172326658533701940856)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103453, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 71896320⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103937, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104142, 100000⟩ 7404479775501418688617263920103071480231940735114665820050118597022011485078633943898496487308237082489868630543979756927616256102007256425787527773633048909250314841614768633399932339979008803780119993400152128401131977418766391668728334872526996803825053142735072005258457182115365825102008856848932070278355077527565123434171268431996377199192377102380899299668412654338922145886325531843026303357923784830185803078714349479911054725412163256668409735286871258744)

theorem n6Chunk03544_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03544Box n6Chunk03544Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03545Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03545Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104317, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104509, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934728254214709410290323681666855347953913125604424115773787572782642564828644256142209329386689202205663334873315906302872825733879881878193507966949524892867978279320638245959650909244908265179577778123361023043696305544082703219891846649257509411973840872420863780500168813016696)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104437, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104579, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨24424883, 76689408⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨24424883, 153378816⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨24424883, 306757632⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨24424883, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨24424883, 204505088⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨24424883, 102252544⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨122124415, 613515264⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨24424883, 76689408⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104810, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528686300104259542144012479115120173589484598129214195657690819668453702961969808208300279880193431162765279009722723546751463175399397345556394734746225922838928658399214131615395310962806463561007226688996221169349911307068909543476789898589635051733975321085932234113250936)

theorem n6Chunk03545_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03545Box n6Chunk03545Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03546Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03546Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104342, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1597696⟩, ⟨0, 1⟩, ⟨662359, 2246760⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104697, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856129204242002845058075995020845563567032369203613497751899300899723484580906794768260188630840764731420876551301565206079884582466054100796129435502596012253984907449198340049145351589625298858974025941727968708304494124985229576286000840747515322801026680)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104461, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104740, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104775, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496455134126373855624401115006166259627710466467905346241413806744910627161988956037066771394903749530999318119220499559782794774468198556376310722292784073429374307396521706795952857572275072495464558244770638354970337455720543902580329331948823525160568)

theorem n6Chunk03546_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03546Box n6Chunk03546Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03547Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03547Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103809, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104001, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444364426290397746433305399641661893186681472283938297661801735348443331920555736833291371773294251573915063508984383288610147948736759382012981374338582338159352348485069200450751153017327211109418660260182576169286523489557651127309617442239183008687317795014751475978692729320513905132486353688743837058976041390227949654138520918746069024454788601312888)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103927, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ .pruneDef .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104211, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154763066616215642571164309878717083319745730261000084922245698512534393893385257444045712724496316939020247796576727496201698522403008018044602928953866992127210190162069495622370663381890565949739787411122341211626909135404184322997373919827533410581680163471479331729368066911179393083159407244056682921995589186939960022500042220205688)

theorem n6Chunk03547_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03547Box n6Chunk03547Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03548Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03548Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103840, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104080, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444364426290397746433305399641661893186681472283938297661801735348443331920555736833274466348297910286031788635867054757201544834303603493304886631572676001282198521382856286288934524729395122041643551573188818629747158623168628508442275994962239069929304677182524590566304234890155316214277849688417319952314133894270597789894689805586623317254764313933432)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103957, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ .pruneDef .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104290, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373520050956910518218990785706238976147682838584111315314961889283857439238160042744827276249632566012655029746185752656222282517089978302299029045018653240268817472477470410248168389926294236972587784471493401933556341228883070645880)

theorem n6Chunk03548_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03548Box n6Chunk03548Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03549Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03549Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104557, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104857, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104927, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856129204242002845058075995014781039768982724925687796625092650293251273576544698630998266607301503197489716839071571421592984277971961402760461180790988277706661413732619092881015737767258167206060157492547191187420440473627771830998974321871749441717237368)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104790, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105023, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ .keep (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105128, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856129204242002845058075995020845563567032369203613497751899300899723484580906794774196118266195273548872937055773097766923036960721846402851091853008478528301806988072014648307989895394464709892115114842684074342782500556438839512957914622840763916997850744)

theorem n6Chunk03549_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03549Box n6Chunk03549Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03550Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03550Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104694, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104974, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496455134126373855624401103635184138284180735039915307318626181270559928051014844666008949629496029790147743845067896918240154420019095058538400555825265384961381386710307061056183257487860503891611545492927797759115506193223438421893669396237136977950328)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104812, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105069, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ .keep (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105173, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496456029092121307966938741722182065622883570094264437651517726315863125271765004029683534105434603790999320274680502349996401663701283586206875059420634526509960779908622972178766468664831355843177916216947416015855921269311152503358918652695226506245752)

theorem n6Chunk03550_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03550Box n6Chunk03550Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03551Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03551Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104045, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .pruneDef .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104423, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317792759649828276437373520050956910518218990785706238976147682838584111315314947049459769052966116412593566097418230457949999275961889186235525756711582452801858469889125463587196894467302684581114820851422724267836872082737402200205374043848205680473720)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104164, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104398, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104588, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317678204034154376592555796399031826767101880423408541912825065262086832162524452177270287988082590079965411998262480671929921489561573173803382809551047341395867244913809391354949152778484151011160134159049351039056723832581799231085838855399566434858616)

theorem n6Chunk03551_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03551Box n6Chunk03551Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03552Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03552Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104074, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104286, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104461, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317678204034154376592554243880939526058166731443920079410269808376069715465913313125232261937129903743302504909681443324174045823156558542617345376097296850809428667014509229405914930574157236248133129112257854001669669622120622863506112714130420326168184)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104192, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104450, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104773, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856129204242002845058075995020845563567032369203613497751899303089694981039560499721958489238207761048950631039508207492435019610971858598380039711541562482792317067175637797152210630719736765756356532983101403641832700229692108607576012675661486845366597240)

theorem n6Chunk03552_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03552Box n6Chunk03552Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03553Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk03553Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104369, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104627, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104627, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828081280819469470354219082887566901094823221128897669738173328676613125602479939359934533173506398421338922201824534268903709534568974504981219230422576829847939077198662711040852369351004896973993953419629450500343177251809777161653419713569909593970168173597382956525343662499164046088929385594482891889325864568)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104512, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104679, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828081280819469470354219082887566901094823221128897669738173328676724996320911416253943977912774853253550435294783879812046051946796883197216965738593090302670435636413570966795653318171938197553357114857168414044336396696671349516151998088143983102155162877463165550388798894367783069693183836909461689899066816120)

theorem n6Chunk03553_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03553Box n6Chunk03553Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03554Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk03554Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104601, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104824, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496426495222455380663196684851250463445690013300743136666101119763850534294419385307940316915216187094414621836752537124504636675183306122091544631319796396345826710217808989080384014876406603286560886132120432601841449110697008541585487689323809324103288)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104628, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104841, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104875, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828081280819469470354219082887566901094823221128897669738173328676724996320911416253943977912774853253550435294783879812046051946796883197228837597863799320305346461326479003215889409941295468792295881232537777046138788103654322488873214773471960652684224254382340270647420125603529570733258325463249400657899648632)

theorem n6Chunk03554_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03554Box n6Chunk03554Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03555Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 1024⟩⟩

def n6Chunk03555Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103872, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .pruneDef .pruneDef))) .pruneDef) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104161, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135148509987613952518317678204034154376592555844915222211164256103829017556366029917039774867059293550272646476302174861542650917768155353666706382267217147704077857599354430588764646956492233555476870778914332064248214878295803500947496397638422067288916954440508726822008440)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103905, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ .pruneDef .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 2396544⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104244, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359476509332630735826533447616378092061397366115470021316173568532273340828793321487494488689777369275077083143795886949710824999455840361533875337063619971006886624289599010313237335883172446026998374989772960585637612308208259921528)

theorem n6Chunk03555_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03555Box n6Chunk03555Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03556Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 1024⟩, ⟨1, 512⟩⟩

def n6Chunk03556Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103988, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .pruneDef .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104323, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 23965440⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨3788837, 47930880⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨3788837, 95861760⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨3788837, 31953920⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨3788837, 15976960⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨3788837, 19172352⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3788837, 11982720⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104358, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359476509332630735826536077684328866248150986610411461380500407772539397906905591751825691638099475515059714481213833271858567772750956238707756809626215082735114240334163615102662500670468275248156542206163833417826356525004546864760)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104021, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104235, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104533, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496427390188202833005733934808725315607159061110220151373349470644586917714612392473655680758686331863692240194448145280873068300188701106245204610191530781370031933091771893821683216685285688473114801816654883338124588035270162527229454357474862683354744)

theorem n6Chunk03556_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03556Box n6Chunk03556Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03557Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk03557Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104719, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104953, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105022, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496426495222455380663196684851250463445690013300743136666101119763850534294419387286583528700052459605250405853815251604703479481289717689554725015682384004047886960192545539171837887911797204917058950458598243428410484769388375185244659258036325858113144)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104745, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105003, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105072, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828081280819469470354219082887566901094823221128897669738173328676724996320911416254332107435850030487337680166899505455240216443993364759897253474476033013453390631604549663599963339225175820774463419431203591724300441638406998548882684526866325616932000329384126332297976886604169318896445265231852597042822477432)

theorem n6Chunk03557_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03557Box n6Chunk03557Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03558Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk03558Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104837, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105116, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ .keep (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105221, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496426495222455380663196684851250463445690013300743136666096739820787999668015021830269478440308831342398099689630811035056060455387792605497176723246283124710140828323519469432749325299989318409769214726491500719342143381219965841289902440840583529854584)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104862, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))) (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨30330, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105166, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 3994240⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨1987077, 7988480⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨1987077, 7988480⟩ (.splitA0 ⟨3489269, 25563136⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨662359, 3994240⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 7988480⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨662359, 7988480⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105270, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828081280819469470354219082887566901094823221128897669738173328676724996320911416254332107435850030487337669893196572739115400671852259714468166840254076298853390461148911386891117558840971917528522788464140129556290753545685615843003685071605823041097210124168997827509900490797652880883458356325644378722700588664)

theorem n6Chunk03558_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03558Box n6Chunk03558Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03559Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 512⟩, ⟨3, 1024⟩⟩

def n6Chunk03559Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104105, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104341, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104651, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359476509332630735826536077684328866248150986610411461380506343702174752415723050516234128141958868454450642668294834524887707602350201865300566264133699952588355635656134253475015153393471844897994931416672998255578510713662557615736)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104137, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104511, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨185653013, 1150341120⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨185653013, 2300682240⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨185653013, 4601364480⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨185653013, 1533788160⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨185653013, 766894080⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨185653013, 920272896⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104728, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359476509332630735826533447616378092061397366115470021316203248180450113372880575086087308017158846641597251417156045158382369854287223880147839155335469568100079962619074686799360607024983893807847639642668471855132741467246209496696)

theorem n6Chunk03559_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03559Box n6Chunk03559Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03560Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 1024⟩, ⟨1, 256⟩⟩

def n6Chunk03560Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104222, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104618, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104847, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359670574094168324443429700120386679067558097362551048456898725206928008784808867738737382856958098625231950943401167128087209938445782802443748307528891724303560283724515313305267175237076993153325777742535317184984948757124592662136)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104369, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104672, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ (.splitA0 ⟨185653013, 575170560⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨185653013, 575170560⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104923, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359476509332630735826533447616378092061397366115470021316203248180450113372880575086087308017158846641597251417156045158382369854287223880147839155335469568100079962619074686799360607024983893807847639642668471855132741467246209496696)

theorem n6Chunk03560_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03560Box n6Chunk03560Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03561Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03561Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103340, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103528, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 71896320⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 71896320⟩ (.splitA0 ⟨53748401, 191723520⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 191723520⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103599, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154763066616215642571164309878717083319745730261000084922245698512534393893385257444045712724496316939020247845092917880598852745808617032497807780731555027023979289246771063791305892614530589422859811715741090490436269517430822593748396348705343973333347880205747549026813240002327062779309491043142848374281495832403712850372244392081016)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103376, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 17974080⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103611, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154763066616215642571164309878717083319745730261000084922245698512534393893385257444045712724496316939020247845092917880598852745808617032497807780731555027023979303097269772322734978461319524968521465414387432918152789987170918541664757823915923702371550698161461857524031450559448783442399404315021573154424250505736227967691485731059320)

theorem n6Chunk03561_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03561Box n6Chunk03561Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03562Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03562Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102851, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef)) .pruneDef) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103035, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 143792640⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 143792640⟩ (.splitA0 ⟨4537757, 15976960⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 15976960⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨4537757, 31953920⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨4537757, 63907840⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨4537757, 127815680⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨13613271, 127815680⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨13613271, 63907840⟩ (.splitA1 ⟨10295737, 143792640⟩ .keep (.splitA0 ⟨4537757, 25563136⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 15976960⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103104, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154763066616215642571164309878717083319745730261000084922245698512534393893385257444045712724496316939020247845092917880598852745808617032497807780732111965575935122634721217579736896174539019222703803532270984921294595214594207755134710641787850791708156184831353480366044077845384836883107600722373459658163826409618737888786832357291640

theorem n6Chunk03562_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03562Box n6Chunk03562Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03563Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03563Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103618, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103798, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ (.splitA0 ⟨376238807, 1150341120⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨376238807, 1150341120⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨376238807, 2300682240⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨376238807, 4601364480⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨376238807, 9202728960⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨376238807, 3067576320⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨376238807, 1533788160⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨376238807, 1840545792⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨376238807, 1150341120⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103944, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444364426290397746433305399641661893186681472283938297661801735348443331920555736833274466348297910286031788635867054757201544834303603493304886631572676001282201003350552272763133473441321706012120934753587938901402522327675595377552194246729700230493500379539207512644782537941862247184218323228070964306993712754342097183369733237398562100340039355954808)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103073, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103345, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨30887211, 127815680⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103413, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154763066616215642571164309878717083319745730261000084922245698512534393893385257444045598168880643039175430169957183181244889858851928349887690014933302721319913725857907924828945641331411986753326120940129990488693070556735938500969345249800659580711834958100528186268573292674357368022077848486870034143693153306064676978880754337937016)

theorem n6Chunk03563_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03563Box n6Chunk03563Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03564Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩

def n6Chunk03564Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103340, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103743, 100000⟩, (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 47930880⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨7678343, 95861760⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨7678343, 191723520⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨7678343, 63907840⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨7678343, 31953920⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨7678343, 38344704⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨7678343, 23965440⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103743, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444364426290397746433305399641661893186681472283938297661801735348443331920555736833274466348297910286031566684361686576252210394663355975717966641841587670138091671384112280989951263277404577466255135281538251221762112011861080088052581021983874625186983818728581426487465767019016319660442466829782196505110415222701386256709439192818385547645310666765944)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨102934, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ .pruneDef .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 35948160⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103211, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102771612913741190002104206470223801678587422001519773719703554742275789641159654643159731142797106919479783209771344143052462909729718419213642346269917066699002846325490664172258271790349763408607444202193871441779190868183565897941263485815455311493857069875057347889273530450346368991343356639018371069101336598612585538902131505937372988031336636532654739074976226393888819596825483977272722665505086746569767106115828507568974738012963383201461880)

theorem n6Chunk03564_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03564Box n6Chunk03564Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03565Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩

def n6Chunk03565Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103688, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103912, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨53748401, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨53748401, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ (.splitA0 ⟨376238807, 1150341120⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨376238807, 1150341120⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104099, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444877576966182863303055046355873972100238403444193035096240596862069929464845616203588274209424453753472354556392822130487824511160531680101978555188108783451274436948171049341949645904574459744100714763843077943847818769531902121081609340957396621525737557282678762695206003183863451256113969592809616206894305669714990768211801149050475003800116985820792)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103153, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103644, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨30887211, 127815680⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103710, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541117980136916288262868065605234536343992111223349619924721816952043618325108970383984472897044572436823940771135631047563109272237628662199282400845368916692964184673312627000010409545150012875108293809050758524707705299316898504439199387296130817687533709855635372763871969020145221805339371223459147225710960025587461701710219979974120476625264072669675621798369489143373829281432333677762548886864765147701659740806734755100280)

theorem n6Chunk03565_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03565Box n6Chunk03565Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03566Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03566Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104909, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105189, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793750561361410854697410728687932428033855755343429087663851737362910024827586500891271483101582465265252950791307232987391036980420308450763241570419969111541603464218434018615464095161949732924178266880890236980867375106865858105354452134000805418939681042987042711495210616)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105029, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105355, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496455134126373855624401103635184138284180735039915307318626181270559928051014838730071766350137569255382756264373359537305942148494104240168301913691371579871785001412509337772748189608663342754205873130915002113036097856439107999147025166169046011836024)

theorem n6Chunk03566_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03566Box n6Chunk03566Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03567Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03567Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104931, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105234, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496426495222455380663196684851250463445690013300743136666101119763850534294419385307940316915216187121230237696637731323652686671594998377050276272504583151792949597661337049227477971130425796787944235647677968974400805029019134370099315925182148668520056)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105050, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105399, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539146921609173340745073448078049757963592180292516302747007813672709558239028020926828081280819469470354219082887566901094823221128897669738173328734002804157861338663169675303199707468781158511240810509743172855698185360719408926060880590126190729863952652562500682565212020057661663252060427943607789161819282041576897489320926253095478408040516538840831366510020776649070065033899379061738141304)

theorem n6Chunk03567_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03567Box n6Chunk03567Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03568Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03568Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104297, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104565, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359470444808832686182258151983202059597544514399407099284371060423362997990461623488401950239590311965976455579085302580130470061006573382088463723580833391407251490821670754736844647272875498925977261553286317316778361830262032529016

theorem n6Chunk03568_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03568Box n6Chunk03568Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03569Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨7, 1024⟩⟩

def n6Chunk03569Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105149, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105428, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105521, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874767645893457283039924095518098999952797021570285633844560871770776361066240408077528669394679263200856128975130771497258386359664509570370274799151774419259872416951625151546686360761463284904469523274929875121187891875061937914957747780067720149588034514546617167223942559942044163907977000184945171692831409830867967704313950379315498037421159724661307000

theorem n6Chunk03569_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03569Box n6Chunk03569Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03570Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨7, 1024⟩, ⟨1, 128⟩⟩

def n6Chunk03570Tree : CellTree5To9 :=
  .split 0 ⟨14853341, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105601, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 143792640⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨14853341, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105927, 100000⟩, (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨103973387, 287585280⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨103973387, 287585280⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106020, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274891767253291418078023481434542655382684023846897166456591877411681619989029724151188852727511310336320226403131781262195695264286003514210644760765955700976907650836127910595750332883896859911832910220691268595019879886656168752760)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105327, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨21094819, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨21094819, 143792640⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨21094819, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105747, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274891767253291418078023481434542655382684023846897166456591877411681619989029724151188852727511310336320226403131781262195695264286003514210644760765955700976907650836127910595750572336327974702352440632176377402768719304916775433848)

theorem n6Chunk03570_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03570Box n6Chunk03570Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03571Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨7, 1024⟩⟩

def n6Chunk03571Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105170, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))) (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨28996, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105447, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105564, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539158097041272108020011538411030500233910505066635921237639946581306741536282195701558678126371959877844211097823911194636737699530804769412325794869768773773012753889562699109779715877361310569745023741254069715235062020338438601881707627895786970838668597922561961975344921017530962391055809068836563152508195853223968647187704582073548381639854429591125530906022985804407387545593023285958243960

theorem n6Chunk03571_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03571Box n6Chunk03571Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03572Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨7, 1024⟩, ⟨1, 128⟩⟩

def n6Chunk03572Tree : CellTree5To9 :=
  .split 0 ⟨14853341, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105623, 100000⟩, (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .keep) (.splitA0 ⟨14853341, 287585280⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨14853341, 95861760⟩ .keep .keep) (.splitA0 ⟨14853341, 95861760⟩ .keep .keep))) (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .keep) (.splitA0 ⟨14853341, 287585280⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 95861760⟩ .keep .keep) (.splitA0 ⟨14853341, 95861760⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨14853341, 57517056⟩ .keep .keep) (.splitA0 ⟨14853341, 57517056⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨103973387, 287585280⟩ .keep .keep) (.splitA0 ⟨103973387, 287585280⟩ .keep .keep))) (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 57517056⟩ .keep .keep) (.splitA0 ⟨14853341, 57517056⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨103973387, 287585280⟩ .keep .keep) (.splitA0 ⟨103973387, 287585280⟩ .keep .keep))))), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨31288, 100000⟩⟩), (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 143792640⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨14853341, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105948, 100000⟩, (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨103973387, 287585280⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨103973387, 287585280⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106065, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274691637967955779816849303229407261725916820388811777219759138463180185315567507042730512865226121239393531887111687363919053868589586130201740890207380451933090713265586286096614053963960855377955100314175228783496587638419265910392)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105352, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨21094819, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨21094819, 143792640⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨21094819, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105794, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274691637967955779816851933297358035912670440883753217284091913633081596902497256183182047231303269779804588720379826158144667360074014219310597399923505543835022277172971612037039271028227534390773726557539279752604062703305740482168)

theorem n6Chunk03572_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03572Box n6Chunk03572Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03573Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03573Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104622, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104986, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274885702729493368433745555733415848732077551635892804360454615489658080727495792991476622733726823436015732310433745593940983656551456190716537070611331350034519091861703228543885134680972116510805202982309735738258100482146540418680

theorem n6Chunk03573_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03573Box n6Chunk03573Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03574Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03574Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104661, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105055, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105267, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305592043022850974403260764086529710328292165756729554862111655345503013189131403377450402784407455512104184232434348011697271490296052798324051013057107547003979000916818022778363616204685964188178508753906764911506940843547389270341440772362646127913557243534068410566160550292198617432574911076750121615275109169275350986489306962949752)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104779, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105219, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274691637967955779816851933297358035912670440883753217284091913633081596902497256183182047231303269779804588720379826158144667360074014219310206289016049322506458735600797011430117389096643674630651587591263238543049502055718528185976)

theorem n6Chunk03574_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03574Box n6Chunk03574Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03575Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨5, 1024⟩⟩

def n6Chunk03575Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104955, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105280, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105420, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750394021658368913308972883010609008789529920705685755315075949610194499860010853331229369918288934733793749628591379318215496426495222455380663196684851250463445690013300743136666096739820787999668015021830269478440308831362509811584544706684417097952696561796716225454134873191295482993906165514543069790502800765660124356261539287999071219661850790059209757360491057038980728)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104980, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))) (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨32245, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105329, 100000⟩, (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .pruneDef .pruneDef)) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1997120⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105468, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539158097041272108020011538411030500233910505066635921237639946581306741536282195701558678126371959877844211097823911194636737699530804769412325794812490965936062831480725131242430038895917821951700785972378274728556059338041449122466283108015456944617310495669108411584388564072267547698982485789994887442333679381759284418819530887351564673762355876926752525121867043125854957694880310292332902008)

theorem n6Chunk03575_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03575Box n6Chunk03575Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03576Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 1024⟩, ⟨3, 512⟩⟩

def n6Chunk03576Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105073, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105303, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105445, 100000⟩ 8292072322870595301221314655882212093721860625255188010569940382648326278140341619786087094738044338303846207011532726154670582330794386694659384413727073815097181562064267864436132915723442451892933297816069897717636583129218211054895335817451487277227260651476444636864397446547764124229977260116154840082198394523446709898108071164352866632002626379556882254348560092593561307054516718551794489685079968586304651111575348803755144906602578369371917543118940026634416228091126265619815656131408056837208380029677126779385062071500674259409450238997898723529424598648)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105097, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105327, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2995680⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1997120⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨662359, 2995680⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 5991360⟩ .keep .pruneDef) (.splitA1 ⟨662359, 5991360⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105492, 100000⟩ 8292072322870595301221314655882212093721860625255188010569940382648326278140341619786087094738044338303846207011532726154670582330794386694659384413727073815097181562064267864436132915723442451892933297816069897717636583129218211063797081057429542379051310972371735397120254721799645205461875767644350724756397774298372465549014980933149117041436047613758256166227102250125314042700153842071176632374938213186525448386181742269574200749577337295882270817432502972155461743442176227684661255979613230178374671208618920056355849007322668149862766664357943793371110143608)

theorem n6Chunk03576_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03576Box n6Chunk03576Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03577Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨5, 1024⟩⟩

def n6Chunk03577Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104353, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104787, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104922, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750469749331868586558012254452712331308771223665592410801089275999199468141814690495840199700624519514641479202417701482949735356645451033111463075263117334670173444926386224627487437211606234939968226427449328904246842559403838482429769962835798760060111403640426324213703854015570765638120154792160504464148398487007447069373848390738046843785261284615672478797713865577035384

theorem n6Chunk03577_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03577Box n6Chunk03577Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03578Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨5, 1024⟩, ⟨3, 512⟩⟩

def n6Chunk03578Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104571, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104942, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105117, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274891767253291418078023481434542655382684023846897166456621557059858392533116984453685637026191337489852893779415003210550150415314075894602853404172597599762684309875049699113254727981119622867679844149753053556599421836758277912184)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104601, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104995, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105169, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750469749331868586558012254452712331308771223665592410801089275999199468141814690904588295093335136941866610832362239813563753494722121280285480864042199787361352820520831906649611911853984651827812002561272205512687375722047869587409318267607227229172207212746946922279739593247998808743008714995633043827130879256727650162596252242665452395433113033588814461618556284479960696)

theorem n6Chunk03578_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03578Box n6Chunk03578Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03579Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨7, 1024⟩, ⟨3, 512⟩, ⟨7, 1024⟩⟩

def n6Chunk03579Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105191, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨498467, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105191, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨498467, 1597696⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨3489269, 9586176⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105468, 100000⟩ 8292072322870595301221314655882212093721860625255188010569940382648326278140341619786087094738044338303846207011532726154670582330794386694659384413727073815097181562064267864436132915723442451892933297816069897717636583129218211063797081057429542379051310972371735397120254721799645205461875767644350724756397774298372465549014980933149117041436047613758256166227102250116554228002453877598185874281066790504071724380689679553235670924435300204342191578963916137173758686344067801345502287040785707951333102727635569812981026583068894054473740885184943785947535210104

theorem n6Chunk03579_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03579Box n6Chunk03579Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03580Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨7, 1024⟩, ⟨7, 1024⟩, ⟨1, 128⟩⟩

def n6Chunk03580Tree : CellTree5To9 :=
  .split 0 ⟨14853341, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105646, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 143792640⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨14853341, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨14853341, 47930880⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨103973387, 287585280⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105646, 100000⟩, (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 143792640⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨14853341, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) (.splitA0 ⟨14853341, 47930880⟩ .pruneDef (.splitA1 ⟨662359, 1497840⟩ .pruneDef (.splitA0 ⟨103973387, 287585280⟩ .pruneDef .keep))))), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨14853341, 71896320⟩ (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 143792640⟩ .keep (.splitA1 ⟨662359, 4493520⟩ .keep (.splitA0 ⟨14853341, 95861760⟩ .keep .pruneDef))) (.splitA0 ⟨14853341, 143792640⟩ (.splitA1 ⟨662359, 1497840⟩ (.splitA0 ⟨14853341, 287585280⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨662359, 2246760⟩ (.splitA0 ⟨14853341, 47930880⟩ (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef) (.splitA1 ⟨662359, 4493520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1497840⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106111, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539158097041272108020011538411030500233910505066635921237639946581306741536282195761879250176976368366265456529401267965139260217015862587378476444428714410873335765190072783102012298744379567087691983608192217234184636847653299715644134672326641389462718276094911678054659310908559438680283217412262848797332210540344715614100710489317670624830937115655300423124928899282705561130961449842028017272)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105379, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨21094819, 35948160⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨21094819, 143792640⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨21094819, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105843, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539158097041272108020011538411030500233910505066635921237639946581306741536282195761879250176976368366265456529401267965139260217015862587378476444428714410873335765190072783102012298744379567087691983608192217234184636847653299715644134672326641389462718276094911678054659310908559438680283217412262848797332210540344715614100710489317670624830937115655300423124928899282705561130961449842028017272)

theorem n6Chunk03580_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03580Box n6Chunk03580Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03581Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨7, 1024⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03581Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105215, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105215, 100000⟩ 3932800525812169778965473981084530945365004491206604813096536946158051450974186179642021716212246362013022993309787170013106952438694616049674615601367484007042044039402336548346448838143620870245814478872579812223377512832022115819075095022405324940069723232039465149921910672069890816935316155552619005340929213560709001150396663899420398070106791978336249413688279720205444513840572495708951309384263580743984137704579066032877738350415917568569900724355411456150642089852836448446765491032098848665543046614090899272114662896040372214575367326268447699266597207659737930079978747439862863867984755281169086133208784581079081379570221060947015288)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105333, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105333, 100000⟩ 3932800525812169778965473981084530945365004491206604813096536946158051450974186179642021716212246362013022993309787170013106952438694616049674615601367484007042044039402336548346448838143620870245814478872579812223377512832022115819075095022405324940069723232039465149921910672069890816935316155552626835398848293371557937710614888035411938863240158712438203806940464047760497109263385636317313461750942843004349992989627828782143655358352973590185022542611946986082544917831236253055272729150996984347748721503266215541286748987987401437399542812945262861243423344853587181534692263171487398719369844175098973070836153926472716239142511979460916856)

theorem n6Chunk03581_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03581Box n6Chunk03581Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03582Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨7, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03582Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104688, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨32430, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105105, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105316, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569770162528612431362274891767253291418078023481434542655382684023846897166456621557059858392533116984453685637026191337489852893779415003210550150415314075894602853404172597599762684309875049699113254727981119622867679844149753053556599421836758277912184)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104805, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105269, 100000⟩ 56189267667895141127383102458668439808770301547099845368234190302395057246806676664266024512733320618074540988664405448997782939173198333119458488329539158097041272108020011538411030500233910505066635921237639946581306741536282195761879250176976368366265456529401267965139260217015862587378476444428714410873335765190072783102012298744379567087691983608192217234184636847653299715644134672326641389462718276094911678054659310908559438680283217412262848796941099632888494285537168917143070017909294636502555453522320344491773159325240220515422402168)

theorem n6Chunk03582_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03582Box n6Chunk03582Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03583Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨7, 1024⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03583Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104717, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨35977, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105157, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨2099415, 12781568⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨6298245, 25563136⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) (.splitA1 ⟨6298245, 25563136⟩ (.splitA0 ⟨26521859, 191723520⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨2099415, 12781568⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨2099415, 25563136⟩ .keep (.splitA0 ⟨26521859, 115034112⟩ .keep .pruneDef)) (.splitA1 ⟨2099415, 25563136⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105367, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750469749331868586558012254452712331308771223665592410801089275999199468141814690904588295093335136941866610832362239813563753494722121280285480864042199787361352820520831906649611911853984651827812002563250848724472211994531889755566495787888278021981901932059452602335611031427729129825543052973508812485764452710065138261576055195924821363005088970224424958565185668794250872)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104833, 100000⟩, (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .keep) (.splitA0 ⟨3788837, 71896320⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 23965440⟩ .keep .keep) (.splitA0 ⟨3788837, 23965440⟩ .keep .keep)))) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))) (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 14379264⟩ .keep .keep) (.splitA0 ⟨3788837, 14379264⟩ .keep .keep)) (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .keep) (.splitA0 ⟨26521859, 71896320⟩ .keep .keep))))), ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨37890, 100000⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105319, 100000⟩, (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨26521859, 143792640⟩ (.splitA1 ⟨699805, 3195392⟩ .keep (.splitA0 ⟨26521859, 287585280⟩ (.splitA1 ⟨2099415, 6390784⟩ .keep (.splitA0 ⟨26521859, 575170560⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨699805, 3195392⟩ (.splitA0 ⟨26521859, 95861760⟩ (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef) (.splitA1 ⟨699805, 6390784⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨2099415, 6390784⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105566, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697959668768033940946351119324981705635198416896543419898773890022458991066162792397004351576819385943957535356851122688465507105835689709988961679336804226716545561963621765028758094736077446878497457167959170248483597108342398201774240954011182749512410270883815188534091880822392)

theorem n6Chunk03583_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03583Box n6Chunk03583Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03584Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03584Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103844, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104111, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104246, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444877576966182863303055046355873972100238403444193035096240596862069929464845616203588274209424453753472583667624169930177460055496762616398521225436179780720209465327677085801135175014099759332751331631455898040239011380381007341917027615538341661943640832357942704746909872909233512947746198757509407530706693499179197770608326706018507565533979718678136)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103297, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103782, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .pruneDef .pruneDef)) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨30887211, 127815680⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨103917, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541083527103834889095791576182694514728271790250707754079770473394977243308778662347192841929154766543860450008998938459898373683042698955205248230188293054722888897094902708303178322749253944174687058605992499366175059468724572606298915962728323436161368276576106419328912582989337695958089277280612757718595737449312036982223918557424655817633683940524315596042952105378741558309620331721942828070922787502567612845756328929883768)

theorem n6Chunk03584_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03584Box n6Chunk03584Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03585Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03585Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104070, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104427, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102766528543470665048367291460372381571303814852000987970286002250801859066260662462359335295195444877576966182863303055046355873972100238403444193035096240596862069929464845616203588274209424453753472354556392822130487824505096007882052334279892475607418810584096454986419917841417822337616426110575119913283248812881384996184719256380343684613113290749186513180764792945109378069401681955753853383783766440142262839338483148084783592608054735327950456)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103647, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 11982720⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104004, 100000⟩, (some ⟨(.splitA0 ⟨4537757, 23965440⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨4537757, 47930880⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep (.splitA0 ⟨4537757, 95861760⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨4537757, 15976960⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ (.splitA0 ⟨31764299, 95861760⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨31764299, 95861760⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨31764299, 191723520⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨31764299, 383447040⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨31764299, 127815680⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep (.splitA0 ⟨31764299, 153378816⟩ .pruneDef .pruneDef)) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨31764299, 95861760⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104287, 100000⟩ 1092708347341064211101506356995512478376572149409006482358416390963835141315366717442834473542641389184309434840220775498933389262939438003363490815649858040384468577780054122254504438915230681293348124690267731534983228386346091722347720263728016774055513826781465442209517959434268362122479958334536207202872145626350089847264813352158184198851936818226701009068666272032606529098290619424100344654506582000008046146112906894227234290796333289674763371808006475449830447385357609039480)

theorem n6Chunk03585_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03585Box n6Chunk03585Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03586Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩

def n6Chunk03586Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103910, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104222, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨53748401, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨53748401, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104356, 100000⟩ 380753287974383907968437414057148714471525194379048584059190018147202601937644264456695530640773876663365958105140925459611965519626287210351389539495750469749331868586558012254452712331308771223665592410801089275999199468141814690495840199700624519514641479202417701482949735357540416780563805612901204332597512147761440573757820328756651538137188976594727583883786975866423475214597254625929540012385013302298969346102610917814463878779147476916510882659985937908225533827031348647980085827408091084826221966777675962654357112)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103501, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 71896320⟩ .pruneDef .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨103949, 100000⟩, (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .pruneDef .pruneDef)) (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 3994240⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨648251, 7988480⟩ (.splitA1 ⟨30887211, 127815680⟩ .keep (.splitA0 ⟨648251, 15976960⟩ .keep .pruneDef)) (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨1944753, 15976960⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨1944753, 7988480⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨648251, 3195392⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨648251, 1997120⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104083, 100000⟩ 161255289844853876154573396851405046989848093943581780851339604929520531934541117980136916288262868065605234536343992111223349619924721816952043618325108970383984472897044572436823940771135631047563109272237628662199282400845368916692964184673312627000010409545150012875108293809050758524707705299316898504439199387296130817687533737556640337751579783816539287900738550807531284058745799591868792837088021978128585717644828977001034921940380650201334978169363963313627141532664960777656321320415688918529656)

theorem n6Chunk03586_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03586Box n6Chunk03586Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03587Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03587Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104096, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104623, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨53748401, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨53748401, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104952, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305592043022850974403260764086529710328292165756729554862111655345503013189131403377450402784407455512104182679916255710988336341316564335821495756171090430307367891544428173499955017108213867562346379972551744066505802591259962977316999507957657287177055596628648423034567098629368930866141183568179568738445351897906605006105584499914360)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104248, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨5198203, 8987040⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨7678343, 35948160⟩ (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 71896320⟩ .keep (.splitA1 ⟨5198203, 35948160⟩ .keep (.splitA0 ⟨7678343, 47930880⟩ .keep .pruneDef))) (.splitA0 ⟨7678343, 71896320⟩ (.splitA1 ⟨5198203, 11982720⟩ (.splitA0 ⟨7678343, 143792640⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨5198203, 17974080⟩ (.splitA0 ⟨7678343, 23965440⟩ (.splitA1 ⟨5198203, 35948160⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 35948160⟩ (.splitA0 ⟨53748401, 143792640⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 11982720⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104679, 100000⟩, (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 23965440⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨5198203, 15976960⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨5198203, 23965440⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef) (.splitA1 ⟨5198203, 47930880⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨53748401, 287585280⟩ (.splitA1 ⟨5198203, 31953920⟩ .keep (.splitA0 ⟨53748401, 575170560⟩ (.splitA1 ⟨15594609, 63907840⟩ .keep (.splitA0 ⟨53748401, 1150341120⟩ .keep .pruneDef)) (.splitA1 ⟨15594609, 63907840⟩ (.splitA0 ⟨53748401, 383447040⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨5198203, 31953920⟩ (.splitA0 ⟨53748401, 191723520⟩ (.splitA1 ⟨5198203, 63907840⟩ .keep (.splitA0 ⟨53748401, 230068224⟩ .keep .pruneDef)) (.splitA1 ⟨5198203, 63907840⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨53748401, 143792640⟩, ⟨0, 1⟩, ⟨5198203, 15976960⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104886, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697959668768033940946351119324981705635198416896543419898773890022458993696230743171191105197314327384021868132021024100052436814752717454527247529155140288932275318319749916743062389654501972222921492039220171406768087933572540109290501958775329284082640777205463984879770730460792)

theorem n6Chunk03587_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03587Box n6Chunk03587Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03588Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩

def n6Chunk03588Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨103721, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨10295737, 17974080⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨648251, 2995680⟩ (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 5991360⟩ .keep (.splitA1 ⟨10295737, 71896320⟩ .keep (.splitA0 ⟨648251, 3994240⟩ .keep .pruneDef))) (.splitA0 ⟨648251, 5991360⟩ (.splitA1 ⟨10295737, 23965440⟩ (.splitA0 ⟨648251, 11982720⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨10295737, 35948160⟩ (.splitA0 ⟨648251, 1997120⟩ (.splitA1 ⟨10295737, 71896320⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 71896320⟩ (.splitA0 ⟨4537757, 11982720⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨4537757, 11982720⟩, ⟨0, 1⟩, ⟨10295737, 23965440⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨104121, 100000⟩, (some ⟨(.splitA0 ⟨4537757, 23965440⟩ (.splitA1 ⟨10295737, 47930880⟩ .keep (.splitA0 ⟨4537757, 47930880⟩ (.splitA1 ⟨10295737, 31953920⟩ .keep (.splitA0 ⟨4537757, 95861760⟩ .pruneDef .pruneDef)) .pruneDef)) (.splitA1 ⟨10295737, 47930880⟩ (.splitA0 ⟨4537757, 15976960⟩ (.splitA1 ⟨10295737, 95861760⟩ .keep .pruneDef) (.splitA1 ⟨10295737, 95861760⟩ (.splitA0 ⟨31764299, 95861760⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨31764299, 95861760⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨31764299, 191723520⟩ (.splitA1 ⟨10295737, 63907840⟩ .keep (.splitA0 ⟨31764299, 383447040⟩ .keep (.splitA1 ⟨30887211, 127815680⟩ (.splitA0 ⟨31764299, 255631360⟩ .keep .pruneDef) .pruneDef))) (.splitA1 ⟨10295737, 63907840⟩ (.splitA0 ⟨31764299, 127815680⟩ (.splitA1 ⟨10295737, 127815680⟩ .keep (.splitA0 ⟨31764299, 153378816⟩ .keep .pruneDef)) (.splitA1 ⟨10295737, 127815680⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨31764299, 95861760⟩, ⟨0, 1⟩, ⟨10295737, 31953920⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104442, 100000⟩ 23797080498398994248027338378571794654470324648690536503699376134200162621102771612913741190002104206470223801678587422001519773719703554742275789641159654643159731142797107432630458994888213892699177121808631976144802601007351505560516472923034954054398370429611446558870640208768735142937701052126955339200550118272991668284700319493217411338276169799756820569487044988723815033265181531431982510395865958288108264529857257532088174549078261041823974014552969955408787593028304646855644660323066288077209015109042612397897336

theorem n6Chunk03588_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03588Box n6Chunk03588Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03589Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk03589Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105307, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105307, 100000⟩ 8292072322870595301221314655882212093721860625013111589484338849526846095910753347941403595060994226521149609349461309138331987368390873035456742317819294851793298746299384193762378495188202657278818693127166881236507538371178165658639592897330987394090972756638786700806860989499453019113733790256818091908547403771352970824785760989248423919650945058448860901300209636327525003433349470493679404777439670132503449778321158033584414227255599652799593160988638956176991656480517966842779418293623984550902843604905367387786949481927597822152327959486229988237884487544)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105487, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105487, 100000⟩ 8292072322870595301221314655882212093721860625013111589484338849526846095910753345027514668818158918303727682751715321336802634380925435398064073645577922840604824324822477087688185881566303540460006792106734660695275428712569230760957530146530247120074456556360842574956907415006455144496002881485840766703286371015815471047305178210532282492077547813860549374697660797708223418278331430829978689760913139693443560096929306020251633993077418378110356919850979786811443408065944307280258542661590581111747879812851792228343449925625170529814129736807062827337076143992)

theorem n6Chunk03589_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03589Box n6Chunk03589Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03590Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩

def n6Chunk03590Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104674, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ .keep (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105153, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305588565778616607975486614066873110605338940812481409596064299135156962700112123162259430196208492542141675077267534854872266362130133021417055280590731725961473296433050093016132191814826439091384013652492215656543398013310045682931026877520926213775354419188337394232864248478834006540196350606283784518783463244077890622675482656077688)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104968, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104968, 100000⟩ 56189267667895141127383102458668439808770301545459471732930909327754097630071607624043186031191169639953276079746988202291503052260446923096295544216500288628641712437221738269853929699287157376253433342083256262536535777602764089970460631663091602785981778239867807427837218658040206398555079056127250875891086084151311482558815261057278143093836859814781563556588654077774074114699599637954001971385209411552095269551888936664560634816377363086461225905867479042471222893725407962625738999692710883299056077106384290201693225642479620141167900536)

theorem n6Chunk03590_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03590Box n6Chunk03590Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03591Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩

def n6Chunk03591Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105343, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105343, 100000⟩ 26649692962735553948348606633312206727150302220745641497279338227174568678939028143513051202384019752964619323534393979467830396018120847799568263861763570593202942743123178521108514157159545176342524942015678407825581545504196612166122565611592408863370211994534473900938496405056230258129314351697626150762011275417623548136912842818235715939491502181333198119312197884431309881867292089063273096494213468078683877187557880604088006087802263512403810215974629370489923633849361226017736485085551599293354356244560626619596720015882945981329265191875305144721185463185739035852295752546722812832949902221197400704660138379146872

theorem n6Chunk03591_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03591Box n6Chunk03591Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03592Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩

def n6Chunk03592Tree : CellTree5To9 :=
  .split 0 ⟨14853341, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105689, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105689, 100000⟩ 26649692962735553948348606633312206727150302220745641497279338227174568678939028143513051202384019752964619323534393979467830396018120847799568263861763570593202942743123178521108514157159545176342524942015678407825581545504196612166122565611592408863370212068487280052963153670067404187155212048282547934605259335589243548972821833269089588052696002174331768728602200777494459641322915156682590745653965199927423598422956455544849020013704066076441509248346377725588857052240209741724280711004803647416613122316200130568755223699808021035078198282197090582853166199684996150275213550496992489710063315737064835950628466610108024)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105415, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .keep) (.splitA0 ⟨498467, 9586176⟩ .keep .keep)) (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨498467, 3195392⟩ .keep .keep) (.splitA0 ⟨498467, 3195392⟩ .keep .keep)))) (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨21094819, 143792640⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))) (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨2492335, 9586176⟩ .keep .keep) (.splitA0 ⟨2492335, 9586176⟩ .keep .keep)) (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .keep) (.splitA0 ⟨3489269, 9586176⟩ .keep .keep))))), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨21094819, 35948160⟩, ⟨26244, 100000⟩⟩), (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 4793088⟩ .keep (.splitA1 ⟨21094819, 143792640⟩ .keep (.splitA0 ⟨498467, 3195392⟩ .keep .pruneDef))) (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 47930880⟩ (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨21094819, 71896320⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 143792640⟩ .keep .pruneDef) (.splitA1 ⟨21094819, 143792640⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨21094819, 47930880⟩, ⟨0, 1⟩⟩)⟩,
      ⟨(⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), (⟨0, 65536⟩, ⟨0, 65536⟩), ⟨105786, 100000⟩, (some ⟨(.splitA0 ⟨498467, 2396544⟩ (.splitA1 ⟨21094819, 95861760⟩ .keep (.splitA0 ⟨498467, 4793088⟩ (.splitA1 ⟨21094819, 63907840⟩ .keep (.splitA0 ⟨498467, 9586176⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨21094819, 95861760⟩ (.splitA0 ⟨498467, 1597696⟩ (.splitA1 ⟨21094819, 191723520⟩ .keep .pruneDef) (.splitA1 ⟨21094819, 191723520⟩ (.splitA0 ⟨3489269, 9586176⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨21094819, 47930880⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3489269, 19172352⟩ (.splitA1 ⟨21094819, 95861760⟩ .keep (.splitA0 ⟨3489269, 38344704⟩ (.splitA1 ⟨21094819, 63907840⟩ .keep (.splitA0 ⟨3489269, 76689408⟩ .keep .pruneDef)) .pruneDef)) (.splitA1 ⟨21094819, 95861760⟩ (.splitA0 ⟨3489269, 12781568⟩ (.splitA1 ⟨21094819, 191723520⟩ .keep (.splitA0 ⟨17446345, 76689408⟩ .keep .pruneDef)) (.splitA1 ⟨21094819, 191723520⟩ .keep .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨3489269, 9586176⟩, ⟨0, 1⟩, ⟨21094819, 47930880⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105855, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956898983202540389744323569999273759960231051910242038722690126003797394811907875618215621465385678499409174756808539606809285686311327326105365370511973999184303283087205346822585662801216439840289491168314914939437186558138769609591732019402991631812750991136412294316490716792)

theorem n6Chunk03592_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03592Box n6Chunk03592Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03593Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩

def n6Chunk03593Tree : CellTree5To9 :=
  .pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105525, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105525, 100000⟩ 580378918340859610799174016090704801599051726260413098329082253991303450559748763296641529766103459497562741902945926480783956677887022336395929103322570446311813741017073987881405244982327698857071473897447393399422726966869748136231430702421157551609945158348370959946098242003098682477845406842885351802314254637112689324365171935390704281054646251049679096472479867916774672004893039971942648382256466327940046023855404435091870725526377778965242323263519427098839127961518404917902366033287530811083959508442066530619619846312600902945232474036008788458497546299437130608141069670884164924750305808131034022073921352798860494836147244586264200636681839433781573240

theorem n6Chunk03593_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03593Box n6Chunk03593Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03594Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 1024⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩

def n6Chunk03594Tree : CellTree5To9 :=
  .split 0 ⟨14853341, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105876, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105876, 100000⟩ 180585343789184667192300363695478203920776728938816482227572674922577466477036053023315809623800978003824939791953756305739977613352185567755405511663365551079834725266151852944019005596528725911764624951266658034064248858570636586038376127449976899733601002574104037178412425692748517055698763204250615504914623207028201894582072506519786932564570717061434634075938769562194970629942840845914561663262123214555142678146473338771395786080230976264327555795098354471659764852478394241280615726136072225514484536040990816499273074331470572584094134733196697714282762290775891197174071645152066316675284371076728)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105600, 100000⟩ 180585343789184667192300363695478203920776728938816482227572674922577466477036053023315809623800978003824939791953756305739977613352185567755405511663365551079834725266151852944019005596528725911764624951266658034064248858570636586038376127449976899733601002574104037178412425692748517055698763204250615504914623207028201894582072506519786932564570717061434634075938769562194970629942840845914561663262123214555142678146473338771395778165658129124982465859017681842949683728275223002501738476118277252803281127021241366374439114554030905458608502216737838470601664474737172235697108384570692985258575612704376)

theorem n6Chunk03594_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03594Box n6Chunk03594Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03595Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩

def n6Chunk03595Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104818, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105235, 100000⟩ 17483333557457027377624101711928199654025154390544103717734662255421362261045867479085351576682262226948950957443535366095180309193321608500773014086305592043022850974403260764086529710328292165756729554862111655345503013189131403377450517340023129411949001907570082711051234377293836292665015446881271833379498666549363517161070825046911459384394224279799961191194995812937578255057384599498424212855543743483690102297901576396968252905348656656962742999201817372507419139997605652035448)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104840, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), (some ⟨(.splitA0 ⟨3788837, 17974080⟩ (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 35948160⟩ .keep (.splitA1 ⟨699805, 4793088⟩ .keep (.splitA0 ⟨3788837, 23965440⟩ .keep .pruneDef))) (.splitA0 ⟨3788837, 35948160⟩ (.splitA1 ⟨699805, 1597696⟩ (.splitA0 ⟨3788837, 71896320⟩ .keep .pruneDef) .pruneDef) .pruneDef)) (.splitA1 ⟨699805, 2396544⟩ (.splitA0 ⟨3788837, 11982720⟩ (.splitA1 ⟨699805, 4793088⟩ .keep .pruneDef) (.splitA1 ⟨699805, 4793088⟩ (.splitA0 ⟨26521859, 71896320⟩ .keep .pruneDef) .pruneDef)) .pruneDef)), ⟨0, 1⟩, ⟨26521859, 71896320⟩, ⟨0, 1⟩, ⟨699805, 1597696⟩, ⟨0, 1⟩⟩)⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105278, 100000⟩ 2580084637517662018473174349622480751837569503097308493621433678872328510952657336433661358225532665218923112235652785184327682161953596727951696137874768159044133068156793845164813212031710578501445888581995310632289987663784697956899000107965386085611453274146877288762460513356471878578834098540083665472757433411124646737866904445123316024533899854868878858850705349245288932648600002434736867629360586682844574156320875435511491817513990717769738447797770323256177321767253963175621401591879224681526904)

theorem n6Chunk03595_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03595Box n6Chunk03595Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03596Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩

def n6Chunk03596Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨104998, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨104998, 100000⟩ 1665605810170972121771787914582012920446893888796602593579958639198410542433689258969565700149001234560288707720899341902694725822219449710397179138730653007253128379870496717289755444104479610155377072084849132120703049123147186473342143861131281658472433527885529795818435105183178965084833088281862727992055502080136646658489314007068119582390315811934219851239713173806074795890156930745691336721282878724427451186152369499730967539196642429968390907851815597640071945100182686488983960315587435549335201301587183027936097409175013569079024642081451799060866347802287677082582173236604272786066180785211770813299911288125048)
    (.pass [] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105019, 100000⟩ 3932800525812169778965473981084530945365004491091791743569111493734768130856417981239789946003376841965258719627210543873869921053028667418023988609522887543143297762057624652260143305001027734629149160333449823078065232831333336670835050150976397950006773406719663807392950192033325270602398712194195012702476704033844830272928690234737421632169883694500212156635980462165157311208834190846511217185673732811696550546535104915647235050485951727657580477029875218688404274730802216781901058753331100669305396469798280201592239730132659691999538642088942571743248291937724578523512105600075620859371834742114395078419775255814243647894664893335172728)

theorem n6Chunk03596_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03596Box n6Chunk03596Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03597Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk03597Tree : CellTree5To9 :=
  .split 2 ⟨25, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105667, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105667, 100000⟩ 1223693887845473196283741123556214568909746883933982251372901281186719426491985866296703970133468876309720074529867607104367788817539689772633930385402036146283440829573607853205133023605650249136853346634624573999120450598281690323224622468024335288919561526019215948253466196174190895949478765928789486533061049862437937411307384368991259389992369761456531191763667393952118211625441046152746841933677531105917269624311606871744880154571929669470560437455219176126033474899596344305390844782785176093733071692205013422660920198436795500418505205364719165513007123197342671840187237496696)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105848, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105848, 100000⟩ 3932800525812169778965473981084530945365004491091791743569111493734768130856417981239789946003376841965258719627210543873869921053028667418023988609522887543143297762057624652260143305001027734629149160333449823080985785140529695786305459968733516012374264843746417123457182184588041970307159850617798439796606304136281439590719577225798238001110679655485275704839005101527591656517698818796163893039621863438334317898393714552900392312213993636036523008399137310746291727978703791354035175100894691560284193040498606528997545594761033931178887182101979199549610455179715202322384599816545654654596332595472285801442099214492660758239407551962511224)

theorem n6Chunk03597_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03597Box n6Chunk03597Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03598Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩

def n6Chunk03598Tree : CellTree5To9 :=
  .split 2 ⟨25, 2048⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105146, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105146, 100000⟩ 518254520179412206326332165992638255857616289063319474342771178095427880994422084064219666801134932393982980171982119888331738634405785402289087308838192521422901503695450894959882910845743773976058028552879852122987617048129101622433758865788670029619998921410261959200626805790832682190582249560492584696545108491712122858810790722203354737361820867793023816660130210241528217073914483188093243035924977693025828765481036250295234057954909686480152779683991640730153202056383556397558848738853108947772974643515295017505723439480426030044842604817712235228717086584)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105325, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨699805, 1198272⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105325, 100000⟩ 11286583986824041699518772730967387745048545558676030139223292182661091654814753313957238101487561125239058736997107859462501898329964004615079029380149781332212896463785281254132131240642273254467800744068193278997647650894488482249012821912552738733041177321702005798665988440352026094889179529965551697059525925367275526899058532728263526486194560004886687885374914094179697320742451827389873319069438558713527859254328871762721214389583315006981751508772662487224020020580333128072625553878207800535253744271027186516933663832797842446860502051252656553128127329727862917662513811759335921705700783126392)

theorem n6Chunk03598_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03598Box n6Chunk03598Tree = true := by
  prawitz_kernel_rfl

def n6Chunk03599Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨3, 1024⟩, ⟨11, 1024⟩, ⟨25, 2048⟩⟩

def n6Chunk03599Tree : CellTree5To9 :=
  .split 0 ⟨14853341, 35948160⟩
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨106048, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨14853341, 35948160⟩, ⟨0, 1⟩, ⟨662359, 1123380⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨106048, 100000⟩ 3932800525812169778965473981084530945365004491091791743569111493734768130856417981239789946003376841965258719627210543873869921053028667418023988609522887543143297762057624652260143305001027734629149160333449823078065232831333336670874631015457501065298118920330801508613222536045615644294350206404406692690948525195314759799515501097857733584175762703545195572557050596019023869320269360662225314575872566276758588164887877534921319156606782563354389077255239765403460728405193364855233535044356152170448602485848894817170217750812972343578076163623630449832706717343352270065225739573738486149986963045768656945691524198257946907399968358374667896)
    (.pass [
      ⟨(⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), (⟨0, 65536⟩, ⟨0, 1⟩), ⟨105768, 100000⟩, (some ⟨.keep, ⟨0, 1⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨21094819, 35948160⟩, ⟨0, 1⟩⟩), none⟩] (⟨0, 65536⟩, ⟨0, 65536⟩) (⟨0, 65536⟩, ⟨0, 65536⟩) ⟨105768, 100000⟩ 180585343789184667192300363695478203920776728938816482227572674922577466477036053023315809623800978003824939791953756305739977613352185567755405511663365551079834725266151852944019005596528725911764624951266658034064248858570636586040193591613969057710545916683460070818800503615618879372285282519929268081939689338487419769661942901279974132318313289293064035030026434793605957309004396267044121497955989593037153872017798091868357755930073537403674710947774772571174804965654285829151065949447466967451095945266225683926130153061962004565055371161963314179761054292955466379292778846736995909206894033335928)

theorem n6Chunk03599_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Chunk03599Box n6Chunk03599Tree = true := by
  prawitz_kernel_rfl

def n6Spine03474Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine03474Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Chunk03480Tree n6Chunk03481Tree
theorem n6Spine03474_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03474Box n6Spine03474Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03480_ok n6Chunk03481_ok

def n6Spine03475Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨5, 256⟩, ⟨1, 32⟩⟩
def n6Spine03475Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine03474Tree n6Chunk03482Tree
theorem n6Spine03475_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03475Box n6Spine03475Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03474_ok n6Chunk03482_ok

def n6Spine03479Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine03479Tree : CellTree5To9 :=
  .split 2 ⟨7, 128⟩ n6Chunk03484Tree n6Chunk03485Tree
theorem n6Spine03479_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03479Box n6Spine03479Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03484_ok n6Chunk03485_ok

def n6Spine03480Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨5, 64⟩⟩
def n6Spine03480Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine03479Tree n6Chunk03486Tree
theorem n6Spine03480_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03480Box n6Spine03480Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03479_ok n6Chunk03486_ok

def n6Spine03481Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨11, 256⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine03481Tree : CellTree5To9 :=
  .split 2 ⟨13, 128⟩ n6Chunk03487Tree n6Chunk03488Tree
theorem n6Spine03481_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03481Box n6Spine03481Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03487_ok n6Chunk03488_ok

def n6Spine03482Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨7, 128⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine03482Tree : CellTree5To9 :=
  .split 1 ⟨11, 256⟩ n6Spine03481Tree n6Chunk03489Tree
theorem n6Spine03482_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03482Box n6Spine03482Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03481_ok n6Chunk03489_ok

def n6Spine03483Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨5, 64⟩, ⟨1, 8⟩⟩
def n6Spine03483Tree : CellTree5To9 :=
  .split 1 ⟨7, 128⟩ n6Spine03482Tree n6Chunk03490Tree
theorem n6Spine03483_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03483Box n6Spine03483Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03482_ok n6Chunk03490_ok

def n6Spine03484Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨5, 64⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine03484Tree : CellTree5To9 :=
  .split 2 ⟨5, 64⟩ n6Spine03480Tree n6Spine03483Tree
theorem n6Spine03484_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03484Box n6Spine03484Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03480_ok n6Spine03483_ok

def n6Spine03485Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 32⟩, ⟨1, 8⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine03485Tree : CellTree5To9 :=
  .split 1 ⟨5, 64⟩ n6Spine03484Tree n6Chunk03491Tree
theorem n6Spine03485_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03485Box n6Spine03485Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03484_ok n6Chunk03491_ok

def n6Spine03488Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨1, 8⟩, ⟨1, 2⟩⟩
def n6Spine03488Tree : CellTree5To9 :=
  .split 1 ⟨1, 32⟩ n6Chunk03492Tree n6Chunk03493Tree
theorem n6Spine03488_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03488Box n6Spine03488Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03492_ok n6Chunk03493_ok

def n6Spine03490Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨1, 128⟩, ⟨1, 32⟩⟩
def n6Spine03490Tree : CellTree5To9 :=
  .split 2 ⟨5, 256⟩ n6Chunk03495Tree n6Chunk03496Tree
theorem n6Spine03490_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03490Box n6Spine03490Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03495_ok n6Chunk03496_ok

def n6Spine03491Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨5, 16⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03491Tree : CellTree5To9 :=
  .split 2 ⟨1, 128⟩ n6Chunk03494Tree n6Spine03490Tree
theorem n6Spine03491_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03491Box n6Spine03491Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03494_ok n6Spine03490_ok

def n6Spine03492Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 32⟩⟩
def n6Spine03492Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n6Spine03491Tree n6Chunk03497Tree
theorem n6Spine03492_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03492Box n6Spine03492Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03491_ok n6Chunk03497_ok

def n6Spine03493Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨1, 32⟩, ⟨1, 8⟩⟩
def n6Spine03493Tree : CellTree5To9 :=
  .split 1 ⟨5, 16⟩ n6Chunk03498Tree n6Chunk03499Tree
theorem n6Spine03493_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03493Box n6Spine03493Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03498_ok n6Chunk03499_ok

def n6Spine03494Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 8⟩⟩
def n6Spine03494Tree : CellTree5To9 :=
  .split 2 ⟨1, 32⟩ n6Spine03492Tree n6Spine03493Tree
theorem n6Spine03494_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03494Box n6Spine03494Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03492_ok n6Spine03493_ok

def n6Spine03495Box : CellBox5To9 :=
  ⟨⟨348683, 898704⟩, ⟨461021, 1123380⟩, ⟨1, 8⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨1, 2⟩⟩
def n6Spine03495Tree : CellTree5To9 :=
  .split 2 ⟨1, 8⟩ n6Spine03494Tree n6Chunk03500Tree
theorem n6Spine03495_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03495Box n6Spine03495Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03494_ok n6Chunk03500_ok

def n6Spine03497Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03497Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03501Tree n6Chunk03502Tree
theorem n6Spine03497_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03497Box n6Spine03497Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03501_ok n6Chunk03502_ok

def n6Spine03498Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03498Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03503Tree n6Chunk03504Tree
theorem n6Spine03498_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03498Box n6Spine03498Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03503_ok n6Chunk03504_ok

def n6Spine03499Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03499Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03497Tree n6Spine03498Tree
theorem n6Spine03499_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03499Box n6Spine03499Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03497_ok n6Spine03498_ok

def n6Spine03500Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03500Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03505Tree n6Chunk03506Tree
theorem n6Spine03500_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03500Box n6Spine03500Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03505_ok n6Chunk03506_ok

def n6Spine03501Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03501Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03507Tree n6Chunk03508Tree
theorem n6Spine03501_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03501Box n6Spine03501Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03507_ok n6Chunk03508_ok

def n6Spine03502Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03502Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03500Tree n6Spine03501Tree
theorem n6Spine03502_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03502Box n6Spine03502Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03500_ok n6Spine03501_ok

def n6Spine03503Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03503Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03499Tree n6Spine03502Tree
theorem n6Spine03503_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03503Box n6Spine03503Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03499_ok n6Spine03502_ok

def n6Spine03504Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03504Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03509Tree n6Chunk03510Tree
theorem n6Spine03504_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03504Box n6Spine03504Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03509_ok n6Chunk03510_ok

def n6Spine03505Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03505Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03511Tree n6Chunk03512Tree
theorem n6Spine03505_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03505Box n6Spine03505Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03511_ok n6Chunk03512_ok

def n6Spine03506Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03506Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03504Tree n6Spine03505Tree
theorem n6Spine03506_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03506Box n6Spine03506Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03504_ok n6Spine03505_ok

def n6Spine03507Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03507Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03513Tree n6Chunk03514Tree
theorem n6Spine03507_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03507Box n6Spine03507Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03513_ok n6Chunk03514_ok

def n6Spine03508Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03508Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03515Tree n6Chunk03516Tree
theorem n6Spine03508_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03508Box n6Spine03508Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03515_ok n6Chunk03516_ok

def n6Spine03509Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03509Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03507Tree n6Spine03508Tree
theorem n6Spine03509_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03509Box n6Spine03509Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03507_ok n6Spine03508_ok

def n6Spine03510Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03510Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03506Tree n6Spine03509Tree
theorem n6Spine03510_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03510Box n6Spine03510Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03506_ok n6Spine03509_ok

def n6Spine03511Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03511Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03503Tree n6Spine03510Tree
theorem n6Spine03511_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03511Box n6Spine03511Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03503_ok n6Spine03510_ok

def n6Spine03512Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03512Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03517Tree n6Chunk03518Tree
theorem n6Spine03512_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03512Box n6Spine03512Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03517_ok n6Chunk03518_ok

def n6Spine03513Box : CellBox5To9 :=
  ⟨⟨7678343, 17974080⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03513Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03519Tree n6Chunk03520Tree
theorem n6Spine03513_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03513Box n6Spine03513Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03519_ok n6Chunk03520_ok

def n6Spine03514Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03514Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩ n6Spine03512Tree n6Spine03513Tree
theorem n6Spine03514_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03514Box n6Spine03514Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03512_ok n6Spine03513_ok

def n6Spine03515Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03515Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03521Tree n6Chunk03522Tree
theorem n6Spine03515_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03515Box n6Spine03515Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03521_ok n6Chunk03522_ok

def n6Spine03516Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03516Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩ n6Spine03515Tree n6Chunk03523Tree
theorem n6Spine03516_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03516Box n6Spine03516Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03515_ok n6Chunk03523_ok

def n6Spine03517Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03517Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03514Tree n6Spine03516Tree
theorem n6Spine03517_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03517Box n6Spine03517Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03514_ok n6Spine03516_ok

def n6Spine03518Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨7678343, 17974080⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03518Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03524Tree n6Chunk03525Tree
theorem n6Spine03518_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03518Box n6Spine03518Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03524_ok n6Chunk03525_ok

def n6Spine03519Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03519Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩ n6Spine03518Tree n6Chunk03526Tree
theorem n6Spine03519_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03519Box n6Spine03519Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03518_ok n6Chunk03526_ok

def n6Spine03520Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03520Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03519Tree n6Chunk03527Tree
theorem n6Spine03520_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03520Box n6Spine03520Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03519_ok n6Chunk03527_ok

def n6Spine03521Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03521Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03517Tree n6Spine03520Tree
theorem n6Spine03521_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03521Box n6Spine03521Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03517_ok n6Spine03520_ok

def n6Spine03522Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03522Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03511Tree n6Spine03521Tree
theorem n6Spine03522_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03522Box n6Spine03522Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03511_ok n6Spine03521_ok

def n6Spine03523Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03523Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03528Tree n6Chunk03529Tree
theorem n6Spine03523_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03523Box n6Spine03523Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03528_ok n6Chunk03529_ok

def n6Spine03524Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03524Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03523Tree n6Chunk03530Tree
theorem n6Spine03524_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03524Box n6Spine03524Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03523_ok n6Chunk03530_ok

def n6Spine03525Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03525Tree : CellTree5To9 :=
  .split 1 ⟨1, 1024⟩ n6Chunk03531Tree n6Chunk03532Tree
theorem n6Spine03525_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03525Box n6Spine03525Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03531_ok n6Chunk03532_ok

def n6Spine03526Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03526Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03525Tree n6Chunk03533Tree
theorem n6Spine03526_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03526Box n6Spine03526Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03525_ok n6Chunk03533_ok

def n6Spine03527Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03527Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine03524Tree n6Spine03526Tree
theorem n6Spine03527_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03527Box n6Spine03527Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03524_ok n6Spine03526_ok

def n6Spine03528Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03528Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03534Tree n6Chunk03535Tree
theorem n6Spine03528_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03528Box n6Spine03528Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03534_ok n6Chunk03535_ok

def n6Spine03529Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03529Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03536Tree n6Chunk03537Tree
theorem n6Spine03529_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03529Box n6Spine03529Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03536_ok n6Chunk03537_ok

def n6Spine03530Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03530Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03528Tree n6Spine03529Tree
theorem n6Spine03530_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03530Box n6Spine03530Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03528_ok n6Spine03529_ok

def n6Spine03531Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03531Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03538Tree n6Chunk03539Tree
theorem n6Spine03531_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03531Box n6Spine03531Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03538_ok n6Chunk03539_ok

def n6Spine03532Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03532Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03531Tree n6Chunk03540Tree
theorem n6Spine03532_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03532Box n6Spine03532Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03531_ok n6Chunk03540_ok

def n6Spine03533Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03533Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine03530Tree n6Spine03532Tree
theorem n6Spine03533_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03533Box n6Spine03533Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03530_ok n6Spine03532_ok

def n6Spine03534Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03534Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03527Tree n6Spine03533Tree
theorem n6Spine03534_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03534Box n6Spine03534Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03527_ok n6Spine03533_ok

def n6Spine03535Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03535Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk03541Tree n6Chunk03542Tree
theorem n6Spine03535_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03535Box n6Spine03535Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03541_ok n6Chunk03542_ok

def n6Spine03536Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03536Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk03543Tree n6Chunk03544Tree
theorem n6Spine03536_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03536Box n6Spine03536Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03543_ok n6Chunk03544_ok

def n6Spine03537Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03537Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03535Tree n6Spine03536Tree
theorem n6Spine03537_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03537Box n6Spine03537Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03535_ok n6Spine03536_ok

def n6Spine03538Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03538Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03534Tree n6Spine03537Tree
theorem n6Spine03538_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03538Box n6Spine03538Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03534_ok n6Spine03537_ok

def n6Spine03539Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine03539Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine03522Tree n6Spine03538Tree
theorem n6Spine03539_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03539Box n6Spine03539Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03522_ok n6Spine03538_ok

def n6Spine03540Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03540Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Chunk03545Tree n6Chunk03546Tree
theorem n6Spine03540_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03540Box n6Spine03540Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03545_ok n6Chunk03546_ok

def n6Spine03541Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03541Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Chunk03547Tree n6Chunk03548Tree
theorem n6Spine03541_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03541Box n6Spine03541Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03547_ok n6Chunk03548_ok

def n6Spine03542Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03542Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03540Tree n6Spine03541Tree
theorem n6Spine03542_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03542Box n6Spine03542Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03540_ok n6Spine03541_ok

def n6Spine03543Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03543Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Chunk03549Tree n6Chunk03550Tree
theorem n6Spine03543_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03543Box n6Spine03543Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03549_ok n6Chunk03550_ok

def n6Spine03544Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03544Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Chunk03551Tree n6Chunk03552Tree
theorem n6Spine03544_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03544Box n6Spine03544Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03551_ok n6Chunk03552_ok

def n6Spine03545Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03545Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03543Tree n6Spine03544Tree
theorem n6Spine03545_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03545Box n6Spine03545Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03543_ok n6Spine03544_ok

def n6Spine03546Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03546Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03542Tree n6Spine03545Tree
theorem n6Spine03546_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03546Box n6Spine03546Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03542_ok n6Spine03545_ok

def n6Spine03547Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03547Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk03553Tree n6Chunk03554Tree
theorem n6Spine03547_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03547Box n6Spine03547Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03553_ok n6Chunk03554_ok

def n6Spine03548Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03548Tree : CellTree5To9 :=
  .split 2 ⟨1, 1024⟩ n6Chunk03555Tree n6Chunk03556Tree
theorem n6Spine03548_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03548Box n6Spine03548Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03555_ok n6Chunk03556_ok

def n6Spine03549Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03549Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03547Tree n6Spine03548Tree
theorem n6Spine03549_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03549Box n6Spine03549Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03547_ok n6Spine03548_ok

def n6Spine03550Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03550Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk03557Tree n6Chunk03558Tree
theorem n6Spine03550_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03550Box n6Spine03550Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03557_ok n6Chunk03558_ok

def n6Spine03551Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03551Tree : CellTree5To9 :=
  .split 2 ⟨3, 1024⟩ n6Chunk03559Tree n6Chunk03560Tree
theorem n6Spine03551_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03551Box n6Spine03551Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03559_ok n6Chunk03560_ok

def n6Spine03552Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 512⟩, ⟨1, 256⟩⟩
def n6Spine03552Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03550Tree n6Spine03551Tree
theorem n6Spine03552_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03552Box n6Spine03552Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03550_ok n6Spine03551_ok

def n6Spine03553Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03553Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03549Tree n6Spine03552Tree
theorem n6Spine03553_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03553Box n6Spine03553Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03549_ok n6Spine03552_ok

def n6Spine03554Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03554Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03546Tree n6Spine03553Tree
theorem n6Spine03554_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03554Box n6Spine03554Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03546_ok n6Spine03553_ok

def n6Spine03555Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 512⟩⟩
def n6Spine03555Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩ n6Chunk03561Tree n6Chunk03562Tree
theorem n6Spine03555_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03555Box n6Spine03555Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Chunk03561_ok n6Chunk03562_ok

def n6Spine03556Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03556Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Spine03555Tree n6Chunk03563Tree
theorem n6Spine03556_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03556Box n6Spine03556Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03555_ok n6Chunk03563_ok

def n6Spine03557Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03557Tree : CellTree5To9 :=
  .split 2 ⟨1, 512⟩ n6Chunk03564Tree n6Chunk03565Tree
theorem n6Spine03557_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03557Box n6Spine03557Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03564_ok n6Chunk03565_ok

def n6Spine03558Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03558Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03556Tree n6Spine03557Tree
theorem n6Spine03558_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03558Box n6Spine03558Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03556_ok n6Spine03557_ok

def n6Spine03559Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 256⟩⟩
def n6Spine03559Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03554Tree n6Spine03558Tree
theorem n6Spine03559_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03559Box n6Spine03559Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03554_ok n6Spine03558_ok

def n6Spine03560Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03560Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Chunk03566Tree n6Chunk03567Tree
theorem n6Spine03560_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03560Box n6Spine03560Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03566_ok n6Chunk03567_ok

def n6Spine03561Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03561Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03560Tree n6Chunk03568Tree
theorem n6Spine03561_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03561Box n6Spine03561Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03560_ok n6Chunk03568_ok

def n6Spine03562Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03562Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩ n6Chunk03569Tree n6Chunk03570Tree
theorem n6Spine03562_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03562Box n6Spine03562Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03569_ok n6Chunk03570_ok

def n6Spine03563Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨5, 1024⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03563Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩ n6Chunk03571Tree n6Chunk03572Tree
theorem n6Spine03563_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03563Box n6Spine03563Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03571_ok n6Chunk03572_ok

def n6Spine03564Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03564Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Spine03562Tree n6Spine03563Tree
theorem n6Spine03564_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03564Box n6Spine03564Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03562_ok n6Spine03563_ok

def n6Spine03565Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03565Tree : CellTree5To9 :=
  .split 1 ⟨5, 1024⟩ n6Chunk03573Tree n6Chunk03574Tree
theorem n6Spine03565_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03565Box n6Spine03565Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03573_ok n6Chunk03574_ok

def n6Spine03566Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03566Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03564Tree n6Spine03565Tree
theorem n6Spine03566_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03566Box n6Spine03566Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03564_ok n6Spine03565_ok

def n6Spine03567Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03567Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine03561Tree n6Spine03566Tree
theorem n6Spine03567_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03567Box n6Spine03567Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03561_ok n6Spine03566_ok

def n6Spine03568Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03568Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩ n6Chunk03575Tree n6Chunk03576Tree
theorem n6Spine03568_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03568Box n6Spine03568Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03575_ok n6Chunk03576_ok

def n6Spine03569Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03569Tree : CellTree5To9 :=
  .split 2 ⟨5, 1024⟩ n6Chunk03577Tree n6Chunk03578Tree
theorem n6Spine03569_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03569Box n6Spine03569Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03577_ok n6Chunk03578_ok

def n6Spine03570Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨3, 512⟩⟩
def n6Spine03570Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03568Tree n6Spine03569Tree
theorem n6Spine03570_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03570Box n6Spine03570Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03568_ok n6Spine03569_ok

def n6Spine03571Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨7, 1024⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03571Tree : CellTree5To9 :=
  .split 2 ⟨7, 1024⟩ n6Chunk03579Tree n6Chunk03580Tree
theorem n6Spine03571_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03571Box n6Spine03571Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03579_ok n6Chunk03580_ok

def n6Spine03572Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03572Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩ n6Spine03571Tree n6Chunk03581Tree
theorem n6Spine03572_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03572Box n6Spine03572Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03571_ok n6Chunk03581_ok

def n6Spine03573Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03573Tree : CellTree5To9 :=
  .split 1 ⟨7, 1024⟩ n6Chunk03582Tree n6Chunk03583Tree
theorem n6Spine03573_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03573Box n6Spine03573Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03582_ok n6Chunk03583_ok

def n6Spine03574Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03574Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03572Tree n6Spine03573Tree
theorem n6Spine03574_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03574Box n6Spine03574Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03572_ok n6Spine03573_ok

def n6Spine03575Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03575Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Spine03570Tree n6Spine03574Tree
theorem n6Spine03575_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03575Box n6Spine03575Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03570_ok n6Spine03574_ok

def n6Spine03576Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03576Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03567Tree n6Spine03575Tree
theorem n6Spine03576_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03576Box n6Spine03576Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03567_ok n6Spine03575_ok

def n6Spine03577Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨3, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03577Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk03584Tree n6Chunk03585Tree
theorem n6Spine03577_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03577Box n6Spine03577Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03584_ok n6Chunk03585_ok

def n6Spine03578Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨3, 512⟩, ⟨1, 128⟩⟩
def n6Spine03578Tree : CellTree5To9 :=
  .split 0 ⟨7678343, 17974080⟩ n6Chunk03587Tree n6Chunk03588Tree
theorem n6Spine03578_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03578Box n6Spine03578Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Chunk03587_ok n6Chunk03588_ok

def n6Spine03579Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨3, 512⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03579Tree : CellTree5To9 :=
  .split 2 ⟨3, 512⟩ n6Chunk03586Tree n6Spine03578Tree
theorem n6Spine03579_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03579Box n6Spine03579Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03586_ok n6Spine03578_ok

def n6Spine03580Box : CellBox5To9 :=
  ⟨⟨3788837, 8987040⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03580Tree : CellTree5To9 :=
  .split 1 ⟨3, 512⟩ n6Spine03577Tree n6Spine03579Tree
theorem n6Spine03580_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03580Box n6Spine03580Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03577_ok n6Spine03579_ok

def n6Spine03581Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨1, 256⟩, ⟨1, 128⟩⟩
def n6Spine03581Tree : CellTree5To9 :=
  .split 0 ⟨3788837, 8987040⟩ n6Spine03576Tree n6Spine03580Tree
theorem n6Spine03581_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03581Box n6Spine03581Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03576_ok n6Spine03580_ok

def n6Spine03582Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine03582Tree : CellTree5To9 :=
  .split 2 ⟨1, 256⟩ n6Spine03559Tree n6Spine03581Tree
theorem n6Spine03582_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03582Box n6Spine03582Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03559_ok n6Spine03581_ok

def n6Spine03583Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨648251, 1497840⟩, ⟨0, 1⟩, ⟨1, 128⟩, ⟨0, 1⟩, ⟨1, 128⟩⟩
def n6Spine03583Tree : CellTree5To9 :=
  .split 1 ⟨1, 256⟩ n6Spine03539Tree n6Spine03582Tree
theorem n6Spine03583_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03583Box n6Spine03583Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03539_ok n6Spine03582_ok

def n6Spine03584Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine03584Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Chunk03589Tree n6Chunk03590Tree
theorem n6Spine03584_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03584Box n6Spine03584Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Chunk03589_ok n6Chunk03590_ok

def n6Spine03585Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨19, 2048⟩⟩
def n6Spine03585Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03591Tree n6Chunk03592Tree
theorem n6Spine03585_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03585Box n6Spine03585Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03591_ok n6Chunk03592_ok

def n6Spine03586Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨19, 2048⟩, ⟨11, 1024⟩⟩
def n6Spine03586Tree : CellTree5To9 :=
  .split 1 ⟨3, 1024⟩ n6Chunk03593Tree n6Chunk03594Tree
theorem n6Spine03586_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03586Box n6Spine03586Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Chunk03593_ok n6Chunk03594_ok

def n6Spine03587Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨498467, 1198272⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine03587Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Spine03585Tree n6Spine03586Tree
theorem n6Spine03587_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03587Box n6Spine03587Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Spine03585_ok n6Spine03586_ok

def n6Spine03588Box : CellBox5To9 :=
  ⟨⟨498467, 1198272⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine03588Tree : CellTree5To9 :=
  .split 2 ⟨19, 2048⟩ n6Chunk03595Tree n6Chunk03596Tree
theorem n6Spine03588_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03588Box n6Spine03588Tree = true :=
  n6f029_split_ax2 rfl rfl rfl rfl rfl n6Chunk03595_ok n6Chunk03596_ok

def n6Spine03589Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨1, 512⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine03589Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Spine03587Tree n6Spine03588Tree
theorem n6Spine03589_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03589Box n6Spine03589Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Spine03587_ok n6Spine03588_ok

def n6Spine03590Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 256⟩, ⟨1, 128⟩, ⟨11, 1024⟩⟩
def n6Spine03590Tree : CellTree5To9 :=
  .split 1 ⟨1, 512⟩ n6Spine03584Tree n6Spine03589Tree
theorem n6Spine03590_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03590Box n6Spine03590Tree = true :=
  n6f029_split_ax1 rfl rfl rfl rfl rfl n6Spine03584_ok n6Spine03589_ok

def n6Spine03591Box : CellBox5To9 :=
  ⟨⟨461021, 1123380⟩, ⟨3788837, 8987040⟩, ⟨0, 1⟩, ⟨1, 512⟩, ⟨11, 1024⟩, ⟨7, 512⟩⟩
def n6Spine03591Tree : CellTree5To9 :=
  .split 0 ⟨498467, 1198272⟩ n6Chunk03597Tree n6Chunk03598Tree
theorem n6Spine03591_ok :
    checkCellTree5To9 6 none ⟨237, 200⟩ 12 n6Spine03591Box n6Spine03591Tree = true :=
  n6f029_split_ax0 rfl rfl rfl rfl rfl n6Chunk03597_ok n6Chunk03598_ok

end BerryEsseen
