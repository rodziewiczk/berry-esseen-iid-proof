module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box004
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨2500,3125,10000,10250⟩
def d : ℤ := 208
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1lll : Staircase := (.node (.node (.node (.node .empty ⟨(-1110), (-41923), (some ⟨7501, (-60006), (-7588), 0⟩)⟩ .empty) ⟨(-553), (-41879), (some ⟨12435, (-97603), (-12592), 25751⟩)⟩ .empty) ⟨(-415), (-41624), (some ⟨39941, (-313500), (-40445), 173337⟩)⟩ (.node .empty ⟨(-348), (-41156), (some ⟨90515, (-710453), (-91657), 444691⟩)⟩ .empty)) ⟨(-311), (-40480), (some ⟨163624, (-1284293), (-165689), 836965⟩)⟩ (.node (.node .empty ⟨(-276), (-38867), (some ⟨336477, (-2616319), (-341742), 1750920⟩)⟩ .empty) ⟨(-260), (-37246), (some ⟨510928, (-3972782), (-518923), 2679948⟩)⟩ (.node .empty ⟨(-243), (-33844), (some ⟨869666, (-6699650), (-885895), 4556260⟩)⟩ .empty)))
private theorem g1lll_ok : g1lll.pass checker1 = true := by decide +kernel
def g1llr : Staircase := (.node (.node (.node .empty ⟨(-226), (-25541), (some ⟨1726882, (-13181193), (-1764404), 9021176⟩)⟩ .empty) ⟨(-219), (-18345), (some ⟨2432939, (-18401868), (-2493235), 12634703⟩)⟩ (.node .empty ⟨(-213), (-8025), (some ⟨3494620, (-26432039), (-3581228), 18166087⟩)⟩ .empty)) ⟨(-209), 2811, (some ⟨4485794, (-33622886), (-4610908), 23164254⟩)⟩ (.node (.node .empty ⟨(-206), 14323, (some ⟨5472945, (-40656166), (-5642534), 28072826⟩)⟩ .empty) ⟨(-203), 30528, (some ⟨6799674, (-50064320), (-7031788), 34646506⟩)⟩ (.node .empty ⟨(-201), 44964, (some ⟨7853269, (-57315089), (-8145987), 39748237⟩)⟩ .empty)))
private theorem g1llr_ok : g1llr.pass checker1 = true := by decide +kernel
def g1ll : Staircase := .node g1lll ⟨(-234), (-30486), (some ⟨1228080, (-9460762), (-1250997), 6450907⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-234), (-30486), (some ⟨1228080, (-9460762), (-1250997), 6450907⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrl : Staircase := (.node (.node (.node (.node .empty ⟨(-197), 88050, (some ⟨10285412, (-73139951), (-10767587), 51038308⟩)⟩ .empty) ⟨(-195), 119901, (some ⟨11619956, (-81241220), (-12240246), 56925482⟩)⟩ .empty) ⟨(-194), 139248, (some ⟨12380924, (-85841072), (-13082287), 60273224⟩)⟩ (.node .empty ⟨(-193), 161396, (some ⟨12543072, (-85539637), (-13336856), 60308693⟩)⟩ .empty)) ⟨(-192), 186390, (some ⟨12703558, (-85236779), (-13592965), 60345298⟩)⟩ (.node (.node .empty ⟨(-191), 214260, (some ⟨12862372, (-84932490), (-13850637), 60383056⟩)⟩ .empty) ⟨(-190), 244888, (some ⟨12373616, (-79804269), (-13453374), 57099155⟩)⟩ (.node .empty ⟨(-189), 277464, (some ⟨10845644, (-67340118), (-11985457), 48703305⟩)⟩ .empty)))
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := (.node (.node (.node .empty ⟨(-187), 343102, (some ⟨6821852, (-37838538), (-7959332), 28384798⟩)⟩ .empty) ⟨(-186), 371588, (some ⟨4180846, (-20705141), (-5207681), 16249900⟩)⟩ (.node .empty ⟨(-185), 393372, (some ⟨1699296, (-6700498), (-2530949), 5986997⟩)⟩ .empty)) ⟨(-184), 405821, (some ⟨6944, (-12782), (-586462), 551205⟩)⟩ (.node (.node .empty ⟨47, 409399, (some ⟨(-391800), (-1559889), 0, 972302⟩)⟩ .empty) ⟨69, 409751, (some ⟨(-357608), (-1893422), (-34743), 1198887⟩)⟩ (.node .empty ⟨101, 410795, (some ⟨(-244114), (-2769125), (-148164), 1793760⟩)⟩ .empty)))
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by decide +kernel
def g1lr : Staircase := .node g1lrl ⟨(-188), 310857, (some ⟨9195992, (-54650466), (-10367294), 40056219⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-188), 310857, (some ⟨9195992, (-54650466), (-10367294), 40056219⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-199), 63708, (some ⟨9149572, (-66194470), (-9519809), 46003672⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-199), 63708, (some ⟨9149572, (-66194470), (-9519809), 46003672⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rll : Staircase := (.node (.node (.node (.node .empty ⟨152, 415291, (some ⟨240330, (-6539865), (-633125), 4356870⟩)⟩ .empty) ⟨168, 418970, (some ⟨636065, (-9646016), (-1029954), 6469476⟩)⟩ .empty) ⟨178, 422835, (some ⟨1046975, (-12745645), (-1438682), 8571732⟩)⟩ (.node .empty ⟨189, 429952, (some ⟨1797596, (-18404649), (-2185190), 12409716⟩)⟩ .empty)) ⟨194, 434993, (some ⟨2306552, (-22115570), (-2687892), 14920445⟩)⟩ (.node (.node .empty ⟨198, 440341, (some ⟨2830339, (-25870736), (-3203449), 17457982⟩)⟩ .empty) ⟨202, 447441, (some ⟨3571832, (-31479122), (-3941300), 21262588⟩)⟩ (.node .empty ⟨206, 457035, (some ⟨4402538, (-37077614), (-4748751), 25028138⟩)⟩ .empty)))
private theorem g1rll_ok : g1rll.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := (.node (.node (.node .empty ⟨212, 479101, (some ⟨6324002, (-50440339), (-6627318), 34038499⟩)⟩ .empty) ⟨214, 489625, (some ⟨7144079, (-55930381), (-7422650), 37729910⟩)⟩ (.node .empty ⟨215, 495673, (some ⟨7500408, (-57998456), (-7758778), 39104114⟩)⟩ .empty)) ⟨216, 502335, (some ⟨8113012, (-62392311), (-8361487), 42073661⟩)⟩ (.node (.node .empty ⟨217, 509755, (some ⟨8531493, (-64830668), (-8756245), 43694763⟩)⟩ .empty) ⟨218, 517898, (some ⟨8977937, (-67423587), (-9176983), 45418276⟩)⟩ (.node .empty ⟨219, 526968, (some ⟨9765693, (-72977935), (-9949118), 49167579⟩)⟩ .empty)))
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by decide +kernel
def g1rl : Staircase := .node g1rll ⟨209, 466639, (some ⟨5372790, (-44285197), (-5710567), 29911413⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨209, 466639, (some ⟨5372790, (-44285197), (-5710567), 29911413⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrl : Staircase := (.node (.node (.node .empty ⟨221, 548036, (some ⟨10498834, (-76196332), (-10606848), 51247598⟩)⟩ .empty) ⟨222, 560214, (some ⟨11077762, (-79514512), (-11150017), 53451686⟩)⟩ (.node .empty ⟨223, 573664, (some ⟨11288824, (-79639103), (-11312625), 53472877⟩)⟩ .empty)) ⟨224, 588404, (some ⟨11500388, (-79763092), (-11474609), 53494453⟩)⟩ (.node (.node .empty ⟨225, 604422, (some ⟨11712451, (-79886484), (-11635977), 53516407⟩)⟩ .empty) ⟨226, 621706, (some ⟨11925007, (-80009283), (-11796733), 53538735⟩)⟩ (.node .empty ⟨227, 640080, (some ⟨11325994, (-73885244), (-11140124), 49324970⟩)⟩ .empty)))
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := (.node (.node (.node .empty ⟨229, 678859, (some ⟨9684932, (-59234961), (-9405914), 39319359⟩)⟩ .empty) ⟨230, 698157, (some ⟨8540210, (-50157332), (-8232125), 33164429⟩)⟩ (.node .empty ⟨231, 716343, (some ⟨6927367, (-38432590), (-6613219), 25260290⟩)⟩ .empty)) ⟨232, 732422, (some ⟨5155621, (-26499569), (-4862608), 17263204⟩)⟩ (.node (.node .empty ⟨233, 745309, (some ⟨3232477, (-14752536), (-2997488), 9456304⟩)⟩ .empty) ⟨234, 754009, (some ⟨1551499, (-5847091), (-1404833), 3621579⟩)⟩ (.node .empty ⟨2242, 758077, (some ⟨7501, (-60006), (-7588), 0⟩)⟩ .empty)))
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by decide +kernel
def g1rr : Staircase := .node g1rrl ⟨228, 659275, (some ⟨10784319, (-68462063), (-10547339), 45599988⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨228, 659275, (some ⟨10784319, (-68462063), (-10547339), 45599988⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨220, 536948, (some ⟨9959123, (-73093283), (-10100012), 49186008⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨220, 536948, (some ⟨9959123, (-73093283), (-10100012), 49186008⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨133, 412877, (some ⟨(-20611), (-4540140), (-372718), 2999087⟩)⟩ g1r
private theorem g1_point : checker1 ⟨133, 412877, (some ⟨(-20611), (-4540140), (-372718), 2999087⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2lll : Staircase := (.node (.node (.node .empty ⟨(-1016), (-83802), (some ⟨7501, (-60006), (-7588), 0⟩)⟩ .empty) ⟨(-645), (-83558), (some ⟨14326, (-113418), (-14590), 36551⟩)⟩ (.node .empty ⟨(-526), (-82324), (some ⟨55435, (-439206), (-56588), 259329⟩)⟩ .empty)) ⟨(-456), (-78681), (some ⟨207037, (-1599518), (-213163), 1058415⟩)⟩ (.node (.node .empty ⟨(-430), (-74379), (some ⟨437109, (-3354114), (-451074), 2267702⟩)⟩ .empty) ⟨(-409), (-58907), (some ⟨970918, (-7237381), (-1011591), 4971695⟩)⟩ .empty))
private theorem g2lll_ok : g2lll.pass checker2 = true := by decide +kernel
def g2llr : Staircase := (.node (.node (.node .empty ⟨(-390), (-18763), (some ⟨2537644, (-17891268), (-2695972), 12510314⟩)⟩ .empty) ⟨(-385), 11244, (some ⟨3196846, (-21670418), (-3446530), 15310704⟩)⟩ (.node .empty ⟨(-381), 44519, (some ⟨3748397, (-24456873), (-4102946), 17461545⟩)⟩ .empty)) ⟨(-378), 77369, (some ⟨3668517, (-22597768), (-4115280), 16402208⟩)⟩ (.node (.node .empty ⟨(-376), 98729, (some ⟨2971283, (-16941681), (-3457745), 12601856⟩)⟩ .empty) ⟨(-374), 126567, (some ⟨2575218, (-13798371), (-3097309), 10497056⟩)⟩ .empty))
private theorem g2llr_ok : g2llr.pass checker2 = true := by decide +kernel
def g2ll : Staircase := .node g2lll ⟨(-397), (-40302), (some ⟨1738219, (-12592333), (-1828802), 8736641⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-397), (-40302), (some ⟨1738219, (-12592333), (-1828802), 8736641⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrl : Staircase := (.node (.node (.node .empty ⟨(-371), 155701, (some ⟨849386, (-3329030), (-1290983), 2986123⟩)⟩ .empty) ⟨(-370), 162670, (some ⟨396544, (-1260518), (-787209), 1384205⟩)⟩ (.node .empty ⟨(-369), 167124, (some ⟨3166, (-7144), (-327247), 289604⟩)⟩ .empty)) ⟨(-368), 169362, (some ⟨(-202449), 89404, (-62995), 22025⟩)⟩ (.node (.node .empty ⟨(-187), 170884, (some ⟨(-220903), (-879489), 0, 530328⟩)⟩ .empty) ⟨(-132), 171428, (some ⟨(-220439), (-893157), (-538), 539958⟩)⟩ .empty))
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := (.node (.node (.node .empty ⟨(-38), 179288, (some ⟨91155, (-3269111), (-316603), 2164502⟩)⟩ .empty) ⟨(-13), 188610, (some ⟨437491, (-5750475), (-665206), 3858575⟩)⟩ (.node .empty ⟨2, 199862, (some ⟨894237, (-8881320), (-1123512), 5996529⟩)⟩ .empty)) ⟨14, 220863, (some ⟨1608689, (-13587233), (-1840414), 9215962⟩)⟩ (.node (.node .empty ⟨22, 246668, (some ⟨2443698, (-18784630), (-2678616), 12781849⟩)⟩ .empty) ⟨27, 269572, (some ⟨3210694, (-23229622), (-3448475), 15842430⟩)⟩ .empty))
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by decide +kernel
def g2lr : Staircase := .node g2lrl ⟨(-68), 175347, (some ⟨(-84581), (-1935889), (-138409), 1252822⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-68), 175347, (some ⟨(-84581), (-1935889), (-138409), 1252822⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-372), 148165, (some ⟨1565145, (-7267105), (-2061301), 5885007⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-372), 148165, (some ⟨1565145, (-7267105), (-2061301), 5885007⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rll : Staircase := (.node (.node (.node .empty ⟨34, 326066, (some ⟨4525302, (-29430833), (-4771414), 20173854⟩)⟩ .empty) ⟨36, 350832, (some ⟨4978750, (-31344166), (-5232382), 21532719⟩)⟩ (.node .empty ⟨38, 379175, (some ⟨5243356, (-31518254), (-5502972), 21717424⟩)⟩ .empty)) ⟨40, 411370, (some ⟨5283810, (-29928141), (-5551096), 20713782⟩)⟩ (.node (.node .empty ⟨41, 429898, (some ⟨5196154, (-28398053), (-5468453), 19715414⟩)⟩ .empty) ⟨42, 449707, (some ⟨4900701, (-25500678), (-5178078), 17786878⟩)⟩ .empty))
private theorem g2rll_ok : g2rll.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := (.node (.node (.node .empty ⟨44, 488979, (some ⟨4095312, (-19004134), (-4384150), 13434387⟩)⟩ .empty) ⟨45, 508291, (some ⟨4112649, (-18992490), (-4391144), 13400541⟩)⟩ (.node .empty ⟨46, 523587, (some ⟨3240717, (-13561855), (-3517975), 9697422⟩)⟩ .empty)) ⟨47, 536559, (some ⟨2247980, (-8159379), (-2525400), 5994610⟩)⟩ (.node (.node .empty ⟨48, 547471, (some ⟨1892605, (-6919495), (-2131881), 5014624⟩)⟩ .empty) ⟨49, 557051, (some ⟨1019266, (-3359334), (-1235120), 2474034⟩)⟩ .empty))
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by decide +kernel
def g2rl : Staircase := .node g2rll ⟨43, 467613, (some ⟨4472617, (-21918897), (-4756621), 15391469⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨43, 467613, (some ⟨4472617, (-21918897), (-4756621), 15391469⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrl : Staircase := (.node (.node (.node .empty ⟨51, 563219, (some ⟨(-109198), (-227517), (-44468), 63241⟩)⟩ .empty) ⟨238, 564143, (some ⟨(-170765), (-679874), 0, 400662⟩)⟩ (.node .empty ⟨298, 564601, (some ⟨(-159650), (-774036), (-10725), 463632⟩)⟩ .empty)) ⟨363, 567429, (some ⟨(-23581), (-1807562), (-145335), 1165871⟩)⟩ (.node (.node .empty ⟨414, 582474, (some ⟨485681, (-5492923), (-644302), 3661203⟩)⟩ .empty) ⟨430, 589694, (some ⟨1023632, (-9167333), (-1165193), 6138579⟩)⟩ .empty))
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := (.node (.node (.node .empty ⟨452, 642595, (some ⟨2626237, (-17939545), (-2646301), 11951061⟩)⟩ .empty) ⟨457, 667535, (some ⟨2866085, (-18065375), (-2823104), 11971252⟩)⟩ .empty) ⟨461, 690886, (some ⟨2479865, (-14093445), (-2389953), 9246549⟩)⟩ (.node (.node .empty ⟨464, 704613, (some ⟨1769353, (-8882683), (-1668626), 5738274⟩)⟩ .empty) ⟨1676, 716154, (some ⟨7501, (-60006), (-7588), 0⟩)⟩ .empty))
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by decide +kernel
def g2rr : Staircase := .node g2rrl ⟨443, 613740, (some ⟨1837305, (-14024999), (-1931553), 9379662⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨443, 613740, (some ⟨1837305, (-14024999), (-1931553), 9379662⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨50, 561433, (some ⟨187481, (-737266), (-380556), 554775⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨50, 561433, (some ⟨187481, (-737266), (-380556), 554775⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨31, 297649, (some ⟨4016445, (-27627514), (-4260697), 18889401⟩)⟩ g2r
private theorem g2_point : checker2 ⟨31, 297649, (some ⟨4016445, (-27627514), (-4260697), 18889401⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3ll : Staircase := (.node (.node (.node .empty ⟨(-838), (-124463), (some ⟨7423, (-59969), (-7589), 0⟩)⟩ .empty) ⟨(-631), (-114618), (some ⟨145591, (-1113226), (-152141), 727573⟩)⟩ (.node .empty ⟨(-576), (-56761), (some ⟨1104477, (-7514063), (-1202912), 5291003⟩)⟩ .empty)) ⟨(-560), 9054, (some ⟨869942, (-4255206), (-1119185), 3353196⟩)⟩ (.node (.node .empty ⟨(-310), 22588, (some ⟨(-119241), (-533527), (-5672), 307778⟩)⟩ .empty) ⟨(-237), 26564, (some ⟨(-4987), (-1388048), (-122872), 893981⟩)⟩ .empty))
private theorem g3ll_ok : g3ll.pass checker3 = true := by decide +kernel
def g3lr : Staircase := (.node (.node (.node .empty ⟨(-156), 144935, (some ⟨2021212, (-13029040), (-2232724), 9068670⟩)⟩ .empty) ⟨(-149), 205833, (some ⟨2741725, (-15362623), (-3013822), 10860116⟩)⟩ .empty) ⟨(-143), 281601, (some ⟨2568540, (-11435689), (-2902574), 8379360⟩)⟩ (.node (.node .empty ⟨(-138), 338892, (some ⟨1415682, (-4519789), (-1761438), 3629940⟩)⟩ .empty) ⟨(-136), 344487, (some ⟨657286, (-1917378), (-946540), 1625011⟩)⟩ .empty))
private theorem g3lr_ok : g3lr.pass checker3 = true := by decide +kernel
def g3l : Staircase := .node g3ll ⟨(-175), 79411, (some ⟨739399, (-6253767), (-887540), 4257044⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-175), 79411, (some ⟨739399, (-6253767), (-887540), 4257044⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rl : Staircase := (.node (.node (.node .empty ⟨(-134), 348547, (some ⟨(-115120), (-149354), (-88444), 93159⟩)⟩ .empty) ⟨(-133), 349497, (some ⟨(-177362), (-85314), (-11500), 0⟩)⟩ .empty) ⟨(-132), 350366, (some ⟨(-185644), (-99782), 0, 0⟩)⟩ (.node (.node .empty ⟨57, 351335, (some ⟨(-192606), (-766832), 0, 457148⟩)⟩ .empty) ⟨154, 355611, (some ⟨(-107385), (-1402437), (-85381), 891007⟩)⟩ .empty))
private theorem g3rl_ok : g3rl.pass checker3 = true := by decide +kernel
def g3rr : Staircase := (.node (.node (.node .empty ⟨260, 466899, (some ⟨2283802, (-16207519), (-2438328), 10974485⟩)⟩ .empty) ⟨273, 550543, (some ⟨3136041, (-17842603), (-3214518), 12082795⟩)⟩ .empty) ⟨280, 600114, (some ⟨1502815, (-6305509), (-1551846), 4250812⟩)⟩ (.node (.node .empty ⟨552, 613794, (some ⟨(-58265), (-415972), (-15598), 232099⟩)⟩ .empty) ⟨644, 625893, (some ⟨169928, (-1997386), (-235859), 1300831⟩)⟩ .empty))
private theorem g3rr_ok : g3rr.pass checker3 = true := by decide +kernel
def g3r : Staircase := .node g3rl ⟨226, 383415, (some ⟨477758, (-5520837), (-668272), 3699401⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨226, 383415, (some ⟨477758, (-5520837), (-668272), 3699401⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-135), 346472, (some ⟨122904, (-557766), (-360631), 496918⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-135), 346472, (some ⟨122904, (-557766), (-360631), 496918⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4 : Staircase := (.node (.node (.node (.node .empty ⟨(-461), (-47583), (some ⟨(-43540), (-480309), (-28519), 280928⟩)⟩ .empty) ⟨(-361), 31628, (some ⟨530926, (-4286065), (-635547), 2946750⟩)⟩ .empty) ⟨(-332), 149091, (some ⟨1694164, (-8430720), (-1940013), 6151259⟩)⟩ (.node .empty ⟨(-87), 168815, (some ⟨(-163000), (-645844), 0, 378758⟩)⟩ .empty)) ⟨42, 283516, (some ⟨420782, (-4673356), (-589958), 3140153⟩)⟩ (.node (.node .empty ⟨82, 409750, (some ⟨2422508, (-14592804), (-2600983), 10038013⟩)⟩ .empty) ⟨332, 461993, (some ⟨(-125917), (-501319), 0, 284677⟩)⟩ (.node .empty ⟨395, 486181, (some ⟨(-56312), (-998448), (-68759), 623328⟩)⟩ .empty)))
private theorem g4_ok : g4.pass checker4 = true := by decide +kernel
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box004
