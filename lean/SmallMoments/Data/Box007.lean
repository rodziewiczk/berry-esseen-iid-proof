module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box007
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨3125,3750,10250,10500⟩
def d : ℤ := 208
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-621), (-42455), (some ⟨9260, (-59264), (-9413), 0⟩)⟩ .empty) ⟨(-607), (-42416), (some ⟨10275, (-62398), (-10518), 2458⟩)⟩ (.node .empty ⟨(-597), (-42378), (some ⟨10920, (-66320), (-11179), 5188⟩)⟩ .empty)) ⟨(-592), (-42357), (some ⟨11264, (-68407), (-11531), 6640⟩)⟩ (.node (.node .empty ⟨(-589), (-42345), (some ⟨11477, (-69702), (-11749), 7541⟩)⟩ .empty) ⟨(-586), (-42332), (some ⟨11696, (-71030), (-11973), 8465⟩)⟩ (.node .empty ⟨(-583), (-42319), (some ⟨11935, (-71954), (-12256), 9215⟩)⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-559), (-42200), (some ⟨13958, (-84150), (-14333), 17722⟩)⟩ .empty) ⟨(-542), (-42100), (some ⟨15680, (-94535), (-16102), 24965⟩)⟩ (.node .empty ⟨(-522), (-41959), (some ⟨18097, (-109104), (-18584), 35126⟩)⟩ .empty)) ⟨(-477), (-41512), (some ⟨25900, (-153919), (-26633), 66556⟩)⟩ (.node (.node .empty ⟨(-445), (-41023), (some ⟨34267, (-203642), (-35236), 101292⟩)⟩ .empty) ⟨(-421), (-40504), (some ⟨43140, (-256374), (-44360), 138130⟩)⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-577), (-42292), (some ⟨12401, (-74766), (-12735), 11177⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-577), (-42292), (some ⟨12401, (-74766), (-12735), 11177⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-369), (-38555), (some ⟨76627, (-448968), (-79299), 274029⟩)⟩ .empty) ⟨(-346), (-36993), (some ⟨103199, (-600428), (-107143), 381213⟩)⟩ (.node .empty ⟨(-327), (-35081), (some ⟨135561, (-783241), (-141193), 510957⟩)⟩ .empty)) ⟨(-311), (-32760), (some ⟨175219, (-1012376), (-182499), 672422⟩)⟩ (.node (.node .empty ⟨(-299), (-30360), (some ⟨214360, (-1221560), (-224716), 823631⟩)⟩ .empty) ⟨(-289), (-27732), (some ⟨258887, (-1475302), (-271394), 1003226⟩)⟩ .empty))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-272), (-21205), (some ⟨365181, (-2052912), (-385330), 1418543⟩)⟩ .empty) ⟨(-264), (-16757), (some ⟨433286, (-2403295), (-460208), 1675371⟩)⟩ (.node .empty ⟨(-257), (-11777), (some ⟨515455, (-2859055), (-547481), 2000857⟩)⟩ .empty)) ⟨(-251), (-6421), (some ⟨593424, (-3248214), (-634484), 2289385⟩)⟩ (.node (.node .empty ⟨(-246), (-940), (some ⟨675609, (-3673872), (-724777), 2600850⟩)⟩ .empty) ⟨(-241), 5717, (some ⟨774577, (-4184730), (-833719), 2975153⟩)⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-280), (-24675), (some ⟨308964, (-1748679), (-324952), 1199480⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-280), (-24675), (some ⟨308964, (-1748679), (-324952), 1199480⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-392), (-39610), (some ⟨58572, (-345615), (-60422), 200994⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-392), (-39610), (some ⟨58572, (-345615), (-60422), 200994⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-232), 21830, (some ⟨983291, (-5177837), (-1072759), 3726134⟩)⟩ .empty) ⟨(-228), 31317, (some ⟨1112342, (-5820510), (-1217716), 4203829⟩)⟩ (.node .empty ⟨(-224), 42741, (some ⟨1248398, (-6451302), (-1376068), 4686513⟩)⟩ .empty)) ⟨(-220), 56580, (some ⟨1386969, (-7036328), (-1544753), 5153022⟩)⟩ (.node (.node .empty ⟨(-216), 73450, (some ⟨1571598, (-7876923), (-1762674), 5802351⟩)⟩ .empty) ⟨(-213), 88533, (some ⟨1689066, (-8315343), (-1914642), 6174235⟩)⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-207), 126517, (some ⟨1923800, (-9094329), (-2236425), 6880518⟩)⟩ .empty) ⟨(-204), 150216, (some ⟨2036146, (-9411519), (-2402198), 7198825⟩)⟩ (.node .empty ⟨(-202), 167993, (some ⟨2061756, (-9322723), (-2469165), 7209381⟩)⟩ .empty)) ⟨(-200), 187436, (some ⟨2086331, (-9233125), (-2536996), 7220596⟩)⟩ (.node (.node .empty ⟨(-198), 208553, (some ⟨2069444, (-8921067), (-2565887), 7076925⟩)⟩ .empty) ⟨(-196), 231255, (some ⟨1974868, (-8215451), (-2517922), 6652313⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-210), 106083, (some ⟨1817973, (-8793917), (-2082958), 6582447⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-210), 106083, (some ⟨1817973, (-8793917), (-2082958), 6582447⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-193), 267844, (some ⟨1789952, (-7024716), (-2399027), 5903905⟩)⟩ .empty) ⟨(-192), 280538, (some ⟨1701397, (-6523289), (-2330248), 5572600⟩)⟩ (.node .empty ⟨(-191), 293365, (some ⟨1589849, (-5931599), (-2236249), 5170514⟩)⟩ .empty)) ⟨(-190), 306242, (some ⟨1461886, (-5288213), (-2123203), 4724064⟩)⟩ (.node (.node .empty ⟨(-189), 319073, (some ⟨1323880, (-4628017), (-1997259), 4257614⟩)⟩ .empty) ⟨(-188), 331745, (some ⟨1163008, (-3901704), (-1844020), 3731943⟩)⟩ .empty))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-186), 356094, (some ⟨825902, (-2507850), (-1510059), 2690070⟩)⟩ .empty) ⟨(-185), 367492, (some ⟨649167, (-1849681), (-1327532), 2177490⟩)⟩ (.node .empty ⟨(-184), 378179, (some ⟨467453, (-1230763), (-1134017), 1677334⟩)⟩ .empty)) ⟨(-183), 388010, (some ⟨294310, (-703638), (-944333), 1230903⟩)⟩ (.node (.node .empty ⟨(-182), 396854, (some ⟨125911, (-263211), (-753169), 830742⟩)⟩ .empty) ⟨(-181), 404672, (some ⟨723, (-1238), (-607957), 567513⟩)⟩ .empty))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-187), 344129, (some ⟨1008820, (-3240672), (-1694771), 3245603⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-187), 344129, (some ⟨1008820, (-3240672), (-1694771), 3245603⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-194), 255365, (some ⟨1883833, (-7571686), (-2472086), 6263986⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-194), 255365, (some ⟨1883833, (-7571686), (-2472086), 6263986⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-236), 13892, (some ⟨884456, (-4717098), (-958412), 3374760⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-236), 13892, (some ⟨884456, (-4717098), (-958412), 3374760⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-179), 417620, none⟩ .empty) ⟨(-178), 419809, none⟩ (.node .empty ⟨(-177), 422007, none⟩ .empty)) ⟨(-176), 424213, none⟩ (.node (.node .empty ⟨(-175), 426428, none⟩ .empty) ⟨(-174), 427723, (some ⟨(-458929), 118646, 0, 0⟩)⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨37, 430248, (some ⟨(-379991), (-1289300), (-3409), 777915⟩)⟩ .empty) ⟨51, 431837, (some ⟨(-352079), (-1449926), (-30416), 886664⟩)⟩ (.node .empty ⟨69, 434448, (some ⟨(-306998), (-1714785), (-74229), 1066281⟩)⟩ .empty)) ⟨84, 437276, (some ⟨(-255884), (-2002268), (-124523), 1263100⟩)⟩ (.node (.node .empty ⟨97, 440391, (some ⟨(-200060), (-2301617), (-177880), 1465201⟩)⟩ .empty) ⟨109, 444013, (some ⟨(-136958), (-2658729), (-238924), 1707352⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨16, 429309, (some ⟨(-384594), (-1110112), 0, 663514⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨16, 429309, (some ⟨(-384594), (-1110112), 0, 663514⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨128, 451877, (some ⟨957, (-3398751), (-370639), 2207114⟩)⟩ .empty) ⟨136, 456310, (some ⟨77739, (-3817845), (-444236), 2490551⟩)⟩ (.node .empty ⟨145, 462416, (some ⟨183240, (-4362872), (-544023), 2857594⟩)⟩ .empty)) ⟨153, 469147, (some ⟨298168, (-4946458), (-652234), 3250116⟩)⟩ (.node (.node .empty ⟨160, 476348, (some ⟨417654, (-5499225), (-762269), 3619100⟩)⟩ .empty) ⟨167, 485132, (some ⟨562784, (-6214059), (-897758), 4098895⟩)⟩ .empty))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨179, 505281, (some ⟨875609, (-7604767), (-1182465), 5024788⟩)⟩ .empty) ⟨184, 516230, (some ⟨1035970, (-8281814), (-1326416), 5473791⟩)⟩ (.node .empty ⟨188, 526373, (some ⟨1175460, (-8828157), (-1449347), 5833835⟩)⟩ .empty)) ⟨192, 537973, (some ⟨1330307, (-9431572), (-1585431), 6231526⟩)⟩ (.node (.node .empty ⟨196, 551225, (some ⟨1488862, (-9970106), (-1720359), 6582043⟩)⟩ .empty) ⟨199, 562379, (some ⟨1602116, (-10268757), (-1811802), 6771081⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨174, 495966, (some ⟨735266, (-7009141), (-1056153), 4629781⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨174, 495966, (some ⟨735266, (-7009141), (-1056153), 4629781⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨119, 447758, (some ⟨(-71601), (-3024107), (-301960), 1954882⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨119, 447758, (some ⟨(-71601), (-3024107), (-301960), 1954882⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨204, 583528, (some ⟨1797622, (-10747699), (-1966695), 7072171⟩)⟩ .empty) ⟨206, 592946, (some ⟨1876202, (-10918620), (-2027351), 7178163⟩)⟩ (.node .empty ⟨208, 602913, (some ⟨1936655, (-10942977), (-2067416), 7183770⟩)⟩ .empty)) ⟨210, 613431, (some ⟨1976640, (-10819476), (-2085038), 7088803⟩)⟩ (.node (.node .empty ⟨212, 624478, (some ⟨2036618, (-10842929), (-2123907), 7094698⟩)⟩ .empty) ⟨214, 636016, (some ⟨2053537, (-10578623), (-2117056), 6905467⟩)⟩ .empty))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨218, 660273, (some ⟨2041955, (-9824282), (-2057976), 6378270⟩)⟩ .empty) ⟨220, 672771, (some ⟨1976579, (-9134343), (-1969064), 5906575⟩)⟩ (.node .empty ⟨221, 679045, (some ⟨1945581, (-8817813), (-1927105), 5690890⟩)⟩ .empty)) ⟨222, 685302, (some ⟨1915634, (-8518280), (-1886695), 5487220⟩)⟩ (.node (.node .empty ⟨223, 691519, (some ⟨1852856, (-8048910), (-1813857), 5170526⟩)⟩ .empty) ⟨224, 697664, (some ⟨1794157, (-7619198), (-1745904), 4881315⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨216, 647981, (some ⟨2069133, (-10324357), (-2109307), 6724279⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨216, 647981, (some ⟨2069133, (-10324357), (-2109307), 6724279⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨226, 709601, (some ⟨1633491, (-6587386), (-1569683), 4191146⟩)⟩ .empty) ⟨227, 715324, (some ⟨1551304, (-6092926), (-1481253), 3862076⟩)⟩ (.node .empty ⟨228, 720836, (some ⟨1455240, (-5551950), (-1380348), 3503471⟩)⟩ .empty)) ⟨229, 726088, (some ⟨1351036, (-4996311), (-1272759), 3136630⟩)⟩ (.node (.node .empty ⟨230, 731050, (some ⟨1235743, (-4415955), (-1155827), 2755156⟩)⟩ .empty) ⟨231, 735673, (some ⟨1110468, (-3820526), (-1030843), 2365680⟩)⟩ .empty))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨233, 743761, (some ⟨860703, (-2724994), (-786423), 1654963⟩)⟩ .empty) ⟨234, 747151, (some ⟨732053, (-2209437), (-663190), 1323764⟩)⟩ (.node .empty ⟨235, 750060, (some ⟨597718, (-1707289), (-536526), 1003795⟩)⟩ .empty)) ⟨236, 752465, (some ⟨468617, (-1259462), (-416578), 721287⟩)⟩ (.node (.node .empty ⟨238, 755712, (some ⟨223497, (-515547), (-194380), 261292⟩)⟩ .empty) ⟨1709, 757545, (some ⟨9260, (-59264), (-9413), 0⟩)⟩ .empty))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨232, 739923, (some ⟨990036, (-3275682), (-912018), 2011168⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨232, 739923, (some ⟨990036, (-3275682), (-912018), 2011168⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨225, 703701, (some ⟨1724535, (-7148552), (-1667895), 4565763⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨225, 703701, (some ⟨1724535, (-7148552), (-1667895), 4565763⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨202, 574672, (some ⟨1721051, (-10580573), (-1907331), 6968704⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨202, 574672, (some ⟨1721051, (-10580573), (-1907331), 6968704⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-180), 412174, (some ⟨0, 0, (-617209), 576239⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-180), 412174, (some ⟨0, 0, (-617209), 576239⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-835), (-84910), (some ⟨9260, (-59264), (-9413), 0⟩)⟩ .empty) ⟨(-796), (-84872), (some ⟨9312, (-59135), (-9499), 0⟩)⟩ (.node .empty ⟨(-778), (-84858), (some ⟨9382, (-58870), (-9668), 0⟩)⟩ .empty)) ⟨(-770), (-84844), (some ⟨9379, (-58825), (-9693), 0⟩)⟩ (.node (.node .empty ⟨(-765), (-84831), (some ⟨9279, (-59025), (-9554), 0⟩)⟩ .empty) ⟨(-721), (-84572), (some ⟨9162, (-58928), (-9581), 0⟩)⟩ (.node .empty ⟨(-658), (-83296), (some ⟨14162, (-85332), (-15213), 19137⟩)⟩ .empty)))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-578), (-81687), (some ⟨29538, (-176991), (-32355), 84463⟩)⟩ .empty) ⟨(-538), (-78721), (some ⟨46683, (-274848), (-51833), 155207⟩)⟩ (.node .empty ⟨(-508), (-75613), (some ⟨69894, (-408845), (-78100), 251738⟩)⟩ .empty)) ⟨(-482), (-70609), (some ⟨103880, (-594159), (-117594), 387952⟩)⟩ (.node (.node .empty ⟨(-466), (-66298), (some ⟨136429, (-764959), (-156124), 515333⟩)⟩ .empty) ⟨(-453), (-60419), (some ⟨173124, (-950939), (-200363), 656017⟩)⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-616), (-82539), (some ⟨20297, (-120555), (-22159), 44545⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-616), (-82539), (some ⟨20297, (-120555), (-22159), 44545⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-430), (-43805), (some ⟨276952, (-1457887), (-328314), 1045949⟩)⟩ .empty) ⟨(-421), (-33744), (some ⟨331992, (-1692093), (-401120), 1238089⟩)⟩ (.node .empty ⟨(-413), (-21104), (some ⟨390875, (-1930976), (-481539), 1439565⟩)⟩ .empty)) ⟨(-406), (-6382), (some ⟨450984, (-2162518), (-566569), 1641203⟩)⟩ (.node (.node .empty ⟨(-400), 8532, (some ⟨496670, (-2293596), (-640633), 1778479⟩)⟩ .empty) ⟨(-395), 22857, (some ⟨544601, (-2450283), (-716210), 1931223⟩)⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-387), 52726, (some ⟨563239, (-2339927), (-791413), 1939489⟩)⟩ .empty) ⟨(-383), 71113, (some ⟨543343, (-2141255), (-802996), 1843406⟩)⟩ (.node .empty ⟨(-380), 85726, (some ⟨508586, (-1909686), (-791719), 1709414⟩)⟩ .empty)) ⟨(-377), 100129, (some ⟨462086, (-1644597), (-767736), 1546567⟩)⟩ (.node (.node .empty ⟨(-375), 109921, (some ⟨418303, (-1425509), (-737236), 1402435⟩)⟩ .empty) ⟨(-373), 120558, (some ⟨350053, (-1121599), (-678988), 1188276⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-391), 36810, (some ⟨554573, (-2395587), (-753361), 1935021⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-391), 36810, (some ⟨554573, (-2395587), (-753361), 1935021⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-440), (-52092), (some ⟨224172, (-1204598), (-262649), 849606⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-440), (-52092), (some ⟨224172, (-1204598), (-262649), 849606⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-369), 140911, (some ⟨222014, (-626289), (-565321), 824780⟩)⟩ .empty) ⟨(-367), 149526, (some ⟨124771, (-317979), (-466002), 574606⟩)⟩ (.node .empty ⟨(-365), 158118, (some ⟨43714, (-104844), (-381148), 388766⟩)⟩ .empty)) ⟨(-364), 162697, (some ⟨35192, (-84706), (-376447), 374590⟩)⟩ (.node (.node .empty ⟨(-363), 166576, (some ⟨5878, (-22352), (-345862), 315930⟩)⟩ .empty) ⟨(-362), 170916, (some ⟨(-6993), 2446, (-335324), 294473⟩)⟩ (.node .empty ⟨(-361), 175100, (some ⟨(-7235), 2752, (-340663), 299693⟩)⟩ .empty)))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-359), 179434, (some ⟨(-231106), 99166, (-40970), 0⟩)⟩ .empty) ⟨(-358), 181046, (some ⟨(-240913), 79003, (-27553), 0⟩)⟩ (.node .empty ⟨(-357), 182487, (some ⟨(-257057), 45085, (-4324), 0⟩)⟩ .empty)) ⟨(-356), 183707, (some ⟨(-258304), 44918, (-4078), 0⟩)⟩ (.node (.node .empty ⟨(-355), 184916, (some ⟨(-259972), 45285, (-3603), 0⟩)⟩ .empty) ⟨(-354), 186130, (some ⟨(-260862), 45051, (-3665), 0⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-360), 177389, (some ⟨(-142137), 61097, (-160299), 119329⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-360), 177389, (some ⟨(-142137), 61097, (-160299), 119329⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-352), 188459, (some ⟨(-265573), 40725, 0, 0⟩)⟩ .empty) ⟨(-351), 189631, (some ⟨(-266304), 39901, 0, 0⟩)⟩ (.node .empty ⟨(-350), 190794, (some ⟨(-266672), 38078, 0, 0⟩)⟩ .empty)) ⟨(-349), 191970, (some ⟨(-267517), 37688, 0, 0⟩)⟩ (.node (.node .empty ⟨(-342), 193110, (some ⟨(-226748), (-654497), 0, 374378⟩)⟩ .empty) ⟨(-297), 193221, (some ⟨(-226638), (-654181), 0, 374177⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-168), 194700, (some ⟨(-225667), (-649682), 0, 371039⟩)⟩ .empty) ⟨(-143), 196602, (some ⟨(-221653), (-722704), (-4789), 421002⟩)⟩ (.node .empty ⟨(-116), 201880, (some ⟨(-187081), (-909131), (-39853), 549248⟩)⟩ .empty)) ⟨(-95), 207408, (some ⟨(-147759), (-1115055), (-79630), 691060⟩)⟩ (.node (.node .empty ⟨(-79), 212616, (some ⟨(-106811), (-1322067), (-120967), 833879⟩)⟩ .empty) ⟨(-63), 220495, (some ⟨(-51955), (-1592275), (-176354), 1020759⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-215), 193832, (some ⟨(-226259), (-653086), 0, 373482⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-215), 193832, (some ⟨(-226259), (-653086), 0, 373482⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-353), 187286, (some ⟨(-264826), 41545, 0, 0⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-353), 187286, (some ⟨(-264826), 41545, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-371), 130978, (some ⟨306651, (-937286), (-646211), 1061144⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-371), 130978, (some ⟨306651, (-937286), (-646211), 1061144⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-33), 244520, (some ⟨115693, (-2387905), (-346421), 1574708⟩)⟩ .empty) ⟨(-20), 262238, (some ⟨231593, (-2871233), (-462993), 1913247⟩)⟩ (.node .empty ⟨(-9), 281098, (some ⟨359576, (-3329449), (-590547), 2237081⟩)⟩ .empty)) ⟨0, 301975, (some ⟨488991, (-3753118), (-719694), 2540136⟩)⟩ (.node (.node .empty ⟨7, 322006, (some ⟨605998, (-4086954), (-836878), 2784332⟩)⟩ .empty) ⟨13, 343928, (some ⟨716508, (-4371785), (-947802), 2996474⟩)⟩ (.node .empty ⟨18, 362596, (some ⟨821942, (-4587354), (-1057053), 3171344⟩)⟩ .empty)))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨25, 394084, (some ⟨945150, (-4727901), (-1180919), 3298430⟩)⟩ .empty) ⟨28, 410328, (some ⟨978528, (-4653980), (-1213615), 3262019⟩)⟩ (.node .empty ⟨31, 428322, (some ⟨1009148, (-4581152), (-1243860), 3226177⟩)⟩ .empty)) ⟨34, 447428, (some ⟨1006753, (-4333018), (-1239841), 3069742⟩)⟩ (.node (.node .empty ⟨36, 460457, (some ⟨1001435, (-4176715), (-1233214), 2969535⟩)⟩ .empty) ⟨38, 473639, (some ⟨995419, (-4040616), (-1225543), 2880826⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨22, 380854, (some ⟨896827, (-4707123), (-1132472), 3270096⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨22, 380854, (some ⟨896827, (-4707123), (-1132472), 3270096⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨42, 498247, (some ⟨901811, (-3423821), (-1125370), 2461036⟩)⟩ .empty) ⟨44, 510543, (some ⟨866795, (-3240153), (-1085085), 2327005⟩)⟩ (.node .empty ⟨46, 522120, (some ⟨810188, (-2986817), (-1021397), 2140418⟩)⟩ .empty)) ⟨48, 533059, (some ⟨709028, (-2568866), (-911874), 1837941⟩)⟩ (.node (.node .empty ⟨49, 538606, (some ⟨641930, (-2306962), (-840633), 1649826⟩)⟩ .empty) ⟨51, 548389, (some ⟨483751, (-1737543), (-674155), 1239336⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨53, 555622, (some ⟨347484, (-1323464), (-527215), 925340⟩)⟩ .empty) ⟨54, 559862, (some ⟨282266, (-1145058), (-455702), 785061⟩)⟩ (.node .empty ⟨55, 562586, (some ⟨187968, (-874499), (-357235), 585389⟩)⟩ .empty)) ⟨56, 564996, (some ⟨90695, (-613642), (-256465), 392601⟩)⟩ (.node (.node .empty ⟨57, 566967, (some ⟨20822, (-454754), (-181181), 265365⟩)⟩ .empty) ⟨58, 568200, (some ⟨(-23830), (-377334), (-128655), 189500⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨52, 552748, (some ⟨392719, (-1434215), (-579424), 1020641⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨52, 552748, (some ⟨392719, (-1434215), (-579424), 1020641⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨40, 486604, (some ⟨967241, (-3810834), (-1194486), 2725485⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨40, 486604, (some ⟨967241, (-3810834), (-1194486), 2725485⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨60, 570259, (some ⟨(-78811), (-284551), (-62932), 96842⟩)⟩ .empty) ⟨61, 571252, (some ⟨(-77428), (-284723), (-63400), 97127⟩)⟩ (.node .empty ⟨62, 572242, (some ⟨(-76194), (-284795), (-63665), 97190⟩)⟩ .empty)) ⟨63, 572782, (some ⟨(-115511), (-190363), (-24160), 30600⟩)⟩ (.node (.node .empty ⟨64, 573302, (some ⟨(-130330), (-149092), (-10379), 5499⟩)⟩ .empty) ⟨65, 573901, (some ⟨(-132358), (-141006), (-8065), 936⟩)⟩ (.node .empty ⟨66, 574542, (some ⟨(-132082), (-139124), (-7735), 0⟩)⟩ .empty)))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨68, 575844, (some ⟨(-130328), (-138680), (-8073), 0⟩)⟩ .empty) ⟨69, 576492, (some ⟨(-129457), (-138455), (-8241), 0⟩)⟩ (.node .empty ⟨70, 577029, (some ⟨(-136331), (-134128), (-2607), 0⟩)⟩ .empty)) ⟨71, 577648, (some ⟨(-139335), (-131758), 0, 0⟩)⟩ (.node (.node .empty ⟨72, 578223, (some ⟨(-138768), (-131513), 0, 0⟩)⟩ .empty) ⟨73, 578745, (some ⟨(-138259), (-138811), 0, 5063⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨67, 575195, (some ⟨(-131203), (-138903), (-7905), 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨67, 575195, (some ⟨(-131203), (-138903), (-7905), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨240, 580084, (some ⟨(-157797), (-455473), 0, 248076⟩)⟩ .empty) ⟨275, 581943, (some ⟨(-153436), (-519746), (-2819), 287584⟩)⟩ (.node .empty ⟨315, 587396, (some ⟨(-106625), (-722932), (-44514), 423982⟩)⟩ .empty)) ⟨342, 592616, (some ⟨(-57035), (-950115), (-88740), 576844⟩)⟩ (.node (.node .empty ⟨370, 601500, (some ⟨26070, (-1305582), (-161726), 814690⟩)⟩ .empty) ⟨396, 616046, (some ⟨152007, (-1764053), (-268386), 1117277⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨433, 656993, (some ⟨431341, (-2463425), (-484572), 1564199⟩)⟩ .empty) ⟨445, 675855, (some ⟨488506, (-2324894), (-507862), 1459633⟩)⟩ (.node .empty ⟨453, 689344, (some ⟨478085, (-2000783), (-475219), 1237952⟩)⟩ .empty)) ⟨460, 699512, (some ⟨413333, (-1518316), (-395736), 916935⟩)⟩ (.node (.node .empty ⟨465, 706733, (some ⟨322501, (-1053305), (-300463), 613548⟩)⟩ .empty) ⟨472, 712695, (some ⟨169479, (-451497), (-151633), 230652⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨417, 635337, (some ⟨303127, (-2234199), (-391417), 1423697⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨417, 635337, (some ⟨303127, (-2234199), (-391417), 1423697⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨74, 579251, (some ⟨(-137960), (-147980), 0, 11697⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨74, 579251, (some ⟨(-137960), (-147980), 0, 11697⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨59, 569425, (some ⟨(-65485), (-294287), (-82308), 118415⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨59, 569425, (some ⟨(-65485), (-294287), (-82308), 118415⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-46), 232877, (some ⟨29397, (-1987572), (-258886), 1295411⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-46), 232877, (some ⟨29397, (-1987572), (-258886), 1295411⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lll : Staircase := (.node (.node (.node (.node .empty ⟨(-1117), (-127365), (some ⟨9260, (-59264), (-9413), 0⟩)⟩ .empty) ⟨(-871), (-125911), (some ⟨9263, (-58611), (-9786), 0⟩)⟩ .empty) ⟨(-760), (-122173), (some ⟨15773, (-94928), (-18207), 27175⟩)⟩ (.node .empty ⟨(-684), (-114472), (some ⟨38732, (-227179), (-46553), 124858⟩)⟩ .empty)) ⟨(-649), (-108653), (some ⟨65004, (-363215), (-80749), 229736⟩)⟩ (.node (.node .empty ⟨(-621), (-94886), (some ⟨105236, (-556861), (-135401), 384323⟩)⟩ .empty) ⟨(-598), (-75982), (some ⟨155078, (-751321), (-211942), 558951⟩)⟩ (.node .empty ⟨(-581), (-51872), (some ⟨195122, (-858369), (-288568), 686544⟩)⟩ .empty)))
private theorem g3lll_ok : g3lll.pass checker3 = true := by decide +kernel
def g3llr : Staircase := (.node (.node (.node .empty ⟨(-559), (-9951), (some ⟨149863, (-506162), (-314522), 524028⟩)⟩ .empty) ⟨(-552), 4968, (some ⟨74223, (-213521), (-254826), 316724⟩)⟩ (.node .empty ⟨(-546), 16031, (some ⟨11575, (-38370), (-199920), 177754⟩)⟩ .empty)) ⟨(-541), 22941, (some ⟨(-49181), 21176, (-134612), 93642⟩)⟩ (.node (.node .empty ⟨(-536), 27354, (some ⟨(-144461), 1082, (-6530), 0⟩)⟩ .empty) ⟨(-531), 30793, (some ⟨(-149700), (-1422), (-3750), 0⟩)⟩ (.node .empty ⟨(-521), 36247, (some ⟨(-133621), (-385690), 0, 203791⟩)⟩ .empty)))
private theorem g3llr_ok : g3llr.pass checker3 = true := by decide +kernel
def g3ll : Staircase := .node g3lll ⟨(-568), (-27962), (some ⟨190010, (-731180), (-324476), 651693⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-568), (-27962), (some ⟨190010, (-731180), (-324476), 651693⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrl : Staircase := (.node (.node (.node (.node .empty ⟨(-350), 39749, (some ⟨(-132886), (-377301), 0, 198113⟩)⟩ .empty) ⟨(-299), 49960, (some ⟨(-112149), (-493234), (-23809), 282452⟩)⟩ .empty) ⟨(-253), 69138, (some ⟨(-52169), (-784482), (-89168), 489487⟩)⟩ (.node .empty ⟨(-212), 103482, (some ⟨69869, (-1279567), (-222862), 850182⟩)⟩ .empty)) ⟨(-191), 135195, (some ⟨188833, (-1680916), (-356093), 1155645⟩)⟩ (.node (.node .empty ⟨(-176), 167197, (some ⟨311356, (-1993200), (-496131), 1410655⟩)⟩ .empty) ⟨(-164), 202281, (some ⟨425846, (-2173708), (-632798), 1587810⟩)⟩ (.node .empty ⟨(-156), 230407, (some ⟨499548, (-2240435), (-725785), 1677111⟩)⟩ .empty)))
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := (.node (.node (.node .empty ⟨(-144), 284740, (some ⟨517906, (-1934737), (-771208), 1521609⟩)⟩ .empty) ⟨(-140), 301802, (some ⟨494203, (-1787553), (-752457), 1423033⟩)⟩ (.node .empty ⟨(-136), 320238, (some ⟨463086, (-1695335), (-719650), 1342184⟩)⟩ .empty)) ⟨(-133), 332580, (some ⟨367810, (-1343734), (-619478), 1080523⟩)⟩ (.node (.node .empty ⟨(-130), 344255, (some ⟨261392, (-1065246), (-499398), 842597⟩)⟩ .empty) ⟨(-127), 351923, (some ⟨94429, (-595288), (-319521), 474933⟩)⟩ (.node .empty ⟨(-125), 355240, (some ⟨145, (-411657), (-210421), 301198⟩)⟩ .empty)))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-149), 260107, (some ⟨526450, (-2100784), (-769804), 1618803⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-149), 260107, (some ⟨526450, (-2100784), (-769804), 1618803⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-407), 38282, (some ⟨(-133328), (-383949), 0, 202537⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-407), 38282, (some ⟨(-133328), (-383949), 0, 202537⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rll : Staircase := (.node (.node (.node (.node .empty ⟨(-121), 360347, (some ⟨(-138115), (-152505), (-51621), 58549⟩)⟩ .empty) ⟨(-120), 361389, (some ⟨(-161918), (-87094), (-29536), 16470⟩)⟩ .empty) ⟨(-119), 362471, (some ⟨(-161882), (-86965), (-29407), 16236⟩)⟩ (.node .empty ⟨(-118), 363556, (some ⟨(-166436), (-83810), (-23005), 9132⟩)⟩ .empty)) ⟨(-117), 364529, (some ⟨(-172298), (-79819), (-14732), 0⟩)⟩ (.node (.node .empty ⟨(-116), 365354, (some ⟨(-172324), (-87295), (-12395), 0⟩)⟩ .empty) ⟨(-115), 366264, (some ⟨(-171949), (-87569), (-12401), 0⟩)⟩ (.node .empty ⟨(-114), 366802, (some ⟨(-174284), (-87089), (-10168), 0⟩)⟩ .empty)))
private theorem g3rll_ok : g3rll.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := (.node (.node (.node .empty ⟨(-112), 368593, (some ⟨(-173861), (-88178), (-9751), 0⟩)⟩ .empty) ⟨(-111), 369477, (some ⟨(-173412), (-87957), (-9968), 0⟩)⟩ (.node .empty ⟨(-110), 370321, (some ⟨(-175297), (-88069), (-7979), 0⟩)⟩ .empty)) ⟨(-109), 371187, (some ⟨(-176594), (-92154), (-5388), 0⟩)⟩ (.node (.node .empty ⟨(-108), 372014, (some ⟨(-176448), (-92583), (-5128), 0⟩)⟩ .empty) ⟨(-107), 372833, (some ⟨(-176456), (-93386), (-4618), 0⟩)⟩ (.node .empty ⟨(-106), 373603, (some ⟨(-180465), (-93014), (-820), 0⟩)⟩ .empty)))
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by decide +kernel
def g3rl : Staircase := .node g3rll ⟨(-113), 367697, (some ⟨(-173760), (-86899), (-10453), 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-113), 367697, (some ⟨(-173760), (-86899), (-10453), 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrl : Staircase := (.node (.node (.node (.node .empty ⟨(-104), 375159, (some ⟨(-181081), (-92174), 0, 0⟩)⟩ .empty) ⟨(-103), 375932, (some ⟨(-180874), (-91984), 0, 0⟩)⟩ .empty) ⟨(-102), 376699, (some ⟨(-179837), (-94205), 0, 0⟩)⟩ (.node .empty ⟨(-100), 378221, (some ⟨(-179396), (-93838), 0, 0⟩)⟩ .empty)) ⟨9, 379122, (some ⟨(-185900), (-536592), 0, 299554⟩)⟩ (.node (.node .empty ⟨66, 380680, (some ⟨(-185725), (-536088), 0, 299235⟩)⟩ .empty) ⟨135, 394808, (some ⟨(-127924), (-812110), (-53960), 485687⟩)⟩ (.node .empty ⟨189, 427578, (some ⟨19913, (-1439321), (-192980), 915679⟩)⟩ .empty)))
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := (.node (.node (.node .empty ⟨255, 530213, (some ⟨499831, (-2663542), (-620046), 1766117⟩)⟩ .empty) ⟨269, 568006, (some ⟨539017, (-2348668), (-632040), 1554576⟩)⟩ (.node .empty ⟨278, 587343, (some ⟨440009, (-1682278), (-515580), 1100568⟩)⟩ .empty)) ⟨285, 599283, (some ⟨300126, (-1065086), (-366492), 678604⟩)⟩ (.node (.node .empty ⟨294, 610117, (some ⟨49573, (-287447), (-112285), 141170⟩)⟩ .empty) ⟨458, 617697, (some ⟨(-64903), (-187340), 0, 77917⟩)⟩ (.node .empty ⟨543, 625026, (some ⟨(-47966), (-261452), (-13594), 125062⟩)⟩ .empty)))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨230, 477627, (some ⟨275496, (-2269320), (-425605), 1484825⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨230, 477627, (some ⟨275496, (-2269320), (-425605), 1484825⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-105), 374382, (some ⟨(-181291), (-92368), 0, 0⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-105), 374382, (some ⟨(-181291), (-92368), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-123), 357869, (some ⟨(-91857), (-226873), (-106612), 135896⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-123), 357869, (some ⟨(-91857), (-226873), (-106612), 135896⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4l : Staircase := (.node (.node (.node (.node .empty ⟨(-569), (-68292), (some ⟨(-78701), (-223295), 0, 100787⟩)⟩ .empty) ⟨(-440), (-12278), (some ⟨(-38013), (-400561), (-48925), 234517⟩)⟩ .empty) ⟨(-375), 38430, (some ⟨91885, (-844204), (-207425), 585648⟩)⟩ (.node .empty ⟨(-341), 106314, (some ⟨250182, (-1101259), (-422324), 866134⟩)⟩ .empty)) ⟨(-322), 155385, (some ⟨278553, (-991690), (-495862), 850801⟩)⟩ (.node (.node .empty ⟨(-309), 173020, (some ⟨51893, (-392917), (-255291), 350569⟩)⟩ .empty) ⟨(-299), 179668, (some ⟨(-148210), (-41131), (-23151), 0⟩)⟩ (.node .empty ⟨(-290), 188243, (some ⟨(-163035), (-51369), (-7425), 0⟩)⟩ .empty)))
private theorem g4l_ok : g4l.pass checker4 = true := by decide +kernel
def g4r : Staircase := (.node (.node (.node (.node .empty ⟨(-167), 197521, (some ⟨(-164416), (-474580), 0, 260201⟩)⟩ .empty) ⟨(-50), 244091, (some ⟨(-122137), (-658875), (-42966), 390544⟩)⟩ .empty) ⟨21, 305843, (some ⟨62836, (-1378455), (-227909), 897643⟩)⟩ (.node .empty ⟨62, 377109, (some ⟨321745, (-2068541), (-483706), 1402697⟩)⟩ .empty)) ⟨87, 435103, (some ⟨444563, (-1968987), (-597514), 1368028⟩)⟩ (.node (.node .empty ⟨110, 465103, (some ⟨60270, (-422448), (-186884), 268002⟩)⟩ .empty) ⟨258, 480780, (some ⟨(-114462), (-330390), 0, 168698⟩)⟩ (.node .empty ⟨345, 531093, (some ⟨(-100542), (-381553), (-11695), 201017⟩)⟩ .empty)))
private theorem g4r_ok : g4r.pass checker4 = true := by decide +kernel
def g4 : Staircase := .node g4l ⟨(-282), 194207, (some ⟨(-169863), (-57495), 0, 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-282), 194207, (some ⟨(-169863), (-57495), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box007
