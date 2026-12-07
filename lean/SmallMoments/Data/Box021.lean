module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box021
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨5000,7500,12000,13000⟩
def d : ℤ := 96
def c : ℤ := 40970
def checker1 := pointPass box start 0 10 c d
def g1llllll : Staircase := (.node (.node (.node .empty ⟨(-386), (-47865), (some ⟨4507, (-14668), (-4954), (-29549)⟩)⟩ .empty) ⟨(-348), (-47359), (some ⟨6235, (-20118), (-6912), (-25198)⟩)⟩ .empty) ⟨(-319), (-46740), (some ⟨8425, (-26961), (-9312), (-19838)⟩)⟩ (.node .empty ⟨(-299), (-46139), (some ⟨10520, (-33664), (-11627), (-14584)⟩)⟩ .empty))
private theorem g1llllll_ok : g1llllll.pass checker1 = true := by decide +kernel
def g1lllllr : Staircase := (.node (.node (.node .empty ⟨(-285), (-45594), (some ⟨12347, (-39184), (-13768), (-10041)⟩)⟩ .empty) ⟨(-281), (-45414), (some ⟨12970, (-41161), (-14462), (-8481)⟩)⟩ .empty) ⟨(-277), (-45221), (some ⟨13552, (-42655), (-15244), (-7065)⟩)⟩ (.node .empty ⟨(-273), (-45015), (some ⟨14259, (-44880), (-16040), (-5297)⟩)⟩ .empty))
private theorem g1lllllr_ok : g1lllllr.pass checker1 = true := by decide +kernel
def g1lllll : Staircase := .node g1llllll ⟨(-290), (-45790), (some ⟨11624, (-36889), (-12961), (-11853)⟩)⟩ g1lllllr
private theorem g1lllll_point : checker1 ⟨(-290), (-45790), (some ⟨11624, (-36889), (-12961), (-11853)⟩)⟩ = true := by decide +kernel
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllll_point,g1llllll_ok⟩,g1lllllr_ok⟩
def g1llllr : Staircase := (.node (.node (.node (.node .empty ⟨(-267), (-44674), (some ⟨15416, (-48521), (-17341), (-2403)⟩)⟩ .empty) ⟨(-264), (-44497), (some ⟨16042, (-50491), (-18045), (-836)⟩)⟩ .empty) ⟨(-262), (-44369), (some ⟨16389, (-51250), (-18569), 0⟩)⟩ (.node .empty ⟨(-260), (-44219), (some ⟨16818, (-50254), (-19358), 0⟩)⟩ .empty)) ⟨(-258), (-44039), (some ⟨17206, (-49201), (-20149), 0⟩)⟩ (.node (.node .empty ⟨(-257), (-43931), (some ⟨17223, (-48541), (-20488), 0⟩)⟩ .empty) ⟨(-256), (-43827), (some ⟨17420, (-48002), (-20897), 0⟩)⟩ (.node .empty ⟨(-255), (-43705), (some ⟨17637, (-47467), (-21316), 0⟩)⟩ .empty)))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-270), (-44840), (some ⟨14822, (-46653), (-16673), (-3888)⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-270), (-44840), (some ⟨14822, (-46653), (-16673), (-3888)⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-253), (-43450), (some ⟨18003, (-47678), (-21987), 647⟩)⟩ .empty) ⟨(-252), (-43310), (some ⟨18083, (-47560), (-22312), 902⟩)⟩ .empty) ⟨(-251), (-43170), (some ⟨18424, (-48128), (-22671), 1412⟩)⟩ (.node .empty ⟨(-250), (-43032), (some ⟨18682, (-48801), (-22988), 2005⟩)⟩ .empty)) ⟨(-249), (-42887), (some ⟨18945, (-49487), (-23311), 2609⟩)⟩ (.node (.node .empty ⟨(-248), (-42743), (some ⟨19212, (-50186), (-23641), 3224⟩)⟩ .empty) ⟨(-247), (-42588), (some ⟨19485, (-50898), (-23976), 3851⟩)⟩ (.node .empty ⟨(-246), (-42432), (some ⟨19763, (-51624), (-24318), 4490⟩)⟩ .empty)))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-244), (-42129), (some ⟨20140, (-52255), (-25037), 5445⟩)⟩ .empty) ⟨(-243), (-41969), (some ⟨20431, (-53010), (-25399), 6116⟩)⟩ .empty) ⟨(-242), (-41804), (some ⟨20728, (-53780), (-25768), 6799⟩)⟩ (.node .empty ⟨(-241), (-41638), (some ⟨21030, (-54565), (-26144), 7497⟩)⟩ .empty)) ⟨(-240), (-41467), (some ⟨21339, (-55365), (-26527), 8208⟩)⟩ (.node (.node .empty ⟨(-239), (-41293), (some ⟨21653, (-56181), (-26918), 8933⟩)⟩ .empty) ⟨(-238), (-41108), (some ⟨21974, (-57014), (-27317), 9672⟩)⟩ (.node .empty ⟨(-236), (-40751), (some ⟨22636, (-58730), (-28140), 11197⟩)⟩ .empty)))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-245), (-42285), (some ⟨19854, (-51514), (-24682), 4787⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-245), (-42285), (some ⟨19854, (-51514), (-24682), 4787⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-254), (-43573), (some ⟨17758, (-47029), (-21687), 80⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-254), (-43573), (some ⟨17758, (-47029), (-21687), 80⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrlll : Staircase := (.node (.node (.node .empty ⟨(-232), (-39973), (some ⟨23795, (-61323), (-29893), 13984⟩)⟩ .empty) ⟨(-230), (-39562), (some ⟨24533, (-63224), (-30820), 15688⟩)⟩ .empty) ⟨(-228), (-39131), (some ⟨25302, (-65206), (-31786), 17464⟩)⟩ (.node .empty ⟨(-226), (-38686), (some ⟨25833, (-66131), (-32794), 18820⟩)⟩ .empty))
private theorem g1llrlll_ok : g1llrlll.pass checker1 = true := by decide +kernel
def g1llrllr : Staircase := (.node (.node (.node .empty ⟨(-222), (-37734), (some ⟨27521, (-70453), (-34937), 22728⟩)⟩ .empty) ⟨(-219), (-36964), (some ⟨28886, (-73948), (-36670), 25888⟩)⟩ .empty) ⟨(-216), (-36142), (some ⟨30009, (-76312), (-38506), 28655⟩)⟩ (.node .empty ⟨(-213), (-35264), (some ⟨31196, (-78812), (-40459), 31593⟩)⟩ .empty))
private theorem g1llrllr_ok : g1llrllr.pass checker1 = true := by decide +kernel
def g1llrll : Staircase := .node g1llrlll ⟨(-224), (-38212), (some ⟨26659, (-68246), (-33842), 20732⟩)⟩ g1llrllr
private theorem g1llrll_point : checker1 ⟨(-224), (-38212), (some ⟨26659, (-68246), (-33842), 20732⟩)⟩ = true := by decide +kernel
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrll_point,g1llrlll_ok⟩,g1llrllr_ok⟩
def g1llrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-209), (-33995), (some ⟨33388, (-84349), (-43301), 36691⟩)⟩ .empty) ⟨(-207), (-33321), (some ⟨34563, (-87316), (-44824), 39423⟩)⟩ .empty) ⟨(-205), (-32612), (some ⟨35372, (-88775), (-46379), 41533⟩)⟩ (.node .empty ⟨(-203), (-31863), (some ⟨36644, (-91968), (-48047), 44500⟩)⟩ .empty)) ⟨(-200), (-30688), (some ⟨38210, (-95276), (-50649), 48407⟩)⟩ (.node (.node .empty ⟨(-197), (-29419), (some ⟨40539, (-100433), (-53594), 53279⟩)⟩ .empty) ⟨(-194), (-28050), (some ⟨42325, (-104186), (-56587), 57745⟩)⟩ (.node .empty ⟨(-191), (-26574), (some ⟨44231, (-108184), (-59796), 62524⟩)⟩ .empty)))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-211), (-34647), (some ⟨32267, (-81517), (-41848), 34084⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-211), (-34647), (some ⟨32267, (-81517), (-41848), 34084⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-187), (-24434), (some ⟨47786, (-116880), (-64603), 70844⟩)⟩ .empty) ⟨(-185), (-23273), (some ⟨49046, (-119201), (-67071), 74196⟩)⟩ .empty) ⟨(-182), (-21415), (some ⟨51384, (-124099), (-71072), 80120⟩)⟩ (.node .empty ⟨(-179), (-19407), (some ⟨54857, (-131656), (-75678), 87553⟩)⟩ .empty)) ⟨(-176), (-17227), (some ⟨57569, (-137305), (-80357), 94439⟩)⟩ (.node (.node .empty ⟨(-174), (-15671), (some ⟨59206, (-140340), (-83611), 98849⟩)⟩ .empty) ⟨(-172), (-14025), (some ⟨61800, (-146488), (-87274), 104975⟩)⟩ (.node .empty ⟨(-170), (-12282), (some ⟨63590, (-149805), (-90886), 109851⟩)⟩ .empty)))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-166), (-8479), (some ⟨68456, (-160287), (-99014), 122103⟩)⟩ .empty) ⟨(-164), (-6404), (some ⟨70517, (-164110), (-103255), 127801⟩)⟩ .empty) ⟨(-162), (-4209), (some ⟨72682, (-168132), (-107733), 133812⟩)⟩ (.node .empty ⟨(-160), (-1868), (some ⟨76147, (-176147), (-112868), 142143⟩)⟩ .empty)) ⟨(-158), 612, (some ⟨77265, (-176606), (-117433), 146739⟩)⟩ (.node (.node .empty ⟨(-156), 3253, (some ⟨81051, (-185259), (-123187), 155935⟩)⟩ .empty) ⟨(-154), 6064, (some ⟨83651, (-190067), (-128786), 163366⟩)⟩ (.node .empty ⟨(-152), 9057, (some ⟨86708, (-194717), (-134880), 170910⟩)⟩ .empty)))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-168), (-10438), (some ⟨65467, (-153288), (-94691), 114983⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-168), (-10438), (some ⟨65467, (-153288), (-94691), 114983⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-189), (-25534), (some ⟨45962, (-112418), (-62137), 66575⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-189), (-25534), (some ⟨45962, (-112418), (-62137), 66575⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-234), (-40364), (some ⟨23324, (-60516), (-28995), 12783⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-234), (-40364), (some ⟨23324, (-60516), (-28995), 12783⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrllll : Staircase := (.node (.node (.node .empty ⟨(-149), 13920, (some ⟨90232, (-200286), (-144106), 182167⟩)⟩ .empty) ⟨(-148), 15649, (some ⟨92553, (-205439), (-147813), 187908⟩)⟩ .empty) ⟨(-147), 17437, (some ⟨93229, (-205747), (-150922), 191049⟩)⟩ (.node .empty ⟨(-146), 19284, (some ⟨95663, (-211119), (-154862), 197107⟩)⟩ .empty))
private theorem g1lrllll_ok : g1lrllll.pass checker1 = true := by decide +kernel
def g1lrlllr : Staircase := (.node (.node (.node .empty ⟨(-144), 23162, (some ⟨98952, (-217132), (-162357), 206879⟩)⟩ .empty) ⟨(-143), 25201, (some ⟨100024, (-216999), (-166012), 210042⟩)⟩ .empty) ⟨(-142), 27306, (some ⟨100782, (-217416), (-169596), 213698⟩)⟩ (.node .empty ⟨(-141), 29486, (some ⟨103509, (-223300), (-174186), 220589⟩)⟩ .empty))
private theorem g1lrlllr_ok : g1lrlllr.pass checker1 = true := by decide +kernel
def g1lrlll : Staircase := .node g1lrllll ⟨(-145), 21188, (some ⟨96397, (-211526), (-158165), 200480⟩)⟩ g1lrlllr
private theorem g1lrlll_point : checker1 ⟨(-145), 21188, (some ⟨96397, (-211526), (-158165), 200480⟩)⟩ = true := by decide +kernel
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlll_point,g1lrllll_ok⟩,g1lrlllr_ok⟩
def g1lrllr : Staircase := (.node (.node (.node (.node .empty ⟨(-139), 34072, (some ⟨105044, (-224093), (-181868), 228391⟩)⟩ .empty) ⟨(-138), 36487, (some ⟨107947, (-230288), (-186896), 235837⟩)⟩ .empty) ⟨(-137), 38986, (some ⟨108724, (-230659), (-191015), 240003⟩)⟩ (.node .empty ⟨(-136), 41567, (some ⟨109534, (-231105), (-195263), 244326⟩)⟩ .empty)) ⟨(-135), 44244, (some ⟨110296, (-231438), (-199600), 248695⟩)⟩ (.node (.node .empty ⟨(-134), 47013, (some ⟨111094, (-231849), (-204074), 253230⟩)⟩ .empty) ⟨(-133), 49880, (some ⟨114271, (-238478), (-209909), 261642⟩)⟩ (.node .empty ⟨(-132), 52850, (some ⟨115057, (-238818), (-214646), 266409⟩)⟩ .empty)))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-140), 31742, (some ⟨104260, (-223661), (-177970), 224419⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-140), 31742, (some ⟨104260, (-223661), (-177970), 224419⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-130), 59109, (some ⟨116651, (-239536), (-224532), 276369⟩)⟩ .empty) ⟨(-129), 62405, (some ⟨117808, (-239360), (-229859), 281159⟩)⟩ .empty) ⟨(-128), 65824, (some ⟨118554, (-239604), (-235131), 286424⟩)⟩ (.node .empty ⟨(-127), 69361, (some ⟨119341, (-239936), (-240580), 291899⟩)⟩ .empty)) ⟨(-126), 73031, (some ⟨120063, (-240127), (-246150), 297440⟩)⟩ (.node (.node .empty ⟨(-125), 76826, (some ⟨120829, (-240409), (-251908), 303206⟩)⟩ .empty) ⟨(-124), 80763, (some ⟨118655, (-233661), (-256097), 304608⟩)⟩ (.node .empty ⟨(-123), 84839, (some ⟨122601, (-240197), (-264045), 314694⟩)⟩ .empty)))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-120), 97970, (some ⟨121487, (-233255), (-281362), 328971⟩)⟩ .empty) ⟨(-118), 107526, (some ⟨116251, (-218825), (-290924), 332686⟩)⟩ .empty) ⟨(-116), 117776, (some ⟨113806, (-211115), (-302978), 341558⟩)⟩ (.node .empty ⟨(-114), 128755, (some ⟨111401, (-202742), (-315803), 350679⟩)⟩ .empty)) ⟨(-112), 140514, (some ⟨105332, (-187256), (-326916), 355417⟩)⟩ (.node (.node .empty ⟨(-110), 153089, (some ⟨98677, (-172236), (-338470), 361113⟩)⟩ .empty) ⟨(-108), 166516, (some ⟨85513, (-144659), (-345911), 357809⟩)⟩ (.node .empty ⟨(-106), 180825, (some ⟨75335, (-124155), (-356292), 360271⟩)⟩ .empty)))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-122), 89060, (some ⟨120267, (-233245), (-268448), 316249⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-122), 89060, (some ⟨120267, (-233245), (-268448), 316249⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-131), 55922, (some ⟨115882, (-239241), (-219535), 271361⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-131), 55922, (some ⟨115882, (-239241), (-219535), 271361⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrlll : Staircase := (.node (.node (.node .empty ⟨(-104), 196047, (some ⟨59369, (-94991), (-362903), 356052⟩)⟩ .empty) ⟨(-103), 204006, (some ⟨53027, (-83452), (-367729), 356521⟩)⟩ .empty) ⟨(-102), 212203, (some ⟨44310, (-68333), (-370783), 353983⟩)⟩ (.node .empty ⟨(-101), 220641, (some ⟨35994, (-54630), (-374356), 352621⟩)⟩ .empty))
private theorem g1lrrlll_ok : g1lrrlll.pass checker1 = true := by decide +kernel
def g1lrrllr : Staircase := (.node (.node (.node .empty ⟨(-99), 238253, (some ⟨19325, (-28109), (-381921), 350676⟩)⟩ .empty) ⟨(-98), 247449, (some ⟨10252, (-14528), (-385308), 349312⟩)⟩ .empty) ⟨(-97), 256931, (some ⟨3662, (-5058), (-391145), 351888⟩)⟩ (.node .empty ⟨(-96), 266739, (some ⟨0, 0, (-400000), 359030⟩)⟩ .empty))
private theorem g1lrrllr_ok : g1lrrllr.pass checker1 = true := by decide +kernel
def g1lrrll : Staircase := .node g1lrrlll ⟨(-100), 229321, (some ⟨26237, (-38901), (-376815), 349415⟩)⟩ g1lrrllr
private theorem g1lrrll_point : checker1 ⟨(-100), 229321, (some ⟨26237, (-38901), (-376815), 349415⟩)⟩ = true := by decide +kernel
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrll_point,g1lrrlll_ok⟩,g1lrrllr_ok⟩
def g1lrrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-94), 287603, (some ⟨0, 0, (-426079), 385109⟩)⟩ .empty) ⟨(-93), 298717, (some ⟨0, 0, (-439972), 399002⟩)⟩ .empty) ⟨(-92), 310320, (some ⟨0, 0, (-454475), 413505⟩)⟩ (.node .empty ⟨(-91), 322438, (some ⟨0, 0, (-469623), 428653⟩)⟩ .empty)) ⟨(-90), 335101, (some ⟨0, 0, (-485452), 444482⟩)⟩ (.node (.node .empty ⟨(-89), 348339, (some ⟨0, 0, (-502000), 461030⟩)⟩ .empty) ⟨(-88), 362187, (some ⟨0, 0, (-519309), 478339⟩)⟩ (.node .empty ⟨(-87), 376678, (some ⟨0, 0, (-537423), 496453⟩)⟩ .empty)))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-95), 276952, (some ⟨0, 0, (-412765), 371795⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-95), 276952, (some ⟨0, 0, (-412765), 371795⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-85), 396074, (some ⟨(-413455), 182911, (-40970), 0⟩)⟩ .empty) ⟨(-84), 401524, (some ⟨(-418128), 182456, (-40970), 0⟩)⟩ .empty) ⟨(-83), 407008, (some ⟨(-423026), 182930, (-40970), 0⟩)⟩ (.node .empty ⟨(-82), 412527, (some ⟨(-427620), 182451, (-40970), 0⟩)⟩ .empty)) ⟨(-81), 418150, none⟩ (.node (.node .empty ⟨(-80), 422968, none⟩ .empty) ⟨(-79), 427824, none⟩ (.node .empty ⟨(-78), 432719, none⟩ .empty)))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-76), 442619, none⟩ .empty) ⟨(-75), 447622, none⟩ .empty) ⟨(-74), 452661, none⟩ (.node .empty ⟨(-73), 457732, none⟩ .empty)) ⟨(-72), 462836, none⟩ (.node (.node .empty ⟨(-71), 467972, none⟩ .empty) ⟨(-70), 473137, none⟩ (.node .empty ⟨(-69), 478332, none⟩ .empty)))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-77), 437651, none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-77), 437651, none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-86), 390659, (some ⟨(-408735), 183358, (-40970), 0⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-86), 390659, (some ⟨(-408735), 183358, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-105), 188318, (some ⟨68733, (-111837), (-360623), 360006⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-105), 188318, (some ⟨68733, (-111837), (-360623), 360006⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-150), 12248, (some ⟨89552, (-199929), (-141154), 179160⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-150), 12248, (some ⟨89552, (-199929), (-141154), 179160⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlllll : Staircase := (.node (.node (.node .empty ⟨(-67), 488801, none⟩ .empty) ⟨(-66), 493050, (some ⟨(-481304), (-10994), 40054, 1⟩)⟩ .empty) ⟨(-65), 496348, (some ⟨(-480544), (-14308), 39778, 1⟩)⟩ (.node .empty ⟨(-64), 499627, (some ⟨(-478350), (-18985), 39388, 1⟩)⟩ .empty))
private theorem g1rlllll_ok : g1rlllll.pass checker1 = true := by decide +kernel
def g1rllllr : Staircase := (.node (.node (.node .empty ⟨(-62), 503376, (some ⟨(-438297), (-212189), 64772, 53497⟩)⟩ .empty) ⟨(-61), 504673, (some ⟨(-428766), (-252641), 65854, 68982⟩)⟩ .empty) ⟨(-60), 505728, (some ⟨(-419422), (-282477), 64744, 81106⟩)⟩ (.node .empty ⟨(-59), 506609, (some ⟨(-412798), (-307013), 63518, 92225⟩)⟩ .empty))
private theorem g1rllllr_ok : g1rllllr.pass checker1 = true := by decide +kernel
def g1rllll : Staircase := .node g1rlllll ⟨(-63), 501753, (some ⟨(-445921), (-181647), 63277, 43292⟩)⟩ g1rllllr
private theorem g1rllll_point : checker1 ⟨(-63), 501753, (some ⟨(-445921), (-181647), 63277, 43292⟩)⟩ = true := by decide +kernel
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllll_point,g1rlllll_ok⟩,g1rllllr_ok⟩
def g1rlllr : Staircase := (.node (.node (.node (.node .empty ⟨(-57), 508029, (some ⟨(-400391), (-343192), 59358, 109652⟩)⟩ .empty) ⟨(-56), 508619, (some ⟨(-396039), (-357494), 57505, 117181⟩)⟩ .empty) ⟨(-55), 509154, (some ⟨(-392161), (-369930), 55654, 123955⟩)⟩ (.node .empty ⟨(-54), 509642, (some ⟨(-388412), (-381592), 53692, 130516⟩)⟩ .empty)) ⟨(-53), 510093, (some ⟨(-384906), (-392244), 51715, 136683⟩)⟩ (.node (.node .empty ⟨(-52), 510516, (some ⟨(-380452), (-399133), 49323, 140480⟩)⟩ .empty) ⟨(-51), 510910, (some ⟨(-377419), (-407984), 47422, 145835⟩)⟩ (.node .empty ⟨(-50), 511287, (some ⟨(-374913), (-415335), 45789, 150338⟩)⟩ .empty)))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-58), 507366, (some ⟨(-405551), (-325805), 61224, 100866⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-58), 507366, (some ⟨(-405551), (-325805), 61224, 100866⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-48), 511990, (some ⟨(-369452), (-430671), 42016, 160063⟩)⟩ .empty) ⟨(-46), 512641, (some ⟨(-363486), (-440857), 38174, 166493⟩)⟩ .empty) ⟨(-44), 513260, (some ⟨(-359231), (-452443), 34934, 174199⟩)⟩ (.node .empty ⟨(-42), 513857, (some ⟨(-355636), (-462326), 32122, 180825⟩)⟩ .empty)) ⟨(-40), 514439, (some ⟨(-351779), (-472579), 28994, 187892⟩)⟩ (.node (.node .empty ⟨(-38), 515015, (some ⟨(-348217), (-482055), 26042, 194483⟩)⟩ .empty) ⟨(-36), 515583, (some ⟨(-343391), (-488378), 22725, 198812⟩)⟩ (.node .empty ⟨(-34), 516153, (some ⟨(-339399), (-498418), 19237, 206115⟩)⟩ .empty)))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-29), 517605, (some ⟨(-329381), (-517689), 11237, 220007⟩)⟩ .empty) ⟨(-26), 518511, (some ⟨(-324902), (-529673), 7344, 228481⟩)⟩ .empty) ⟨(-23), 519457, (some ⟨(-319324), (-543654), 2231, 238888⟩)⟩ (.node .empty ⟨(-20), 520469, (some ⟨(-316275), (-553610), 0, 245020⟩)⟩ .empty)) ⟨(-17), 521661, (some ⟨(-315119), (-561050), 0, 248095⟩)⟩ (.node (.node .empty ⟨(-14), 523065, (some ⟨(-315354), (-574354), 0, 255471⟩)⟩ .empty) ⟨(-11), 524715, (some ⟨(-314801), (-586267), 0, 261392⟩)⟩ (.node .empty ⟨(-9), 525971, (some ⟨(-313909), (-593096), 0, 264257⟩)⟩ .empty)))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-32), 516728, (some ⟨(-336422), (-506438), 16695, 211735⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-32), 516728, (some ⟨(-336422), (-506438), 16695, 211735⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-49), 511646, (some ⟨(-372260), (-422895), 43992, 155074⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-49), 511646, (some ⟨(-372260), (-422895), 43992, 155074⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrlll : Staircase := (.node (.node (.node .empty ⟨(-5), 528906, (some ⟨(-313132), (-612401), 0, 273844⟩)⟩ .empty) ⟨(-3), 530610, (some ⟨(-313244), (-625144), 0, 280724⟩)⟩ .empty) ⟨(-1), 532494, (some ⟨(-312243), (-634365), 0, 284648⟩)⟩ (.node .empty ⟨1, 534580, (some ⟨(-311224), (-644256), 0, 288865⟩)⟩ .empty))
private theorem g1rlrlll_ok : g1rlrlll.pass checker1 = true := by decide +kernel
def g1rlrllr : Staircase := (.node (.node (.node .empty ⟨3, 536877, (some ⟨(-309104), (-656240), (-1034), 294879⟩)⟩ .empty) ⟨4, 538090, (some ⟨(-307203), (-663541), (-2345), 299134⟩)⟩ .empty) ⟨5, 539338, (some ⟨(-303509), (-667234), (-4328), 300896⟩)⟩ (.node .empty ⟨6, 540613, (some ⟨(-301496), (-674888), (-5712), 305354⟩)⟩ .empty))
private theorem g1rlrllr_ok : g1rlrllr.pass checker1 = true := by decide +kernel
def g1rlrll : Staircase := .node g1rlrlll ⟨2, 535701, (some ⟨(-310705), (-649467), 0, 291089⟩)⟩ g1rlrllr
private theorem g1rlrll_point : checker1 ⟨2, 535701, (some ⟨(-310705), (-649467), 0, 291089⟩)⟩ = true := by decide +kernel
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrll_point,g1rlrlll_ok⟩,g1rlrllr_ok⟩
def g1rlrlr : Staircase := (.node (.node (.node (.node .empty ⟨8, 543251, (some ⟨(-293205), (-689704), (-11528), 315150⟩)⟩ .empty) ⟨9, 544616, (some ⟨(-289269), (-693897), (-13663), 317237⟩)⟩ .empty) ⟨10, 546008, (some ⟨(-285283), (-698176), (-15823), 319377⟩)⟩ (.node .empty ⟨11, 547435, (some ⟨(-282924), (-706721), (-17449), 324388⟩)⟩ .empty)) ⟨12, 548891, (some ⟨(-277548), (-712748), (-20949), 328433⟩)⟩ (.node (.node .empty ⟨13, 550374, (some ⟨(-273388), (-717364), (-23210), 330794⟩)⟩ .empty) ⟨14, 551894, (some ⟨(-267857), (-723598), (-26825), 335026⟩)⟩ (.node .empty ⟨15, 553438, (some ⟨(-263581), (-728408), (-29152), 337528⟩)⟩ .empty)))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨7, 541917, (some ⟨(-296538), (-680241), (-8885), 308838⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨7, 541917, (some ⟨(-296538), (-680241), (-8885), 308838⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node (.node .empty ⟨17, 556627, (some ⟨(-256460), (-742836), (-33425), 345713⟩)⟩ .empty) ⟨18, 558266, (some ⟨(-252021), (-747967), (-35837), 348409⟩)⟩ .empty) ⟨19, 559943, (some ⟨(-246063), (-754795), (-39775), 353158⟩)⟩ (.node .empty ⟨20, 561648, (some ⟨(-241500), (-760113), (-42259), 355993⟩)⟩ .empty)) ⟨21, 563385, (some ⟨(-238388), (-770325), (-44396), 362039⟩)⟩ (.node (.node .empty ⟨22, 565154, (some ⟨(-230678), (-772649), (-48886), 363914⟩)⟩ .empty) ⟨23, 566954, (some ⟨(-227388), (-783179), (-51148), 370172⟩)⟩ (.node .empty ⟨24, 568790, (some ⟨(-221142), (-783934), (-54071), 370042⟩)⟩ .empty)))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node (.node .empty ⟨26, 572561, (some ⟨(-211391), (-795567), (-59353), 376390⟩)⟩ .empty) ⟨27, 574496, (some ⟨(-207798), (-806693), (-61796), 382992⟩)⟩ .empty) ⟨28, 576467, (some ⟨(-201420), (-807548), (-64737), 382961⟩)⟩ (.node .empty ⟨29, 578470, (some ⟨(-195902), (-820722), (-69131), 392089⟩)⟩ .empty)) ⟨30, 580505, (some ⟨(-189438), (-821617), (-72101), 392118⟩)⟩ (.node (.node .empty ⟨31, 582579, (some ⟨(-184226), (-827934), (-74914), 395635⟩)⟩ .empty) ⟨32, 584683, (some ⟨(-177112), (-836084), (-79707), 401635⟩)⟩ (.node .empty ⟨33, 586824, (some ⟨(-170565), (-837022), (-82682), 401748⟩)⟩ .empty)))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨25, 570656, (some ⟨(-217702), (-794760), (-56422), 376470⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨25, 570656, (some ⟨(-217702), (-794760), (-56422), 376470⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨16, 555015, (some ⟨(-260846), (-737783), (-31039), 343063⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨16, 555015, (some ⟨(-260846), (-737783), (-31039), 343063⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-7), 527364, (some ⟨(-314079), (-604469), 0, 270493⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-7), 527364, (some ⟨(-314079), (-604469), 0, 270493⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrllll : Staircase := (.node (.node (.node .empty ⟨35, 591206, (some ⟨(-159707), (-850144), (-88527), 409160⟩)⟩ .empty) ⟨36, 593455, (some ⟨(-153093), (-851119), (-91489), 409337⟩)⟩ .empty) ⟨37, 595733, (some ⟨(-147537), (-857837), (-94459), 413153⟩)⟩ (.node .empty ⟨38, 598047, (some ⟨(-141914), (-864628), (-97461), 417013⟩)⟩ .empty))
private theorem g1rrllll_ok : g1rrllll.pass checker1 = true := by decide +kernel
def g1rrlllr : Staircase := (.node (.node (.node .empty ⟨40, 602784, (some ⟨(-127442), (-874384), (-105681), 423914⟩)⟩ .empty) ⟨41, 605203, (some ⟨(-120709), (-875399), (-108635), 424203⟩)⟩ .empty) ⟨42, 607652, (some ⟨(-114850), (-882410), (-111746), 428249⟩)⟩ (.node .empty ⟨43, 610140, (some ⟨(-108085), (-883435), (-114683), 428574⟩)⟩ .empty))
private theorem g1rrlllr_ok : g1rrlllr.pass checker1 = true := by decide +kernel
def g1rrlll : Staircase := .node g1rrllll ⟨39, 600397, (some ⟨(-135232), (-865633), (-100411), 417249⟩)⟩ g1rrlllr
private theorem g1rrlll_point : checker1 ⟨39, 600397, (some ⟨(-135232), (-865633), (-100411), 417249⟩)⟩ = true := by decide +kernel
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlll_point,g1rrllll_ok⟩,g1rrlllr_ok⟩
def g1rrllr : Staircase := (.node (.node (.node (.node .empty ⟨45, 615210, (some ⟨(-92399), (-887315), (-122855), 432112⟩)⟩ .empty) ⟨46, 617794, (some ⟨(-85628), (-888328), (-125747), 432508⟩)⟩ .empty) ⟨47, 620411, (some ⟨(-78862), (-889337), (-128618), 432921⟩)⟩ (.node .empty ⟨48, 623059, (some ⟨(-72101), (-890343), (-131468), 433350⟩)⟩ .empty)) ⟨49, 625738, (some ⟨(-65344), (-891343), (-134297), 433795⟩)⟩ (.node (.node .empty ⟨50, 628446, (some ⟨(-58591), (-892339), (-137107), 434254⟩)⟩ .empty) ⟨51, 631186, (some ⟨(-51844), (-893330), (-139897), 434729⟩)⟩ (.node .empty ⟨52, 633952, (some ⟨(-45100), (-894316), (-142667), 435217⟩)⟩ .empty)))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨44, 612657, (some ⟨(-101324), (-884458), (-117597), 428919⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨44, 612657, (some ⟨(-101324), (-884458), (-117597), 428919⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node (.node .empty ⟨54, 639567, (some ⟨(-31268), (-890095), (-147629), 432499⟩)⟩ .empty) ⟨55, 642411, (some ⟨(-24266), (-884913), (-149772), 429326⟩)⟩ .empty) ⟨56, 645276, (some ⟨(-15275), (-887643), (-155033), 432897⟩)⟩ (.node .empty ⟨57, 648164, (some ⟨(-8410), (-882475), (-157071), 429797⟩)⟩ .empty)) ⟨58, 651069, (some ⟨(-1635), (-877327), (-159046), 426739⟩)⟩ (.node (.node .empty ⟨59, 653996, (some ⟨5051, (-872230), (-160961), 423743⟩)⟩ .empty) ⟨60, 656931, (some ⟨11650, (-867152), (-162816), 420788⟩)⟩ (.node .empty ⟨61, 659885, (some ⟨20531, (-857970), (-166548), 417412⟩)⟩ .empty)))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node (.node .empty ⟨63, 665817, (some ⟨33217, (-848071), (-169946), 411815⟩)⟩ .empty) ⟨64, 668790, (some ⟨39340, (-837538), (-170815), 405746⟩)⟩ .empty) ⟨65, 671768, (some ⟨45305, (-827195), (-171608), 399829⟩)⟩ (.node .empty ⟨66, 674745, (some ⟨51117, (-817037), (-172328), 394058⟩)⟩ .empty)) ⟨67, 677720, (some ⟨56781, (-807060), (-172980), 388429⟩)⟩ (.node (.node .empty ⟨68, 680693, (some ⟨62063, (-792097), (-172785), 379912⟩)⟩ .empty) ⟨69, 683644, (some ⟨67141, (-777536), (-172518), 371678⟩)⟩ (.node .empty ⟨70, 686591, (some ⟨72025, (-763386), (-172189), 363726⟩)⟩ .empty)))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨62, 662848, (some ⟨26916, (-853011), (-168274), 414595⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨62, 662848, (some ⟨26916, (-853011), (-168274), 414595⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨53, 636748, (some ⟨(-38362), (-895297), (-145418), 435719⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨53, 636748, (some ⟨(-38362), (-895297), (-145418), 435719⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrlll : Staircase := (.node (.node (.node .empty ⟨72, 692411, (some ⟨80895, (-731638), (-170579), 345946⟩)⟩ .empty) ⟨73, 695286, (some ⟨84851, (-714315), (-169319), 336284⟩)⟩ .empty) ⟨74, 698131, (some ⟨90650, (-698870), (-170383), 329617⟩)⟩ (.node .empty ⟨75, 700931, (some ⟨93756, (-678650), (-168255), 318340⟩)⟩ .empty))
private theorem g1rrrlll_ok : g1rrrlll.pass checker1 = true := by decide +kernel
def g1rrrllr : Staircase := (.node (.node (.node .empty ⟨77, 706414, (some ⟨98917, (-637103), (-163276), 295297⟩)⟩ .empty) ⟨78, 709087, (some ⟨100982, (-616029), (-160469), 283674⟩)⟩ .empty) ⟨79, 711695, (some ⟨102864, (-596006), (-157708), 272693⟩)⟩ (.node .empty ⟨80, 714246, (some ⟨105400, (-571674), (-155668), 260937⟩)⟩ .empty))
private theorem g1rrrllr_ok : g1rrrllr.pass checker1 = true := by decide +kernel
def g1rrrll : Staircase := .node g1rrrlll ⟨76, 703695, (some ⟨96652, (-659303), (-166127), 307612⟩)⟩ g1rrrllr
private theorem g1rrrll_point : checker1 ⟨76, 703695, (some ⟨96652, (-659303), (-166127), 307612⟩)⟩ = true := by decide +kernel
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrll_point,g1rrrlll_ok⟩,g1rrrllr_ok⟩
def g1rrrlr : Staircase := (.node (.node (.node (.node .empty ⟨82, 719140, (some ⟨106023, (-522977), (-147235), 234200⟩)⟩ .empty) ⟨83, 721492, (some ⟨105504, (-497202), (-142383), 220101⟩)⟩ .empty) ⟨84, 723740, (some ⟨104489, (-471013), (-137213), 205822⟩)⟩ (.node .empty ⟨85, 725906, (some ⟨103030, (-444770), (-131806), 191564⟩)⟩ .empty)) ⟨86, 727990, (some ⟨101182, (-418780), (-126238), 177497⟩)⟩ (.node (.node .empty ⟨87, 729961, (some ⟨98630, (-391555), (-120128), 162795⟩)⟩ .empty) ⟨88, 731846, (some ⟨95840, (-365391), (-114057), 148730⟩)⟩ (.node .empty ⟨89, 733621, (some ⟨92217, (-337633), (-107324), 133840⟩)⟩ .empty)))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨81, 716732, (some ⟨106001, (-547943), (-151690), 247893⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨81, 716732, (some ⟨106001, (-547943), (-151690), 247893⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node (.node .empty ⟨91, 736887, (some ⟨84670, (-283812), (-94534), 106065⟩)⟩ .empty) ⟨92, 738289, (some ⟨79543, (-256460), (-87054), 91481⟩)⟩ .empty) ⟨93, 739613, (some ⟨74301, (-230610), (-79758), 77766⟩)⟩ (.node .empty ⟨94, 740820, (some ⟨68499, (-204626), (-72159), 64030⟩)⟩ .empty)) ⟨95, 741960, (some ⟨69751, (-203382), (-72154), 63628⟩)⟩ (.node (.node .empty ⟨96, 743109, (some ⟨72428, (-204938), (-73754), 65432⟩)⟩ .empty) ⟨97, 744270, (some ⟨74480, (-206265), (-74569), 66425⟩)⟩ (.node .empty ⟨98, 745442, (some ⟨76553, (-207605), (-75393), 67429⟩)⟩ .empty)))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node (.node .empty ⟨100, 747140, (some ⟨29972, (-77498), (-28678), 0⟩)⟩ .empty) ⟨101, 747573, (some ⟨30480, (-76758), (-28812), 0⟩)⟩ .empty) ⟨102, 747999, (some ⟨30963, (-75488), (-29034), 1⟩)⟩ (.node .empty ⟨103, 748417, (some ⟨31444, (-75277), (-29079), 1⟩)⟩ .empty)) ⟨104, 748825, (some ⟨31880, (-74011), (-29299), 0⟩)⟩ (.node (.node .empty ⟨105, 749227, (some ⟨32313, (-73273), (-29431), 0⟩)⟩ .empty) ⟨106, 749620, (some ⟨32732, (-72541), (-29562), 1⟩)⟩ (.node .empty ⟨107, 750007, (some ⟨33134, (-71807), (-29692), 0⟩)⟩ .empty)))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨99, 746626, (some ⟨78646, (-208958), (-76224), 68442⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨99, 746626, (some ⟨78646, (-208958), (-76224), 68442⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨90, 735290, (some ⟨88250, (-310534), (-100517), 119364⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨90, 735290, (some ⟨88250, (-310534), (-100517), 119364⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨71, 689514, (some ⟨76723, (-749610), (-171800), 356031⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨71, 689514, (some ⟨76723, (-749610), (-171800), 356031⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨34, 588999, (some ⟨(-165169), (-843546), (-85589), 405432⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨34, 588999, (some ⟨(-165169), (-843546), (-85589), 405432⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-68), 483553, none⟩ g1r
private theorem g1_point : checker1 ⟨(-68), 483553, none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 10 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-489), (-95730), (some ⟨4500, (-14644), (-4946), (-29568)⟩)⟩ .empty) ⟨(-433), (-95311), (some ⟨4240, (-13834), (-5016), (-29853)⟩)⟩ .empty) ⟨(-388), (-94089), (some ⟨4685, (-16177), (-6296), (-27513)⟩)⟩ (.node (.node .empty ⟨(-368), (-93545), (some ⟨5646, (-20048), (-7909), (-24157)⟩)⟩ .empty) ⟨(-359), (-93230), (some ⟨6243, (-22544), (-8816), (-22122)⟩)⟩ .empty))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-350), (-92723), (some ⟨6811, (-24479), (-9932), (-20151)⟩)⟩ .empty) ⟨(-344), (-92310), (some ⟨7436, (-27328), (-10703), (-18081)⟩)⟩ .empty) ⟨(-340), (-92041), (some ⟨7652, (-27740), (-11349), (-17271)⟩)⟩ (.node (.node .empty ⟨(-336), (-91730), (some ⟨7972, (-28820), (-12008), (-16136)⟩)⟩ .empty) ⟨(-333), (-91496), (some ⟨8461, (-31224), (-12470), (-14571)⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-354), (-92973), (some ⟨6589, (-23838), (-9402), (-20958)⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-354), (-92973), (some ⟨6589, (-23838), (-9402), (-20958)⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-329), (-91142), (some ⟨8609, (-31059), (-13273), (-13877)⟩)⟩ .empty) ⟨(-327), (-90924), (some ⟨8617, (-30662), (-13700), (-13648)⟩)⟩ .empty) ⟨(-325), (-90713), (some ⟨8676, (-30716), (-14120), (-13213)⟩)⟩ (.node (.node .empty ⟨(-323), (-90453), (some ⟨8522, (-29476), (-14593), (-13326)⟩)⟩ .empty) ⟨(-321), (-90242), (some ⟨8662, (-30195), (-15013), (-12576)⟩)⟩ .empty))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-317), (-89641), (some ⟨9060, (-32423), (-15879), (-10678)⟩)⟩ .empty) ⟨(-315), (-89322), (some ⟨9127, (-32712), (-16361), (-10064)⟩)⟩ .empty) ⟨(-313), (-88995), (some ⟨9309, (-33680), (-16846), (-9133)⟩)⟩ (.node .empty ⟨(-311), (-88654), (some ⟨9375, (-33930), (-17367), (-8500)⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-319), (-89946), (some ⟨8903, (-31587), (-15428), (-11515)⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-319), (-89946), (some ⟨8903, (-31587), (-15428), (-11515)⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-331), (-91344), (some ⟨8595, (-31512), (-12851), (-14071)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-331), (-91344), (some ⟨8595, (-31512), (-12851), (-14071)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-307), (-87782), (some ⟨9735, (-35847), (-18438), (-6544)⟩)⟩ .empty) ⟨(-305), (-87360), (some ⟨9982, (-37222), (-19001), (-5345)⟩)⟩ .empty) ⟨(-303), (-86943), (some ⟨10146, (-38045), (-19599), (-4369)⟩)⟩ (.node (.node .empty ⟨(-301), (-86522), (some ⟨10459, (-39785), (-20209), (-2954)⟩)⟩ .empty) ⟨(-298), (-85857), (some ⟨10698, (-40978), (-21192), (-1423)⟩)⟩ .empty))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-292), (-84355), (some ⟨10992, (-39760), (-23571), 0⟩)⟩ .empty) ⟨(-289), (-83439), (some ⟨10752, (-37444), (-24819), 0⟩)⟩ .empty) ⟨(-286), (-82393), (some ⟨10428, (-35027), (-26099), 0⟩)⟩ (.node .empty ⟨(-283), (-81156), (some ⟨10479, (-35068), (-27415), 1255⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-295), (-85146), (some ⟨10983, (-41878), (-22285), 0⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-295), (-85146), (some ⟨10983, (-41878), (-22285), 0⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrrl : Staircase := (.node (.node (.node .empty ⟨(-277), (-78598), (some ⟨11016, (-37809), (-30282), 5327⟩)⟩ .empty) ⟨(-274), (-77228), (some ⟨11028, (-38300), (-31809), 7084⟩)⟩ .empty) ⟨(-271), (-75794), (some ⟨11434, (-40251), (-33513), 9642⟩)⟩ (.node (.node .empty ⟨(-267), (-73846), (some ⟨11303, (-40168), (-35841), 11896⟩)⟩ .empty) ⟨(-263), (-71421), (some ⟨11973, (-43306), (-38546), 15967⟩)⟩ .empty))
private theorem g2lllrrl_ok : g2lllrrl.pass checker2 = true := by decide +kernel
def g2lllrrr : Staircase := (.node (.node (.node .empty ⟨(-255), (-65939), (some ⟨12511, (-47094), (-44531), 23645⟩)⟩ .empty) ⟨(-251), (-62860), (some ⟨12295, (-47588), (-47809), 27192⟩)⟩ .empty) ⟨(-247), (-59456), (some ⟨12371, (-47999), (-51547), 30925⟩)⟩ (.node .empty ⟨(-242), (-54868), (some ⟨12574, (-49210), (-56760), 36472⟩)⟩ .empty))
private theorem g2lllrrr_ok : g2lllrrr.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := .node g2lllrrl ⟨(-259), (-68766), (some ⟨11680, (-43275), (-41249), 18704⟩)⟩ g2lllrrr
private theorem g2lllrr_point : checker2 ⟨(-259), (-68766), (some ⟨11680, (-43275), (-41249), 18704⟩)⟩ = true := by decide +kernel
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrr_point,g2lllrrl_ok⟩,g2lllrrr_ok⟩
def g2lllr : Staircase := .node g2lllrl ⟨(-280), (-79890), (some ⟨10696, (-36223), (-28795), 3145⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-280), (-79890), (some ⟨10696, (-36223), (-28795), 3145⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-309), (-88236), (some ⟨9566, (-34958), (-17890), (-7502)⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-309), (-88236), (some ⟨9566, (-34958), (-17890), (-7502)⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-235), (-46946), (some ⟨11128, (-48944), (-64433), 44401⟩)⟩ .empty) ⟨(-232), (-43144), (some ⟨11839, (-51264), (-68772), 49490⟩)⟩ .empty) ⟨(-229), (-39067), (some ⟨10645, (-50006), (-72572), 52976⟩)⟩ (.node (.node .empty ⟨(-226), (-34721), (some ⟨9618, (-49676), (-76773), 57303⟩)⟩ .empty) ⟨(-224), (-31673), (some ⟨8982, (-47675), (-79798), 59215⟩)⟩ .empty))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-220), (-25134), (some ⟨6389, (-43770), (-85680), 63707⟩)⟩ .empty) ⟨(-218), (-21637), (some ⟨4883, (-42148), (-88783), 66417⟩)⟩ .empty) ⟨(-216), (-17941), (some ⟨3356, (-39432), (-92045), 68561⟩)⟩ (.node .empty ⟨(-214), (-14064), (some ⟨1527, (-37244), (-95356), 71259⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-222), (-28479), (some ⟨7362, (-46275), (-82498), 61799⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-222), (-28479), (some ⟨7362, (-46275), (-82498), 61799⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-210), (-5413), (some ⟨(-2042), (-32224), (-102654), 76749⟩)⟩ .empty) ⟨(-208), (-665), (some ⟨(-3783), (-30000), (-106686), 79994⟩)⟩ .empty) ⟨(-206), 4327, (some ⟨(-5823), (-26372), (-110756), 82504⟩)⟩ (.node (.node .empty ⟨(-204), 9564, (some ⟨(-9829), (-20787), (-113923), 83961⟩)⟩ .empty) ⟨(-202), 15084, (some ⟨(-13512), (-14249), (-117436), 84873⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-198), 27025, (some ⟨(-21842), (-1986), (-124703), 87854⟩)⟩ .empty) ⟨(-196), 33475, (some ⟨(-26134), 4426, (-128638), 89441⟩)⟩ .empty) ⟨(-194), 40274, (some ⟨(-30397), 9864, (-132973), 92003⟩)⟩ (.node .empty ⟨(-192), 47561, (some ⟨(-31829), 10242, (-139854), 98884⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-200), 20903, (some ⟨(-17763), (-8475), (-120918), 86535⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-200), 20903, (some ⟨(-17763), (-8475), (-120918), 86535⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-212), (-9895), (some ⟨(-215), (-35579), (-98939), 74483⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-212), (-9895), (some ⟨(-215), (-35579), (-98939), 74483⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-188), 63544, (some ⟨(-36482), 12371, (-153942), 112972⟩)⟩ .empty) ⟨(-186), 72313, (some ⟨(-39873), 14347, (-161017), 120047⟩)⟩ .empty) ⟨(-184), 81697, (some ⟨(-41744), 14830, (-169915), 128945⟩)⟩ (.node (.node .empty ⟨(-183), 86625, (some ⟨(-43361), 15699, (-174072), 133102⟩)⟩ .empty) ⟨(-182), 91697, (some ⟨(-45126), 16701, (-178278), 137308⟩)⟩ .empty))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-180), 102367, (some ⟨(-48270), 18257, (-187578), 146608⟩)⟩ .empty) ⟨(-179), 107927, (some ⟨(-50675), 19881, (-191770), 150800⟩)⟩ .empty) ⟨(-178), 113637, (some ⟨(-51889), 20215, (-197260), 156290⟩)⟩ (.node .empty ⟨(-177), 119514, (some ⟨(-53704), 21165, (-202415), 161445⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-181), 96957, (some ⟨(-46808), 17603, (-182734), 141764⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-181), 96957, (some ⟨(-46808), 17603, (-182734), 141764⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrrl : Staircase := (.node (.node (.node .empty ⟨(-175), 131790, (some ⟨(-57816), 23492, (-212960), 171990⟩)⟩ .empty) ⟨(-174), 138194, (some ⟨(-59666), 24385, (-218803), 177833⟩)⟩ .empty) ⟨(-173), 143524, (some ⟨(-207334), 90434, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-172), 146832, (some ⟨(-210348), 90934, (-40970), 0⟩)⟩ .empty) ⟨(-171), 150156, (some ⟨(-213356), 91422, (-40970), 0⟩)⟩ .empty))
private theorem g2llrrrl_ok : g2llrrrl.pass checker2 = true := by decide +kernel
def g2llrrrr : Staircase := (.node (.node (.node .empty ⟨(-169), 156849, (some ⟨(-218940), 91039, (-40970), 0⟩)⟩ .empty) ⟨(-168), 160218, (some ⟨(-221900), 91488, (-40970), 0⟩)⟩ .empty) ⟨(-167), 163425, (some ⟨(-232955), 96488, (-29644), (-11326)⟩)⟩ (.node .empty ⟨(-166), 166614, (some ⟨(-237047), 98787, (-28557), (-12413)⟩)⟩ .empty))
private theorem g2llrrrr_ok : g2llrrrr.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := .node g2llrrrl ⟨(-170), 153497, (some ⟨(-215974), 90578, (-40970), 0⟩)⟩ g2llrrrr
private theorem g2llrrr_point : checker2 ⟨(-170), 153497, (some ⟨(-215974), 90578, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrr_point,g2llrrrl_ok⟩,g2llrrrr_ok⟩
def g2llrr : Staircase := .node g2llrrl ⟨(-176), 125589, (some ⟨(-56249), 22891, (-207094), 166124⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-176), 125589, (some ⟨(-56249), 22891, (-207094), 166124⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-190), 55291, (some ⟨(-34566), 11692, (-146332), 105362⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-190), 55291, (some ⟨(-34566), 11692, (-146332), 105362⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-238), (-50449), (some ⟨11654, (-48822), (-60937), 40725⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-238), (-50449), (some ⟨11654, (-48822), (-60937), 40725⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-164), 173105, (some ⟨(-243321), 100426, (-27988), (-12982)⟩)⟩ .empty) ⟨(-163), 176374, (some ⟨(-247818), 103180, (-26555), (-14415)⟩)⟩ .empty) ⟨(-162), 179275, (some ⟨(-265706), 110258, (-4461), (-36509)⟩)⟩ (.node (.node .empty ⟨(-161), 182160, (some ⟨(-268575), 110498, (-3781), (-37189)⟩)⟩ .empty) ⟨(-160), 185025, (some ⟨(-271764), 111794, (-3199), (-37771)⟩)⟩ .empty))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-158), 190908, (some ⟨(-278301), 114494, (-1908), (-39062)⟩)⟩ .empty) ⟨(-157), 193854, (some ⟨(-281158), 115169, (-1587), (-39383)⟩)⟩ .empty) ⟨(-156), 196840, (some ⟨(-285380), 117824, (-165), (-40805)⟩)⟩ (.node (.node .empty ⟨(-155), 199830, (some ⟨(-288044), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-154), 202843, (some ⟨(-290505), 118126, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-159), 187968, (some ⟨(-274993), 113108, (-2585), (-38385)⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-159), 187968, (some ⟨(-274993), 113108, (-2585), (-38385)⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-152), 208947, (some ⟨(-295427), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-151), 212037, (some ⟨(-297888), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-150), 215153, (some ⟨(-300349), 118126, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-149), 218293, (some ⟨(-302809), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-148), 221460, (some ⟨(-305270), 118126, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-146), 227871, (some ⟨(-310192), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-145), 231115, (some ⟨(-312653), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-144), 234385, (some ⟨(-315114), 118126, 0, (-40970)⟩)⟩ (.node .empty ⟨(-143), 237680, (some ⟨(-317575), 118126, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-147), 224653, (some ⟨(-307731), 118126, 0, (-40970)⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-147), 224653, (some ⟨(-307731), 118126, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-153), 205882, (some ⟨(-292966), 118126, 0, (-40970)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-153), 205882, (some ⟨(-292966), 118126, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-141), 244348, (some ⟨(-322497), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-140), 247720, (some ⟨(-324958), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-139), 251118, (some ⟨(-327419), 118126, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-138), 254542, (some ⟨(-329880), 118126, 0, (-40970)⟩)⟩ .empty) ⟨(-137), 257990, (some ⟨(-332178), 117881, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-135), 264934, (some ⟨(-335147), 115187, 0, (-40970)⟩)⟩ .empty) ⟨(-134), 268110, (some ⟨(-329674), 56467, 12937, (-28033)⟩)⟩ .empty) ⟨(-133), 270633, (some ⟨(-323464), (-5418), 26412, (-14106)⟩)⟩ (.node .empty ⟨(-132), 272908, (some ⟨(-325577), (-8529), 27339, (-12920)⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-136), 261441, (some ⟨(-333133), 115732, 0, (-40970)⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-136), 261441, (some ⟨(-333133), 115732, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-130), 276561, (some ⟨(-314809), (-64646), 35583, 1⟩)⟩ .empty) ⟨(-129), 278289, (some ⟨(-312545), (-68176), 35289, 1⟩)⟩ .empty) ⟨(-128), 279911, (some ⟨(-313140), (-70333), 35631, 523⟩)⟩ (.node (.node .empty ⟨(-127), 281621, (some ⟨(-314954), (-71484), 36133, 1120⟩)⟩ .empty) ⟨(-126), 283298, (some ⟨(-314569), (-71717), 35716, 723⟩)⟩ .empty))
private theorem g2lrlrrl_ok : g2lrlrrl.pass checker2 = true := by decide +kernel
def g2lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-124), 286309, (some ⟨(-296042), (-142414), 33685, 31072⟩)⟩ .empty) ⟨(-123), 287510, (some ⟨(-294320), (-151382), 33397, 35065⟩)⟩ .empty) ⟨(-122), 288508, (some ⟨(-285309), (-184893), 31857, 50233⟩)⟩ (.node .empty ⟨(-120), 290113, (some ⟨(-275064), (-221581), 29314, 67406⟩)⟩ .empty))
private theorem g2lrlrrr_ok : g2lrlrrr.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := .node g2lrlrrl ⟨(-125), 284902, (some ⟨(-307639), (-99366), 35127, 12369⟩)⟩ g2lrlrrr
private theorem g2lrlrr_point : checker2 ⟨(-125), 284902, (some ⟨(-307639), (-99366), 35127, 12369⟩)⟩ = true := by decide +kernel
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrr_point,g2lrlrrl_ok⟩,g2lrlrrr_ok⟩
def g2lrlr : Staircase := .node g2lrlrl ⟨(-131), 274884, (some ⟨(-318142), (-59767), 35989, 0⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-131), 274884, (some ⟨(-318142), (-59767), 35989, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-142), 241001, (some ⟨(-320036), 118126, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-142), 241001, (some ⟨(-320036), 118126, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-116), 292632, (some ⟨(-263855), (-259436), 24886, 86654⟩)⟩ .empty) ⟨(-114), 293625, (some ⟨(-259819), (-270952), 22658, 93078⟩)⟩ .empty) ⟨(-112), 294597, (some ⟨(-254654), (-278744), 19715, 97427⟩)⟩ (.node (.node .empty ⟨(-110), 295553, (some ⟨(-250907), (-287569), 17209, 102881⟩)⟩ .empty) ⟨(-108), 296598, (some ⟨(-247810), (-295943), 14831, 108382⟩)⟩ .empty))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-101), 300232, (some ⟨(-238936), (-319640), 6522, 125729⟩)⟩ .empty) ⟨(-96), 302834, (some ⟨(-232717), (-332211), 0, 136318⟩)⟩ .empty) ⟨(-91), 305635, (some ⟨(-238697), (-345168), 0, 147244⟩)⟩ (.node .empty ⟨(-86), 310107, (some ⟨(-243172), (-352006), 0, 153127⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-105), 298046, (some ⟨(-243943), (-306452), 11430, 115774⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-105), 298046, (some ⟨(-243943), (-306452), 11430, 115774⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-78), 319610, (some ⟨(-240919), (-368022), (-6266), 166393⟩)⟩ .empty) ⟨(-75), 323542, (some ⟨(-235472), (-373157), (-11540), 171189⟩)⟩ .empty) ⟨(-72), 327654, (some ⟨(-231384), (-377496), (-15853), 175100⟩)⟩ (.node (.node .empty ⟨(-69), 331987, (some ⟨(-229062), (-385614), (-19554), 181704⟩)⟩ .empty) ⟨(-66), 336825, (some ⟨(-224578), (-391562), (-24404), 186859⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-62), 343837, (some ⟨(-218945), (-400822), (-30774), 194485⟩)⟩ .empty) ⟨(-60), 347690, (some ⟨(-214084), (-405146), (-35417), 198622⟩)⟩ .empty) ⟨(-58), 351872, (some ⟨(-212933), (-411799), (-37665), 203420⟩)⟩ (.node .empty ⟨(-56), 355898, (some ⟨(-209577), (-414531), (-40871), 205631⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-64), 340249, (some ⟨(-219933), (-394788), (-28690), 190058⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-64), 340249, (some ⟨(-219933), (-394788), (-28690), 190058⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-82), 314750, (some ⟨(-243570), (-358171), (-1960), 158251⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-82), 314750, (some ⟨(-243570), (-358171), (-1960), 158251⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨(-52), 364469, (some ⟨(-203027), (-426666), (-48286), 215378⟩)⟩ .empty) ⟨(-50), 368999, (some ⟨(-196116), (-427313), (-53845), 217178⟩)⟩ .empty) ⟨(-49), 371300, (some ⟨(-195106), (-431615), (-55356), 220247⟩)⟩ (.node (.node .empty ⟨(-48), 373667, (some ⟨(-192597), (-430955), (-57176), 219940⟩)⟩ .empty) ⟨(-47), 376183, (some ⟨(-191637), (-435292), (-58632), 222966⟩)⟩ .empty))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-45), 381119, (some ⟨(-188200), (-439073), (-61872), 225714⟩)⟩ .empty) ⟨(-44), 383642, (some ⟨(-185766), (-438421), (-63615), 225393⟩)⟩ .empty) ⟨(-43), 386173, (some ⟨(-184744), (-442943), (-65109), 228497⟩)⟩ (.node .empty ⟨(-42), 388768, (some ⟨(-180018), (-444667), (-69236), 231277⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨(-46), 378632, (some ⟨(-189141), (-434664), (-60441), 222688⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨(-46), 378632, (some ⟨(-189141), (-434664), (-60441), 222688⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-40), 394174, (some ⟨(-176625), (-448725), (-72418), 234152⟩)⟩ .empty) ⟨(-39), 396877, (some ⟨(-175693), (-453264), (-73781), 237115⟩)⟩ .empty) ⟨(-38), 399619, (some ⟨(-173350), (-452603), (-75415), 236759⟩)⟩ (.node (.node .empty ⟨(-37), 402294, (some ⟨(-172372), (-457084), (-76769), 239638⟩)⟩ .empty) ⟨(-36), 405099, (some ⟨(-170074), (-456413), (-78343), 239248⟩)⟩ .empty))
private theorem g2lrrrrl_ok : g2lrrrrl.pass checker2 = true := by decide +kernel
def g2lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-34), 410839, (some ⟨(-165680), (-455012), (-81266), 238331⟩)⟩ .empty) ⟨(-33), 413773, (some ⟨(-163785), (-454099), (-82399), 237537⟩)⟩ .empty) ⟨(-32), 416504, (some ⟨(-159929), (-462015), (-86842), 244610⟩)⟩ (.node .empty ⟨(-31), 419489, (some ⟨(-157708), (-461405), (-88299), 244238⟩)⟩ .empty))
private theorem g2lrrrrr_ok : g2lrrrrr.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := .node g2lrrrrl ⟨(-35), 407950, (some ⟨(-167947), (-455611), (-79736), 238673⟩)⟩ g2lrrrrr
private theorem g2lrrrr_point : checker2 ⟨(-35), 407950, (some ⟨(-167947), (-455611), (-79736), 238673⟩)⟩ = true := by decide +kernel
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrr_point,g2lrrrrl_ok⟩,g2lrrrrr_ok⟩
def g2lrrr : Staircase := .node g2lrrrl ⟨(-41), 391504, (some ⟨(-179098), (-449292), (-70639), 234363⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-41), 391504, (some ⟨(-179098), (-449292), (-70639), 234363⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-54), 360033, (some ⟨(-204577), (-419049), (-45657), 209921⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-54), 360033, (some ⟨(-204577), (-419049), (-45657), 209921⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-118), 291455, (some ⟨(-268094), (-245810), 26907, 79434⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-118), 291455, (some ⟨(-268094), (-245810), 26907, 79434⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-165), 169850, (some ⟨(-240167), 99579, (-28276), (-12694)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-165), 169850, (some ⟨(-240167), 99579, (-28276), (-12694)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨(-29), 425387, (some ⟨(-154846), (-465538), (-90634), 246440⟩)⟩ .empty) ⟨(-28), 428456, (some ⟨(-152978), (-464667), (-91672), 245631⟩)⟩ .empty) ⟨(-27), 431551, (some ⟨(-151081), (-463852), (-92730), 244887⟩)⟩ (.node (.node .empty ⟨(-26), 434672, (some ⟨(-149334), (-462935), (-93615), 243973⟩)⟩ .empty) ⟨(-25), 437815, (some ⟨(-147604), (-462033), (-94468), 243060⟩)⟩ .empty))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨(-23), 444199, (some ⟨(-145313), (-465525), (-95853), 244138⟩)⟩ .empty) ⟨(-22), 447399, (some ⟨(-143550), (-464710), (-96671), 243261⟩)⟩ .empty) ⟨(-21), 450588, (some ⟨(-142052), (-461478), (-96831), 240513⟩)⟩ (.node (.node .empty ⟨(-20), 453820, (some ⟨(-140493), (-457184), (-96863), 237094⟩)⟩ .empty) ⟨(-19), 457080, (some ⟨(-135121), (-457708), (-101336), 239828⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨(-24), 441011, (some ⟨(-146599), (-466776), (-95533), 245653⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨(-24), 441011, (some ⟨(-146599), (-466776), (-95533), 245653⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨(-17), 463817, (some ⟨(-132147), (-449581), (-101243), 233336⟩)⟩ .empty) ⟨(-16), 467187, (some ⟨(-131139), (-445176), (-100635), 229524⟩)⟩ .empty) ⟨(-15), 470532, (some ⟨(-129912), (-441169), (-100278), 226160⟩)⟩ (.node (.node .empty ⟨(-14), 473855, (some ⟨(-128906), (-437051), (-99659), 222564⟩)⟩ .empty) ⟨(-13), 477146, (some ⟨(-127918), (-433046), (-99009), 219036⟩)⟩ .empty))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨(-11), 483629, (some ⟨(-126626), (-424681), (-96862), 211204⟩)⟩ .empty) ⟨(-10), 486811, (some ⟨(-126045), (-420624), (-95684), 207311⟩)⟩ .empty) ⟨(-9), 489958, (some ⟨(-125749), (-416388), (-94148), 203060⟩)⟩ (.node .empty ⟨(-8), 493165, (some ⟨(-124884), (-412874), (-93249), 199717⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨(-12), 480403, (some ⟨(-127381), (-428677), (-97818), 214915⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨(-12), 480403, (some ⟨(-127381), (-428677), (-97818), 214915⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨(-18), 460412, (some ⟨(-133528), (-453698), (-101411), 236687⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-18), 460412, (some ⟨(-133528), (-453698), (-101411), 236687⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨(-6), 499489, (some ⟨(-124828), (-404454), (-89400), 190717⟩)⟩ .empty) ⟨(-5), 502585, (some ⟨(-124457), (-400766), (-87819), 186785⟩)⟩ .empty) ⟨(-4), 505613, (some ⟨(-124785), (-396493), (-85383), 181879⟩)⟩ (.node (.node .empty ⟨(-3), 508589, (some ⟨(-124389), (-393041), (-83738), 178042⟩)⟩ .empty) ⟨(-2), 511573, (some ⟨(-124517), (-389181), (-81440), 173480⟩)⟩ .empty))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨0, 517457, (some ⟨(-119750), (-382531), (-82136), 169399⟩)⟩ .empty) ⟨1, 520236, (some ⟨(-119032), (-376752), (-80406), 164520⟩)⟩ .empty) ⟨2, 523030, (some ⟨(-121492), (-364715), (-74561), 153353⟩)⟩ (.node .empty ⟨3, 525537, (some ⟨(-121168), (-354503), (-71897), 145822⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨(-1), 514554, (some ⟨(-119640), (-388839), (-84785), 175346⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨(-1), 514554, (some ⟨(-119640), (-388839), (-84785), 175346⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrrl : Staircase := (.node (.node (.node .empty ⟨5, 530581, (some ⟨(-120879), (-339241), (-66615), 133253⟩)⟩ .empty) ⟨6, 533171, (some ⟨(-119006), (-326863), (-65539), 126451⟩)⟩ .empty) ⟨7, 535824, (some ⟨(-116773), (-319395), (-65343), 122574⟩)⟩ (.node (.node .empty ⟨8, 538591, (some ⟨(-115117), (-308048), (-64307), 116468⟩)⟩ .empty) ⟨9, 541096, (some ⟨(-113057), (-301564), (-64154), 113192⟩)⟩ .empty))
private theorem g2rllrrl_ok : g2rllrrl.pass checker2 = true := by decide +kernel
def g2rllrrr : Staircase := (.node (.node (.node .empty ⟨11, 545353, (some ⟨(-127955), (-267675), (-40729), 77989⟩)⟩ .empty) ⟨12, 547464, (some ⟨(-125370), (-266524), (-41187), 77449⟩)⟩ .empty) ⟨13, 549571, (some ⟨(-123206), (-262697), (-41042), 75375⟩)⟩ (.node .empty ⟨14, 551624, (some ⟨(-122391), (-250631), (-39023), 68611⟩)⟩ .empty))
private theorem g2rllrrr_ok : g2rllrrr.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := .node g2rllrrl ⟨10, 543464, (some ⟨(-127273), (-281946), (-44741), 87615⟩)⟩ g2rllrrr
private theorem g2rllrr_point : checker2 ⟨10, 543464, (some ⟨(-127273), (-281946), (-44741), 87615⟩)⟩ = true := by decide +kernel
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrr_point,g2rllrrl_ok⟩,g2rllrrr_ok⟩
def g2rllr : Staircase := .node g2rllrl ⟨4, 527986, (some ⟨(-121431), (-348760), (-68978), 140080⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨4, 527986, (some ⟨(-121431), (-348760), (-68978), 140080⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-7), 496358, (some ⟨(-125153), (-408296), (-91001), 194759⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-7), 496358, (some ⟨(-125153), (-408296), (-91001), 194759⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨16, 555773, (some ⟨(-121809), (-223187), (-34033), 53418⟩)⟩ .empty) ⟨17, 557784, (some ⟨(-121497), (-211335), (-31833), 46944⟩)⟩ .empty) ⟨18, 559707, (some ⟨(-121872), (-197105), (-28910), 39128⟩)⟩ (.node (.node .empty ⟨19, 561539, (some ⟨(-121719), (-183962), (-26788), 32556⟩)⟩ .empty) ⟨20, 563321, (some ⟨(-122294), (-171342), (-23968), 25645⟩)⟩ .empty))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨22, 566064, (some ⟨(-129196), (-153384), (-11443), 7887⟩)⟩ .empty) ⟨23, 567614, (some ⟨(-126971), (-153096), (-11963), 8041⟩)⟩ .empty) ⟨24, 569120, (some ⟨(-127206), (-142249), (-9631), 2391⟩)⟩ (.node .empty ⟨25, 570526, (some ⟨(-126216), (-137361), (-8831), 0⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨21, 564622, (some ⟨(-129707), (-154249), (-12977), 9835⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨21, 564622, (some ⟨(-129707), (-154249), (-12977), 9835⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨27, 573325, (some ⟨(-122245), (-136234), (-9608), 0⟩)⟩ .empty) ⟨29, 576207, (some ⟨(-118355), (-135062), (-10375), 0⟩)⟩ .empty) ⟨31, 578907, (some ⟨(-114552), (-133872), (-11122), 0⟩)⟩ (.node (.node .empty ⟨33, 581590, (some ⟨(-110833), (-132662), (-11852), 0⟩)⟩ .empty) ⟨35, 584275, (some ⟨(-107203), (-131459), (-12557), 0⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨39, 589511, (some ⟨(-100188), (-128981), (-13925), 0⟩)⟩ .empty) ⟨40, 590578, (some ⟨(-100120), (-124140), (-12724), (-2546)⟩)⟩ .empty) ⟨41, 591874, (some ⟨(-99387), (-121381), (-12148), (-3943)⟩)⟩ (.node .empty ⟨42, 593159, (some ⟨(-98667), (-118726), (-11599), (-5275)⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨37, 586902, (some ⟨(-103653), (-130204), (-13255), 0⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨37, 586902, (some ⟨(-103653), (-130204), (-13255), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨26, 571903, (some ⟨(-124221), (-136804), (-9221), 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨26, 571903, (some ⟨(-124221), (-136804), (-9221), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨44, 595636, (some ⟨(-96849), (-114626), (-10946), (-7179)⟩)⟩ .empty) ⟨45, 596812, (some ⟨(-96025), (-112548), (-10584), (-8157)⟩)⟩ .empty) ⟨46, 598002, (some ⟨(-95093), (-110801), (-10341), (-8933)⟩)⟩ (.node (.node .empty ⟨47, 599166, (some ⟨(-94054), (-109365), (-10211), (-9519)⟩)⟩ .empty) ⟨48, 600209, (some ⟨(-93032), (-107968), (-10084), (-10086)⟩)⟩ .empty))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨50, 602055, (some ⟨(-91039), (-105283), (-9837), (-11171)⟩)⟩ .empty) ⟨51, 603065, (some ⟨(-90067), (-103993), (-9717), (-11690)⟩)⟩ .empty) ⟨52, 604112, (some ⟨(-88751), (-103409), (-9885), (-11765)⟩)⟩ (.node .empty ⟨53, 605165, (some ⟨(-87685), (-102401), (-9862), (-12117)⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨49, 601184, (some ⟨(-92027), (-106608), (-9959), (-10637)⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨49, 601184, (some ⟨(-92027), (-106608), (-9959), (-10637)⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrrl : Staircase := (.node (.node (.node .empty ⟨55, 607201, (some ⟨(-85078), (-101570), (-10239), (-12030)⟩)⟩ .empty) ⟨56, 608217, (some ⟨(-84146), (-100705), (-10157), (-12275)⟩)⟩ .empty) ⟨57, 609219, (some ⟨(-83353), (-99668), (-9979), (-12643)⟩)⟩ (.node (.node .empty ⟨58, 610207, (some ⟨(-82445), (-98847), (-9903), (-12874)⟩)⟩ .empty) ⟨59, 611180, (some ⟨(-81554), (-98039), (-9826), (-13105)⟩)⟩ .empty))
private theorem g2rlrrrl_ok : g2rlrrrl.pass checker2 = true := by decide +kernel
def g2rlrrrr : Staircase := (.node (.node (.node .empty ⟨61, 613088, (some ⟨(-79678), (-96660), (-9776), (-13424)⟩)⟩ .empty) ⟨62, 614025, (some ⟨(-78824), (-95900), (-9703), (-13641)⟩)⟩ .empty) ⟨63, 614946, (some ⟨(-77854), (-95332), (-9726), (-13733)⟩)⟩ (.node .empty ⟨64, 615857, (some ⟨(-76894), (-94775), (-9751), (-13821)⟩)⟩ .empty))
private theorem g2rlrrrr_ok : g2rlrrrr.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := .node g2rlrrrl ⟨60, 612140, (some ⟨(-80546), (-97432), (-9848), (-13205)⟩)⟩ g2rlrrrr
private theorem g2rlrrr_point : checker2 ⟨60, 612140, (some ⟨(-80546), (-97432), (-9848), (-13205)⟩)⟩ = true := by decide +kernel
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrr_point,g2rlrrrl_ok⟩,g2rlrrrr_ok⟩
def g2rlrr : Staircase := .node g2rlrrl ⟨54, 606176, (some ⟨(-86242), (-102110), (-10151), (-12003)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨54, 606176, (some ⟨(-86242), (-102110), (-10151), (-12003)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨43, 594403, (some ⟨(-97816), (-116491), (-11205), (-6342)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨43, 594403, (some ⟨(-97816), (-116491), (-11205), (-6342)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨15, 553652, (some ⟨(-122029), (-236440), (-36520), 60768⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨15, 553652, (some ⟨(-122029), (-236440), (-36520), 60768⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨66, 617640, (some ⟨(-82277), (-102806), (-5962), (-6565)⟩)⟩ .empty) ⟨67, 618425, (some ⟨(-87842), (-110538), (-2621), 0⟩)⟩ .empty) ⟨68, 619112, (some ⟨(-88211), (-110214), (-1970), 0⟩)⟩ (.node (.node .empty ⟨69, 619783, (some ⟨(-88583), (-109916), (-1343), 0⟩)⟩ .empty) ⟨70, 620437, (some ⟨(-88958), (-109642), (-741), 0⟩)⟩ .empty))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨72, 621700, (some ⟨(-88000), (-109261), (-601), 0⟩)⟩ .empty) ⟨73, 622328, (some ⟨(-88097), (-109058), (-201), 0⟩)⟩ .empty) ⟨74, 622941, (some ⟨(-87878), (-108890), 0, 0⟩)⟩ (.node (.node .empty ⟨75, 623544, (some ⟨(-87324), (-108750), 0, 0⟩)⟩ .empty) ⟨76, 624139, (some ⟨(-86780), (-108622), 0, 0⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨71, 621077, (some ⟨(-89237), (-109398), (-220), 0⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨71, 621077, (some ⟨(-89237), (-109398), (-220), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨78, 625256, (some ⟨(-86692), (-114634), 0, 4645⟩)⟩ .empty) ⟨79, 625777, (some ⟨(-86416), (-115744), 0, 5536⟩)⟩ .empty) ⟨81, 626740, (some ⟨(-87270), (-124665), 0, 12400⟩)⟩ (.node (.node .empty ⟨83, 627520, (some ⟨(-88405), (-133510), 0, 19146⟩)⟩ .empty) ⟨85, 628076, (some ⟨(-88666), (-138477), 0, 22715⟩)⟩ .empty))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨92, 630567, (some ⟨(-90682), (-159666), 0, 37438⟩)⟩ .empty) ⟨96, 632310, (some ⟨(-90415), (-166892), 0, 41588⟩)⟩ .empty) ⟨100, 633843, (some ⟨(-89561), (-173183), (-133), 44792⟩)⟩ (.node .empty ⟨104, 635606, (some ⟨(-83296), (-176697), (-3631), 47079⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨88, 629174, (some ⟨(-90174), (-150003), 0, 31075⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨88, 629174, (some ⟨(-90174), (-150003), 0, 31075⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨77, 624715, (some ⟨(-86571), (-110799), 0, 1702⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨77, 624715, (some ⟨(-86571), (-110799), 0, 1702⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨112, 639783, (some ⟨(-72428), (-188830), (-9655), 54448⟩)⟩ .empty) ⟨115, 641470, (some ⟨(-68137), (-192254), (-11762), 56279⟩)⟩ .empty) ⟨118, 643246, (some ⟨(-63319), (-196005), (-14308), 58589⟩)⟩ (.node (.node .empty ⟨121, 645104, (some ⟨(-58351), (-199949), (-16939), 61068⟩)⟩ .empty) ⟨124, 647036, (some ⟨(-53309), (-201718), (-19198), 61923⟩)⟩ .empty))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨128, 649761, (some ⟨(-46224), (-205337), (-22672), 64235⟩)⟩ .empty) ⟨130, 651157, (some ⟨(-42735), (-206032), (-24145), 64562⟩)⟩ .empty) ⟨132, 652577, (some ⟨(-38802), (-207120), (-26092), 65507⟩)⟩ (.node .empty ⟨134, 654032, (some ⟨(-35303), (-207796), (-27539), 65868⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨126, 648396, (some ⟨(-50147), (-204245), (-20715), 63357⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨126, 648396, (some ⟨(-50147), (-204245), (-20715), 63357⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrrl : Staircase := (.node (.node (.node .empty ⟨138, 656987, (some ⟨(-28143), (-206464), (-30167), 65008⟩)⟩ .empty) ⟨139, 657746, (some ⟨(-26425), (-206786), (-30850), 65205⟩)⟩ .empty) ⟨140, 658512, (some ⟨(-24709), (-207104), (-31529), 65404⟩)⟩ (.node (.node .empty ⟨141, 659288, (some ⟨(-22995), (-207418), (-32203), 65603⟩)⟩ .empty) ⟨142, 660059, (some ⟨(-20666), (-205333), (-33164), 64775⟩)⟩ .empty))
private theorem g2rrlrrl_ok : g2rrlrrl.pass checker2 = true := by decide +kernel
def g2rrlrrr : Staircase := (.node (.node (.node .empty ⟨144, 661623, (some ⟨(-17277), (-205931), (-34477), 65190⟩)⟩ .empty) ⟨145, 662410, (some ⟨(-15528), (-203488), (-34830), 63760⟩)⟩ .empty) ⟨146, 663202, (some ⟨(-13817), (-200838), (-35132), 62219⟩)⟩ (.node .empty ⟨147, 663997, (some ⟨(-11668), (-201475), (-36314), 63071⟩)⟩ .empty))
private theorem g2rrlrrr_ok : g2rrlrrr.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := .node g2rrlrrl ⟨143, 660834, (some ⟨(-18970), (-205634), (-33822), 64982⟩)⟩ g2rrlrrr
private theorem g2rrlrr_point : checker2 ⟨143, 660834, (some ⟨(-18970), (-205634), (-33822), 64982⟩)⟩ = true := by decide +kernel
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrr_point,g2rrlrrl_ok⟩,g2rrlrrr_ok⟩
def g2rrlr : Staircase := .node g2rrlrl ⟨136, 655516, (some ⟨(-31816), (-208479), (-28965), 66250⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨136, 655516, (some ⟨(-31816), (-208479), (-28965), 66250⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨108, 637623, (some ⟨(-78214), (-182479), (-6371), 50456⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨108, 637623, (some ⟨(-78214), (-182479), (-6371), 50456⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨149, 665586, (some ⟨(-8420), (-196718), (-36871), 60354⟩)⟩ .empty) ⟨150, 666377, (some ⟨(-6857), (-194184), (-37091), 58918⟩)⟩ .empty) ⟨151, 667165, (some ⟨(-5303), (-192982), (-37470), 58277⟩)⟩ (.node (.node .empty ⟨152, 667982, (some ⟨(-3754), (-192300), (-37910), 57947⟩)⟩ .empty) ⟨153, 668777, (some ⟨(-2219), (-191628), (-38341), 57628⟩)⟩ .empty))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨155, 670379, (some ⟨673, (-187323), (-38730), 55265⟩)⟩ .empty) ⟨156, 671168, (some ⟨2040, (-184660), (-38815), 53796⟩)⟩ .empty) ⟨157, 671974, (some ⟨3208, (-179414), (-38462), 50830⟩)⟩ (.node .empty ⟨158, 672676, (some ⟨4396, (-175618), (-38302), 48720⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨154, 669571, (some ⟨(-746), (-189720), (-38582), 56587⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨154, 669571, (some ⟨(-746), (-189720), (-38582), 56587⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlrl : Staircase := (.node (.node (.node .empty ⟨160, 674160, (some ⟨7088, (-173934), (-38912), 47944⟩)⟩ .empty) ⟨161, 674751, (some ⟨7990, (-168020), (-38322), 44631⟩)⟩ .empty) ⟨162, 675503, (some ⟨9169, (-161546), (-38042), 41412⟩)⟩ (.node (.node .empty ⟨163, 676251, (some ⟨10411, (-160951), (-38330), 41181⟩)⟩ .empty) ⟨164, 676988, (some ⟨10919, (-153234), (-37279), 36850⟩)⟩ .empty))
private theorem g2rrrlrl_ok : g2rrrlrl.pass checker2 = true := by decide +kernel
def g2rrrlrr : Staircase := (.node (.node (.node .empty ⟨166, 678437, (some ⟨12255, (-142996), (-36041), 31209⟩)⟩ .empty) ⟨167, 679115, (some ⟨11660, (-128059), (-33435), 22779⟩)⟩ .empty) ⟨168, 679774, (some ⟨12631, (-127381), (-33591), 22513⟩)⟩ (.node .empty ⟨169, 680419, (some ⟨12570, (-118561), (-32102), 17601⟩)⟩ .empty))
private theorem g2rrrlrr_ok : g2rrrlrr.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := .node g2rrrlrl ⟨165, 677713, (some ⟨12040, (-152175), (-37445), 36358⟩)⟩ g2rrrlrr
private theorem g2rrrlr_point : checker2 ⟨165, 677713, (some ⟨12040, (-152175), (-37445), 36358⟩)⟩ = true := by decide +kernel
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrlr_point,g2rrrlrl_ok⟩,g2rrrlrr_ok⟩
def g2rrrl : Staircase := .node g2rrrll ⟨159, 673429, (some ⟨5765, (-174998), (-38648), 48459⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨159, 673429, (some ⟨5765, (-174998), (-38648), 48459⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨171, 681641, (some ⟨12642, (-104377), (-29706), 9766⟩)⟩ .empty) ⟨172, 682233, (some ⟨13266, (-102475), (-29534), 8807⟩)⟩ .empty) ⟨173, 682808, (some ⟨14049, (-101910), (-29630), 8610⟩)⟩ (.node (.node .empty ⟨174, 683384, (some ⟨14823, (-101351), (-29724), 8416⟩)⟩ .empty) ⟨175, 683957, (some ⟨15899, (-101066), (-30183), 8657⟩)⟩ .empty))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨177, 685091, (some ⟨17406, (-99973), (-30359), 8283⟩)⟩ .empty) ⟨178, 685655, (some ⟨18146, (-99435), (-30444), 8101⟩)⟩ .empty) ⟨179, 686174, (some ⟨17012, (-86664), (-27844), 964⟩)⟩ (.node .empty ⟨180, 686695, (some ⟨17764, (-86820), (-28044), 1174⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨176, 684527, (some ⟨16657, (-100517), (-30272), 8469⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨176, 684527, (some ⟨16657, (-100517), (-30272), 8469⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrrl : Staircase := (.node (.node (.node .empty ⟨184, 688780, (some ⟨20784, (-87476), (-28859), 2036⟩)⟩ .empty) ⟨186, 689822, (some ⟨22301, (-87824), (-29273), 2476⟩)⟩ .empty) ⟨188, 690865, (some ⟨24097, (-88300), (-30021), 3266⟩)⟩ (.node (.node .empty ⟨190, 691909, (some ⟨25630, (-88674), (-30450), 3726⟩)⟩ .empty) ⟨192, 692954, (some ⟨27170, (-89061), (-30884), 4192⟩)⟩ .empty))
private theorem g2rrrrrl_ok : g2rrrrrl.pass checker2 = true := by decide +kernel
def g2rrrrrr : Staircase := (.node (.node (.node .empty ⟨196, 695049, (some ⟨30558, (-89994), (-32121), 5514⟩)⟩ .empty) ⟨198, 696041, (some ⟨27742, (-78457), (-28472), 1⟩)⟩ .empty) ⟨201, 697367, (some ⟨29272, (-76232), (-28874), 0⟩)⟩ (.node .empty ⟨205, 699022, (some ⟨31038, (-72765), (-29489), 0⟩)⟩ .empty))
private theorem g2rrrrrr_ok : g2rrrrrr.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := .node g2rrrrrl ⟨194, 694001, (some ⟨28999, (-89578), (-31670), 5026⟩)⟩ g2rrrrrr
private theorem g2rrrrr_point : checker2 ⟨194, 694001, (some ⟨28999, (-89578), (-31670), 5026⟩)⟩ = true := by decide +kernel
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrr_point,g2rrrrrl_ok⟩,g2rrrrrr_ok⟩
def g2rrrr : Staircase := .node g2rrrrl ⟨182, 687737, (some ⟨19271, (-87142), (-28449), 1602⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨182, 687737, (some ⟨19271, (-87142), (-28449), 1602⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨170, 681052, (some ⟨13377, (-117185), (-32085), 16939⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨170, 681052, (some ⟨13377, (-117185), (-32085), 16939⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨148, 664787, (some ⟨(-10025), (-199107), (-36606), 61714⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨148, 664787, (some ⟨(-10025), (-199107), (-36606), 61714⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨65, 616757, (some ⟨(-75945), (-94229), (-9776), (-13906)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨65, 616757, (some ⟨(-75945), (-94229), (-9776), (-13906)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-30), 422504, (some ⟨(-155754), (-460581), (-89464), 243548⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-30), 422504, (some ⟨(-155754), (-460581), (-89464), 243548⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 10 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-563), (-143228), (some ⟨4493, (-14620), (-4938), (-29586)⟩)⟩ .empty) ⟨(-470), (-142112), (some ⟨3834, (-12555), (-5117), (-30313)⟩)⟩ (.node .empty ⟨(-428), (-141350), (some ⟨3345, (-12958), (-6117), (-29042)⟩)⟩ .empty)) ⟨(-409), (-140181), (some ⟨3969, (-16552), (-7905), (-25586)⟩)⟩ (.node (.node .empty ⟨(-401), (-139607), (some ⟨4374, (-18893), (-8864), (-23540)⟩)⟩ .empty) ⟨(-397), (-139266), (some ⟨4355, (-18705), (-9437), (-23057)⟩)⟩ (.node .empty ⟨(-394), (-138937), (some ⟨4180, (-17735), (-9900), (-23043)⟩)⟩ .empty)))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-390), (-138438), (some ⟨4027, (-17167), (-10527), (-22670)⟩)⟩ .empty) ⟨(-388), (-138198), (some ⟨4112, (-17905), (-10841), (-22005)⟩)⟩ (.node .empty ⟨(-385), (-137781), (some ⟨4148, (-18516), (-11342), (-21208)⟩)⟩ .empty)) ⟨(-382), (-137314), (some ⟨4056, (-18446), (-11875), (-20693)⟩)⟩ (.node (.node .empty ⟨(-379), (-136706), (some ⟨4348, (-20542), (-12435), (-19146)⟩)⟩ .empty) ⟨(-376), (-136134), (some ⟨4372, (-21156), (-13037), (-18244)⟩)⟩ (.node .empty ⟨(-372), (-135241), (some ⟨4295, (-21427), (-13892), (-17241)⟩)⟩ .empty)))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-392), (-138697), (some ⟨4190, (-17923), (-10203), (-22648)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-392), (-138697), (some ⟨4190, (-17923), (-10203), (-22648)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-360), (-132064), (some ⟨4513, (-25072), (-16947), (-12417)⟩)⟩ .empty) ⟨(-352), (-129580), (some ⟨3359, (-21815), (-19243), (-11561)⟩)⟩ (.node .empty ⟨(-343), (-125925), (some ⟨2414, (-22197), (-22310), (-8132)⟩)⟩ .empty)) ⟨(-333), (-120706), (some ⟨1506, (-24633), (-26582), (-2490)⟩)⟩ (.node (.node .empty ⟨(-323), (-114654), (some ⟨(-1028), (-19518), (-31480), 0⟩)⟩ .empty) ⟨(-312), (-105885), (some ⟨(-7094), (-7727), (-36806), 521⟩)⟩ (.node .empty ⟨(-302), (-94999), (some ⟨(-12224), (-2075), (-43493), 5302⟩)⟩ .empty)))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-285), (-70909), (some ⟨(-24499), 8583, (-58700), 17730⟩)⟩ .empty) ⟨(-278), (-58239), (some ⟨(-29362), 10362, (-68367), 27397⟩)⟩ (.node .empty ⟨(-273), (-47462), (some ⟨(-33978), 12500, (-76088), 35118⟩)⟩ .empty)) ⟨(-269), (-37481), (some ⟨(-37876), 14151, (-83299), 42329⟩)⟩ (.node (.node .empty ⟨(-266), (-29384), (some ⟨(-41623), 16162, (-88810), 47840⟩)⟩ .empty) ⟨(-263), (-20688), (some ⟨(-45496), 18154, (-94958), 53988⟩)⟩ (.node .empty ⟨(-261), (-14517), (some ⟨(-48402), 19769, (-99220), 58250⟩)⟩ .empty)))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-293), (-83433), (some ⟨(-19155), 5964, (-50130), 9333⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-293), (-83433), (some ⟨(-19155), 5964, (-50130), 9333⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-367), (-134086), (some ⟨4531, (-23646), (-15082), (-14993)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-367), (-134086), (some ⟨4531, (-23646), (-15082), (-14993)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-257), (-8290), (some ⟨(-103664), 42850, (-40970), 0⟩)⟩ .empty) ⟨(-255), (-3929), (some ⟨(-107602), 43760, (-40970), 0⟩)⟩ (.node .empty ⟨(-253), 1, (some ⟨(-120430), 48860, (-27691), (-13279)⟩)⟩ .empty)) ⟨(-252), 1958, (some ⟨(-122620), 49665, (-27193), (-13777)⟩)⟩ (.node (.node .empty ⟨(-251), 3905, (some ⟨(-125015), 50718, (-26503), (-14467)⟩)⟩ .empty) ⟨(-250), 5890, (some ⟨(-126958), 51134, (-26218), (-14752)⟩)⟩ (.node .empty ⟨(-249), 7637, (some ⟨(-133971), 55134, (-19302), (-21668)⟩)⟩ .empty)))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-247), 11430, (some ⟨(-137999), 56006, (-18274), (-22696)⟩)⟩ .empty) ⟨(-246), 13360, (some ⟨(-139846), 56665, (-18189), (-22781)⟩)⟩ (.node .empty ⟨(-245), 15295, (some ⟨(-142210), 57961, (-17614), (-23356)⟩)⟩ .empty)) ⟨(-243), 18772, (some ⟨(-153518), 61673, (-5402), (-35568)⟩)⟩ (.node (.node .empty ⟨(-241), 22227, (some ⟨(-157568), 63804, (-4630), (-36340)⟩)⟩ .empty) ⟨(-239), 25789, (some ⟨(-160452), 64008, (-4722), (-36248)⟩)⟩ (.node .empty ⟨(-237), 29491, (some ⟨(-164152), 65403, (-4227), (-36743)⟩)⟩ .empty)))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-248), 9528, (some ⟨(-136071), 55535, (-18623), (-22347)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-248), 9528, (some ⟨(-136071), 55535, (-18623), (-22347)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-233), 36927, (some ⟨(-171560), 67917, (-3251), (-37719)⟩)⟩ .empty) ⟨(-231), 40663, (some ⟨(-175554), 69441, (-2546), (-38424)⟩)⟩ (.node .empty ⟨(-229), 44438, (some ⟨(-179100), 70262, (-2187), (-38783)⟩)⟩ .empty)) ⟨(-227), 48221, (some ⟨(-183570), 72245, (-1091), (-39879)⟩)⟩ (.node (.node .empty ⟨(-225), 52091, (some ⟨(-187995), 74064, 0, (-40970)⟩)⟩ .empty) ⟨(-223), 56039, (some ⟨(-191081), 74064, 0, (-40970)⟩)⟩ (.node .empty ⟨(-221), 60052, (some ⟨(-194167), 74064, 0, (-40970)⟩)⟩ .empty)))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-218), 66192, (some ⟨(-198796), 74064, 0, (-40970)⟩)⟩ .empty) ⟨(-217), 68271, (some ⟨(-200339), 74064, 0, (-40970)⟩)⟩ (.node .empty ⟨(-216), 70366, (some ⟨(-201882), 74064, 0, (-40970)⟩)⟩ .empty)) ⟨(-215), 72477, (some ⟨(-203425), 74064, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-214), 74604, (some ⟨(-204968), 74064, 0, (-40970)⟩)⟩ .empty) ⟨(-213), 76747, (some ⟨(-206511), 74064, 0, (-40970)⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-219), 64130, (some ⟨(-197253), 74064, 0, (-40970)⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-219), 64130, (some ⟨(-197253), 74064, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-235), 33212, (some ⟨(-168114), 67082, (-3543), (-37427)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-235), 33212, (some ⟨(-168114), 67082, (-3543), (-37427)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-259), (-12630), (some ⟨(-99760), 42137, (-40970), 0⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-259), (-12630), (some ⟨(-99760), 42137, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-211), 81082, (some ⟨(-209597), 74064, 0, (-40970)⟩)⟩ .empty) ⟨(-210), 83273, (some ⟨(-211140), 74064, 0, (-40970)⟩)⟩ (.node .empty ⟨(-209), 85481, (some ⟨(-212683), 74064, 0, (-40970)⟩)⟩ .empty)) ⟨(-208), 87704, (some ⟨(-214226), 74064, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-207), 89944, (some ⟨(-215769), 74064, 0, (-40970)⟩)⟩ .empty) ⟨(-206), 92199, (some ⟨(-217312), 74064, 0, (-40970)⟩)⟩ (.node .empty ⟨(-205), 94471, (some ⟨(-218855), 74064, 0, (-40970)⟩)⟩ .empty)))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-203), 99081, (some ⟨(-222082), 73613, 0, (-40589)⟩)⟩ .empty) ⟨(-202), 101331, (some ⟨(-222166), 59784, 3354, (-37616)⟩)⟩ (.node .empty ⟨(-201), 103285, (some ⟨(-218720), 19240, 12476, (-28494)⟩)⟩ .empty)) ⟨(-200), 104889, (some ⟨(-217418), (-1879), 17189, (-23624)⟩)⟩ (.node (.node .empty ⟨(-199), 106396, (some ⟨(-214410), (-23360), 19217, (-16439)⟩)⟩ .empty) ⟨(-198), 107842, (some ⟨(-209681), (-50635), 19004, (-4257)⟩)⟩ (.node .empty ⟨(-197), 109035, (some ⟨(-209679), (-54318), 18969, (-2613)⟩)⟩ .empty)))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-204), 96759, (some ⟨(-220398), 74064, 0, (-40970)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-204), 96759, (some ⟨(-220398), 74064, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-195), 111371, (some ⟨(-210721), (-58631), 19108, (-561)⟩)⟩ .empty) ⟨(-194), 112528, (some ⟨(-211252), (-59784), 19108, (-35)⟩)⟩ (.node .empty ⟨(-193), 113681, (some ⟨(-211146), (-60298), 18793, 0⟩)⟩ .empty)) ⟨(-192), 114836, (some ⟨(-210979), (-60762), 18451, 0⟩)⟩ (.node (.node .empty ⟨(-191), 115995, (some ⟨(-210794), (-61221), 18104, 0⟩)⟩ .empty) ⟨(-190), 117162, (some ⟨(-210590), (-61675), 17752, 0⟩)⟩ (.node .empty ⟨(-188), 119509, (some ⟨(-209815), (-62698), 16918, 0⟩)⟩ .empty)))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-184), 124462, (some ⟨(-203106), (-91217), 14601, 13229⟩)⟩ .empty) ⟨(-180), 127755, (some ⟨(-184620), (-152882), 7939, 44087⟩)⟩ (.node .empty ⟨(-175), 132395, (some ⟨(-172527), (-185109), 760, 62638⟩)⟩ .empty)) ⟨(-170), 135780, (some ⟨(-176389), (-193312), 0, 70144⟩)⟩ (.node (.node .empty ⟨(-165), 139297, (some ⟨(-181898), (-197728), 0, 75572⟩)⟩ .empty) ⟨(-160), 144068, (some ⟨(-183894), (-204813), (-2025), 82570⟩)⟩ (.node .empty ⟨(-155), 149695, (some ⟨(-180033), (-209715), (-7466), 88008⟩)⟩ .empty)))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-186), 122104, (some ⟨(-208396), (-70005), 16197, 3227⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-186), 122104, (some ⟨(-208396), (-70005), 16197, 3227⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-196), 110230, (some ⟨(-210318), (-57640), 19175, (-966)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-196), 110230, (some ⟨(-210318), (-57640), 19175, (-966)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-143), 164167, (some ⟨(-174862), (-214224), (-19345), 97493⟩)⟩ .empty) ⟨(-137), 173345, (some ⟨(-173100), (-216641), (-25483), 102797⟩)⟩ (.node .empty ⟨(-131), 183654, (some ⟨(-168888), (-216150), (-33245), 106444⟩)⟩ .empty)) ⟨(-126), 194029, (some ⟨(-167937), (-219914), (-38291), 111470⟩)⟩ (.node (.node .empty ⟨(-121), 204950, (some ⟨(-166867), (-221265), (-42912), 114218⟩)⟩ .empty) ⟨(-116), 216629, (some ⟨(-166357), (-223468), (-47086), 117125⟩)⟩ (.node .empty ⟨(-111), 228868, (some ⟨(-166994), (-221329), (-49253), 115593⟩)⟩ .empty)))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-103), 249308, (some ⟨(-167497), (-212453), (-51328), 108442⟩)⟩ .empty) ⟨(-99), 259836, (some ⟨(-166111), (-202908), (-52405), 101812⟩)⟩ (.node .empty ⟨(-96), 267693, (some ⟨(-167805), (-193282), (-50014), 93268⟩)⟩ .empty)) ⟨(-93), 275669, (some ⟨(-170020), (-184030), (-46919), 84560⟩)⟩ (.node (.node .empty ⟨(-90), 283511, (some ⟨(-169514), (-178740), (-46797), 80441⟩)⟩ .empty) ⟨(-87), 291319, (some ⟨(-173259), (-169375), (-41526), 70180⟩)⟩ (.node .empty ⟨(-84), 298960, (some ⟨(-173419), (-164371), (-40170), 65393⟩)⟩ .empty)))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-107), 239077, (some ⟨(-166755), (-222526), (-51888), 116786⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-107), 239077, (some ⟨(-166755), (-222526), (-51888), 116786⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-79), 311288, (some ⟨(-181961), (-148577), (-27781), 45577⟩)⟩ .empty) ⟨(-77), 316051, (some ⟨(-181289), (-146815), (-27205), 43494⟩)⟩ (.node .empty ⟨(-75), 320746, (some ⟨(-181470), (-144350), (-25565), 40210⟩)⟩ .empty)) ⟨(-73), 325445, (some ⟨(-179782), (-143748), (-25999), 39554⟩)⟩ (.node (.node .empty ⟨(-71), 330035, (some ⟨(-180160), (-141321), (-23910), 35936⟩)⟩ .empty) ⟨(-69), 334464, (some ⟨(-183261), (-136609), (-18470), 28432⟩)⟩ (.node .empty ⟨(-66), 340850, (some ⟨(-182015), (-134996), (-16785), 25146⟩)⟩ .empty)))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-60), 353647, (some ⟨(-176824), (-134335), (-16186), 22183⟩)⟩ .empty) ⟨(-57), 359839, (some ⟨(-173818), (-128238), (-15886), 18500⟩)⟩ (.node .empty ⟨(-54), 365962, (some ⟨(-173376), (-111963), (-12342), 8301⟩)⟩ .empty)) ⟨(-51), 371891, (some ⟨(-172372), (-96956), (-9895), 0⟩)⟩ (.node (.node .empty ⟨(-48), 377651, (some ⟨(-169173), (-96836), (-10646), 0⟩)⟩ .empty) ⟨(-46), 381354, (some ⟨(-167308), (-97776), (-10765), 0⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-63), 347376, (some ⟨(-180106), (-134068), (-15713), 22718⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-63), 347376, (some ⟨(-180106), (-134068), (-15713), 22718⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-81), 306442, (some ⟨(-176648), (-156567), (-35147), 56308⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-81), 306442, (some ⟨(-176648), (-156567), (-35147), 56308⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-149), 156719, (some ⟨(-176675), (-212816), (-13696), 93205⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-149), 156719, (some ⟨(-176675), (-212816), (-13696), 93205⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-212), 78906, (some ⟨(-208054), 74064, 0, (-40970)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-212), 78906, (some ⟨(-208054), 74064, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-42), 388613, (some ⟨(-163074), (-98068), (-11552), 0⟩)⟩ .empty) ⟨(-40), 392026, (some ⟨(-161061), (-98892), (-11702), 0⟩)⟩ (.node .empty ⟨(-38), 395429, (some ⟨(-158915), (-99148), (-12040), 0⟩)⟩ .empty)) ⟨(-36), 398974, (some ⟨(-156687), (-98873), (-12543), 0⟩)⟩ (.node (.node .empty ⟨(-34), 402549, (some ⟨(-154464), (-98494), (-13064), 0⟩)⟩ .empty) ⟨(-33), 404306, (some ⟨(-156250), (-89945), (-10465), (-5211)⟩)⟩ (.node .empty ⟨(-32), 406113, (some ⟨(-161023), (-72885), (-5162), (-15350)⟩)⟩ .empty)))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-30), 409250, (some ⟨(-164425), (-60589), 0, (-23949)⟩)⟩ .empty) ⟨(-29), 410900, (some ⟨(-163725), (-60057), 0, (-24209)⟩)⟩ (.node .empty ⟨(-28), 412520, (some ⟨(-163028), (-59550), 0, (-24459)⟩)⟩ .empty)) ⟨(-27), 414113, (some ⟨(-162336), (-59068), 0, (-24699)⟩)⟩ (.node (.node .empty ⟨(-26), 415679, (some ⟨(-161648), (-58608), 0, (-24930)⟩)⟩ .empty) ⟨(-25), 417223, (some ⟨(-160964), (-58171), 0, (-25152)⟩)⟩ (.node .empty ⟨(-24), 418759, (some ⟨(-160255), (-57883), 0, (-25333)⟩)⟩ .empty)))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-31), 407525, (some ⟨(-161708), (-70904), (-3245), (-17875)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-31), 407525, (some ⟨(-161708), (-70904), (-3245), (-17875)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-22), 421811, (some ⟨(-158753), (-57745), 0, (-25577)⟩)⟩ .empty) ⟨(-21), 423332, (some ⟨(-158076), (-57349), 0, (-25779)⟩)⟩ (.node .empty ⟨(-20), 424847, (some ⟨(-157239), (-57631), 0, (-25809)⟩)⟩ .empty)) ⟨(-19), 426362, (some ⟨(-156561), (-57259), 0, (-26002)⟩)⟩ (.node (.node .empty ⟨(-18), 427869, (some ⟨(-155715), (-57541), 0, (-26031)⟩)⟩ .empty) ⟨(-17), 429373, (some ⟨(-155035), (-57192), 0, (-26214)⟩)⟩ (.node .empty ⟨(-16), 430865, (some ⟨(-154218), (-57337), 0, (-26275)⟩)⟩ .empty)))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-14), 433857, (some ⟨(-152673), (-57293), 0, (-26476)⟩)⟩ .empty) ⟨(-13), 435350, (some ⟨(-151867), (-57369), 0, (-26552)⟩)⟩ (.node .empty ⟨(-12), 436804, (some ⟨(-151182), (-57067), 0, (-26716)⟩)⟩ .empty)) ⟨(-11), 438274, (some ⟨(-150305), (-57347), 0, (-26742)⟩)⟩ (.node (.node .empty ⟨(-10), 439694, (some ⟨(-149615), (-57063), 0, (-26899)⟩)⟩ .empty) ⟨(-9), 441106, (some ⟨(-148799), (-57146), 0, (-26969)⟩)⟩ (.node .empty ⟨(-8), 442518, (some ⟨(-148005), (-57162), 0, (-27054)⟩)⟩ .empty)))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-15), 432384, (some ⟨(-153537), (-57009), 0, (-26450)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-15), 432384, (some ⟨(-153537), (-57009), 0, (-26450)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-23), 420338, (some ⟨(-159580), (-57463), 0, (-25545)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-23), 420338, (some ⟨(-159580), (-57463), 0, (-25545)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-6), 445327, (some ⟨(-145994), (-58281), 0, (-26973)⟩)⟩ .empty) ⟨(-5), 446713, (some ⟨(-145283), (-58031), 0, (-27118)⟩)⟩ (.node .empty ⟨(-4), 448041, (some ⟨(-142411), (-63141), 0, (-26044)⟩)⟩ .empty)) ⟨(-3), 449333, (some ⟨(-141808), (-62466), 0, (-26291)⟩)⟩ (.node (.node .empty ⟨(-2), 450705, (some ⟨(-141210), (-61820), 0, (-26528)⟩)⟩ .empty) ⟨(-1), 452064, (some ⟨(-140617), (-61201), 0, (-26756)⟩)⟩ (.node .empty ⟨0, 453301, (some ⟨(-139718), (-63749), 0, (-25299)⟩)⟩ .empty)))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨2, 455910, (some ⟨(-137272), (-79259), 0, (-16546)⟩)⟩ .empty) ⟨3, 457245, (some ⟨(-136564), (-81857), 0, (-14918)⟩)⟩ (.node .empty ⟨4, 458461, (some ⟨(-135957), (-83401), 0, (-13869)⟩)⟩ .empty)) ⟨5, 459592, (some ⟨(-135422), (-83996), 0, (-13355)⟩)⟩ (.node (.node .empty ⟨6, 460718, (some ⟨(-138007), (-88965), 1501, (-9639)⟩)⟩ .empty) ⟨7, 461745, (some ⟨(-142938), (-96032), 4083, (-4214)⟩)⟩ (.node .empty ⟨8, 462706, (some ⟨(-142696), (-97341), 4134, (-3269)⟩)⟩ .empty)))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨1, 454597, (some ⟨(-138090), (-75656), 0, (-18706)⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨1, 454597, (some ⟨(-138090), (-75656), 0, (-18706)⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨10, 464656, (some ⟨(-140396), (-102824), 3338, 0⟩)⟩ .empty) ⟨11, 465569, (some ⟨(-139074), (-102842), 2843, 0⟩)⟩ (.node .empty ⟨12, 466469, (some ⟨(-138281), (-102688), 2601, 0⟩)⟩ .empty)) ⟨14, 468223, (some ⟨(-138655), (-101840), 3049, 0⟩)⟩ (.node (.node .empty ⟨16, 470017, (some ⟨(-136362), (-101751), 2202, 0⟩)⟩ .empty) ⟨18, 471787, (some ⟨(-134758), (-101466), 1673, 0⟩)⟩ (.node .empty ⟨20, 473556, (some ⟨(-134910), (-104736), 1829, 2453⟩)⟩ .empty)))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨25, 477385, (some ⟨(-147533), (-133767), 6515, 23234⟩)⟩ .empty) ⟨29, 479897, (some ⟨(-146492), (-146744), 4673, 32545⟩)⟩ (.node .empty ⟨33, 483043, (some ⟨(-137804), (-152391), (-1175), 37219⟩)⟩ .empty)) ⟨36, 486043, (some ⟨(-133925), (-157068), (-3649), 40132⟩)⟩ (.node (.node .empty ⟨39, 489103, (some ⟨(-129052), (-159976), (-6591), 42097⟩)⟩ .empty) ⟨42, 492567, (some ⟨(-124202), (-162014), (-9326), 43413⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨22, 475194, (some ⟨(-143303), (-120455), 5249, 13740⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨22, 475194, (some ⟨(-143303), (-120455), 5249, 13740⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨9, 463670, (some ⟨(-142342), (-99451), 4127, (-1867)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨9, 463670, (some ⟨(-142342), (-99451), 4127, (-1867)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-7), 443923, (some ⟨(-147313), (-56901), 0, (-27202)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-7), 443923, (some ⟨(-147313), (-56901), 0, (-27202)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨48, 499686, (some ⟨(-115580), (-172837), (-14934), 50552⟩)⟩ .empty) ⟨50, 501988, (some ⟨(-112546), (-173868), (-16484), 51122⟩)⟩ (.node .empty ⟨52, 504258, (some ⟨(-109370), (-174999), (-18175), 51890⟩)⟩ .empty)) ⟨54, 506847, (some ⟨(-106848), (-178976), (-19696), 54234⟩)⟩ (.node (.node .empty ⟨56, 509444, (some ⟨(-103885), (-179868), (-21118), 54699⟩)⟩ .empty) ⟨58, 512073, (some ⟨(-100901), (-180759), (-22547), 55200⟩)⟩ (.node .empty ⟨60, 514727, (some ⟨(-97252), (-182166), (-24693), 56572⟩)⟩ .empty)))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨63, 518706, (some ⟨(-92714), (-180138), (-26379), 55251⟩)⟩ .empty) ⟨64, 520064, (some ⟨(-91320), (-179889), (-26884), 55027⟩)⟩ (.node .empty ⟨65, 521406, (some ⟨(-89840), (-176815), (-27087), 53084⟩)⟩ .empty)) ⟨66, 522775, (some ⟨(-88593), (-177052), (-27513), 53084⟩)⟩ (.node (.node .empty ⟨67, 524147, (some ⟨(-87317), (-177309), (-27966), 53121⟩)⟩ .empty) ⟨68, 525510, (some ⟨(-85917), (-174218), (-28104), 51199⟩)⟩ (.node .empty ⟨69, 526934, (some ⟨(-84598), (-170278), (-28065), 48742⟩)⟩ .empty)))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨62, 517349, (some ⟨(-94230), (-179694), (-25649), 54934⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨62, 517349, (some ⟨(-94230), (-179694), (-25649), 54934⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨71, 529728, (some ⟨(-82383), (-166899), (-28153), 46315⟩)⟩ .empty) ⟨72, 531086, (some ⟨(-81166), (-162004), (-27934), 43353⟩)⟩ (.node .empty ⟨73, 532511, (some ⟨(-80178), (-157530), (-27552), 40509⟩)⟩ .empty)) ⟨74, 533866, (some ⟨(-79276), (-152641), (-27054), 37415⟩)⟩ (.node (.node .empty ⟨75, 535314, (some ⟨(-78253), (-145065), (-26415), 32992⟩)⟩ .empty) ⟨76, 536648, (some ⟨(-78246), (-141292), (-25150), 29868⟩)⟩ (.node .empty ⟨77, 537950, (some ⟨(-76353), (-141633), (-26314), 30720⟩)⟩ .empty)))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨79, 540489, (some ⟨(-75036), (-134674), (-25221), 26055⟩)⟩ .empty) ⟨80, 541754, (some ⟨(-74150), (-134049), (-25215), 25505⟩)⟩ (.node .empty ⟨81, 542989, (some ⟨(-74033), (-132685), (-24286), 23836⟩)⟩ .empty)) ⟨82, 544177, (some ⟨(-73001), (-128621), (-24093), 21608⟩)⟩ (.node (.node .empty ⟨83, 545386, (some ⟨(-72245), (-127929), (-23932), 20925⟩)⟩ .empty) ⟨84, 546483, (some ⟨(-71345), (-123540), (-23595), 18479⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨78, 539251, (some ⟨(-75798), (-136867), (-25518), 27572⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨78, 539251, (some ⟨(-75798), (-136867), (-25518), 27572⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨70, 528303, (some ⟨(-83433), (-170465), (-28400), 48692⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨70, 528303, (some ⟨(-83433), (-170465), (-28400), 48692⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨86, 548756, (some ⟨(-69574), (-118444), (-23284), 15574⟩)⟩ .empty) ⟨87, 549965, (some ⟨(-68629), (-118022), (-23401), 15297⟩)⟩ (.node .empty ⟨88, 551202, (some ⟨(-67940), (-113108), (-22867), 12547⟩)⟩ .empty)) ⟨89, 552433, (some ⟨(-67975), (-111808), (-21843), 10923⟩)⟩ (.node (.node .empty ⟨90, 553630, (some ⟨(-67415), (-105549), (-21083), 7452⟩)⟩ .empty) ⟨91, 554801, (some ⟨(-66822), (-100679), (-20499), 4747⟩)⟩ (.node .empty ⟨92, 555944, (some ⟨(-66053), (-98121), (-20316), 3381⟩)⟩ .empty)))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨94, 558201, (some ⟨(-64743), (-91860), (-19683), 0⟩)⟩ .empty) ⟨95, 559318, (some ⟨(-63829), (-91662), (-19898), 0⟩)⟩ (.node .empty ⟨96, 560433, (some ⟨(-62632), (-90825), (-20400), 0⟩)⟩ .empty)) ⟨97, 561544, (some ⟨(-61735), (-90619), (-20608), 0⟩)⟩ (.node (.node .empty ⟨98, 562652, (some ⟨(-60830), (-90374), (-20831), 0⟩)⟩ .empty) ⟨99, 563757, (some ⟨(-59964), (-90206), (-21017), 0⟩)⟩ (.node .empty ⟨100, 564859, (some ⟨(-58823), (-89330), (-21507), 0⟩)⟩ .empty)))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨93, 557075, (some ⟨(-65404), (-94562), (-19952), 1464⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨93, 557075, (some ⟨(-65404), (-94562), (-19952), 1464⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨103, 568146, (some ⟨(-55995), (-87957), (-22396), 0⟩)⟩ .empty) ⟨105, 570320, (some ⟨(-54312), (-87478), (-22785), 0⟩)⟩ (.node .empty ⟨107, 572481, (some ⟨(-52443), (-86277), (-23455), 0⟩)⟩ .empty)) ⟨109, 574660, (some ⟨(-50838), (-85828), (-23805), 0⟩)⟩ (.node (.node .empty ⟨111, 576872, (some ⟨(-49077), (-84627), (-24433), 0⟩)⟩ .empty) ⟨114, 580602, (some ⟨(-47060), (-85529), (-24330), 0⟩)⟩ (.node .empty ⟨117, 584135, (some ⟨(-44673), (-85023), (-24759), 0⟩)⟩ .empty)))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨126, 593020, (some ⟨(-42799), (-79593), (-18515), (-8297)⟩)⟩ .empty) ⟨134, 598809, (some ⟨(-47825), (-56461), (-9436), (-21127)⟩)⟩ (.node .empty ⟨149, 607282, (some ⟨(-41718), (-50085), (-5361), (-26392)⟩)⟩ .empty)) ⟨168, 615290, (some ⟨(-33202), (-42444), (-4855), (-28349)⟩)⟩ (.node (.node .empty ⟨201, 628039, (some ⟨(-24978), (-43649), (-3516), (-22717)⟩)⟩ .empty) ⟨247, 638769, (some ⟨(-5802), (-48019), (-10513), (-16848)⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨121, 588548, (some ⟨(-43534), (-79292), (-23084), (-3763)⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨121, 588548, (some ⟨(-43534), (-79292), (-23084), (-3763)⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨101, 565958, (some ⟨(-57945), (-89077), (-21720), 0⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨101, 565958, (some ⟨(-57945), (-89077), (-21720), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨85, 547695, (some ⟨(-70285), (-123188), (-23820), 18302⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨85, 547695, (some ⟨(-70285), (-123188), (-23820), 18302⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨45, 496111, (some ⟨(-119596), (-167446), (-12422), 47205⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨45, 496111, (some ⟨(-119596), (-167446), (-12422), 47205⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-44), 384943, (some ⟨(-165379), (-98695), (-10891), 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-44), 384943, (some ⟨(-165379), (-98695), (-10891), 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 10 c d
def g4llll : Staircase := (.node (.node (.node .empty ⟨(-295), (-60388), (some ⟨(-122243), 45753, (-791), (-40179)⟩)⟩ .empty) ⟨(-242), 6743, (some ⟨(-135961), (-68928), 1013, 6500⟩)⟩ .empty) ⟨(-208), 45448, (some ⟨(-137673), (-102596), (-16875), 38671⟩)⟩ (.node .empty ⟨(-185), 81570, (some ⟨(-143558), (-90542), (-26512), 35682⟩)⟩ .empty))
private theorem g4llll_ok : g4llll.pass checker4 = true := by decide +kernel
def g4lllr : Staircase := (.node (.node (.node .empty ⟨(-156), 136581, (some ⟨(-160870), (-50057), (-15303), 0⟩)⟩ .empty) ⟨(-146), 156317, (some ⟨(-161064), (-47933), (-16194), (-1685)⟩)⟩ .empty) ⟨(-138), 171794, (some ⟨(-163494), (-44793), (-13407), (-6590)⟩)⟩ (.node .empty ⟨(-132), 183125, (some ⟨(-164880), (-43071), (-11232), (-10059)⟩)⟩ .empty))
private theorem g4lllr_ok : g4lllr.pass checker4 = true := by decide +kernel
def g4lll : Staircase := .node g4llll ⟨(-169), 111148, (some ⟨(-154667), (-61469), (-19630), 11239⟩)⟩ g4lllr
private theorem g4lll_point : checker4 ⟨(-169), 111148, (some ⟨(-154667), (-61469), (-19630), 11239⟩)⟩ = true := by decide +kernel
private theorem g4lll_ok : g4lll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lll_point,g4llll_ok⟩,g4lllr_ok⟩
def g4llrl : Staircase := (.node (.node (.node .empty ⟨(-123), 198978, (some ⟨(-165236), (-42148), (-9600), (-13073)⟩)⟩ .empty) ⟨(-119), 205932, (some ⟨(-164259), (-42602), (-10197), (-12857)⟩)⟩ .empty) ⟨(-116), 210737, (some ⟨(-164093), (-42547), (-9760), (-13648)⟩)⟩ (.node .empty ⟨(-113), 215446, (some ⟨(-166135), (-41035), (-5990), (-18047)⟩)⟩ .empty))
private theorem g4llrl_ok : g4llrl.pass checker4 = true := by decide +kernel
def g4llrr : Staircase := (.node (.node (.node .empty ⟨(-108), 224194, (some ⟨(-165558), (-41229), (-4794), (-19717)⟩)⟩ .empty) ⟨(-106), 227668, (some ⟨(-165044), (-41486), (-4643), (-20015)⟩)⟩ .empty) ⟨(-104), 231129, (some ⟨(-164875), (-41524), (-3975), (-20868)⟩)⟩ (.node .empty ⟨(-102), 234148, (some ⟨(-164896), (-38741), (-3449), (-22462)⟩)⟩ .empty))
private theorem g4llrr_ok : g4llrr.pass checker4 = true := by decide +kernel
def g4llr : Staircase := .node g4llrl ⟨(-110), 220694, (some ⟨(-166333), (-40798), (-4542), (-19852)⟩)⟩ g4llrr
private theorem g4llr_point : checker4 ⟨(-110), 220694, (some ⟨(-166333), (-40798), (-4542), (-19852)⟩)⟩ = true := by decide +kernel
private theorem g4llr_ok : g4llr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4llr_point,g4llrl_ok⟩,g4llrr_ok⟩
def g4ll : Staircase := .node g4lll ⟨(-127), 192157, (some ⟨(-165143), (-42480), (-10328), (-11769)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-127), 192157, (some ⟨(-165143), (-42480), (-10328), (-11769)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrll : Staircase := (.node (.node (.node .empty ⟨(-98), 239557, (some ⟨(-167182), (-29265), 0, (-28973)⟩)⟩ .empty) ⟨(-97), 241196, (some ⟨(-166957), (-28947), 0, (-29152)⟩)⟩ .empty) ⟨(-96), 242835, (some ⟨(-166684), (-28939), 0, (-29240)⟩)⟩ (.node .empty ⟨(-95), 244503, (some ⟨(-166376), (-29111), 0, (-29277)⟩)⟩ .empty))
private theorem g4lrll_ok : g4lrll.pass checker4 = true := by decide +kernel
def g4lrlr : Staircase := (.node (.node (.node .empty ⟨(-93), 247761, (some ⟨(-165833), (-28979), 0, (-29482)⟩)⟩ .empty) ⟨(-92), 249405, (some ⟨(-165480), (-29306), 0, (-29474)⟩)⟩ .empty) ⟨(-91), 251050, (some ⟨(-165187), (-29315), 0, (-29554)⟩)⟩ (.node .empty ⟨(-90), 252687, (some ⟨(-164964), (-28993), 0, (-29724)⟩)⟩ .empty))
private theorem g4lrlr_ok : g4lrlr.pass checker4 = true := by decide +kernel
def g4lrl : Staircase := .node g4lrll ⟨(-94), 246132, (some ⟨(-166061), (-29285), 0, (-29312)⟩)⟩ g4lrlr
private theorem g4lrl_point : checker4 ⟨(-94), 246132, (some ⟨(-166061), (-29285), 0, (-29312)⟩)⟩ = true := by decide +kernel
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lrl_point,g4lrll_ok⟩,g4lrlr_ok⟩
def g4lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-88), 255996, (some ⟨(-164522), (-28398), 0, (-30043)⟩)⟩ .empty) ⟨(-87), 257601, (some ⟨(-163701), (-30547), 0, (-29544)⟩)⟩ .empty) ⟨(-86), 259193, (some ⟨(-163397), (-30483), 0, (-29642)⟩)⟩ (.node .empty ⟨(-85), 260804, (some ⟨(-163153), (-30201), 0, (-29796)⟩)⟩ .empty)) ⟨(-84), 262436, (some ⟨(-162909), (-29934), 0, (-29945)⟩)⟩ (.node (.node .empty ⟨(-83), 264038, (some ⟨(-162648), (-29742), 0, (-30071)⟩)⟩ .empty) ⟨(-82), 265684, (some ⟨(-162408), (-29488), 0, (-30213)⟩)⟩ (.node .empty ⟨(-81), 267285, (some ⟨(-162169), (-29246), 0, (-30349)⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-89), 254343, (some ⟨(-164742), (-28688), 0, (-29887)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-89), 254343, (some ⟨(-164742), (-28688), 0, (-29887)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-100), 236235, (some ⟨(-167676), (-29652), 0, (-28680)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-100), 236235, (some ⟨(-167676), (-29652), 0, (-28680)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rlll : Staircase := (.node (.node (.node .empty ⟨(-79), 270433, (some ⟨(-161012), (-30867), 0, (-30083)⟩)⟩ .empty) ⟨(-78), 272029, (some ⟨(-160739), (-30675), 0, (-30206)⟩)⟩ .empty) ⟨(-77), 273538, (some ⟨(-159783), (-32502), 0, (-29818)⟩)⟩ (.node .empty ⟨(-76), 275096, (some ⟨(-159419), (-32504), 0, (-29893)⟩)⟩ .empty))
private theorem g4rlll_ok : g4rlll.pass checker4 = true := by decide +kernel
def g4rllr : Staircase := (.node (.node (.node .empty ⟨(-74), 278197, (some ⟨(-158458), (-33131), 0, (-29888)⟩)⟩ .empty) ⟨(-73), 279746, (some ⟨(-158165), (-32911), 0, (-30017)⟩)⟩ .empty) ⟨(-72), 281322, (some ⟨(-157872), (-32702), 0, (-30142)⟩)⟩ (.node .empty ⟨(-71), 282851, (some ⟨(-157579), (-32503), 0, (-30262)⟩)⟩ .empty))
private theorem g4rllr_ok : g4rllr.pass checker4 = true := by decide +kernel
def g4rll : Staircase := .node g4rlll ⟨(-75), 276648, (some ⟨(-158905), (-32921), 0, (-29864)⟩)⟩ g4rllr
private theorem g4rll_point : checker4 ⟨(-75), 276648, (some ⟨(-158905), (-32921), 0, (-29864)⟩)⟩ = true := by decide +kernel
private theorem g4rll_ok : g4rll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rll_point,g4rlll_ok⟩,g4rllr_ok⟩
def g4rlrl : Staircase := (.node (.node (.node .empty ⟨(-69), 285868, (some ⟨(-156140), (-34199), 0, (-29995)⟩)⟩ .empty) ⟨(-68), 287376, (some ⟨(-155554), (-34640), 0, (-29962)⟩)⟩ .empty) ⟨(-67), 289058, (some ⟨(-152857), (-39927), 0, (-28762)⟩)⟩ (.node .empty ⟨(-66), 290518, (some ⟨(-152466), (-39726), 0, (-28892)⟩)⟩ .empty))
private theorem g4rlrl_ok : g4rlrl.pass checker4 = true := by decide +kernel
def g4rlrr : Staircase := (.node (.node (.node .empty ⟨(-64), 293453, (some ⟨(-151847), (-44053), 615, (-26951)⟩)⟩ .empty) ⟨(-63), 294841, (some ⟨(-157819), (-55122), 3679, (-19117)⟩)⟩ .empty) ⟨(-62), 296235, (some ⟨(-160528), (-65462), 5100, (-12359)⟩)⟩ (.node .empty ⟨(-61), 297772, (some ⟨(-161339), (-80301), 5494, (-3183)⟩)⟩ .empty))
private theorem g4rlrr_ok : g4rlrr.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := .node g4rlrl ⟨(-65), 291997, (some ⟨(-151645), (-40486), 0, (-28790)⟩)⟩ g4rlrr
private theorem g4rlr_point : checker4 ⟨(-65), 291997, (some ⟨(-151645), (-40486), 0, (-28790)⟩)⟩ = true := by decide +kernel
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rlr_point,g4rlrl_ok⟩,g4rlrr_ok⟩
def g4rl : Staircase := .node g4rll ⟨(-70), 284410, (some ⟨(-157284), (-32315), 0, (-30379)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-70), 284410, (some ⟨(-157284), (-32315), 0, (-30379)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrll : Staircase := (.node (.node (.node .empty ⟨(-57), 302045, (some ⟨(-161346), (-84771), 5333, 0⟩)⟩ .empty) ⟨(-54), 305339, (some ⟨(-159974), (-84602), 4541, 0⟩)⟩ .empty) ⟨(-51), 308981, (some ⟨(-158526), (-84413), 3699, 0⟩)⟩ (.node .empty ⟨(-47), 313723, (some ⟨(-155085), (-87401), 1672, 2036⟩)⟩ .empty))
private theorem g4rrll_ok : g4rrll.pass checker4 = true := by decide +kernel
def g4rrlr : Staircase := (.node (.node (.node .empty ⟨(-35), 328969, (some ⟨(-159420), (-117945), 0, 25246⟩)⟩ .empty) ⟨(-27), 338884, (some ⟨(-153636), (-106611), (-3392), 17978⟩)⟩ .empty) ⟨(-19), 350621, (some ⟨(-143408), (-93056), (-8200), 9919⟩)⟩ (.node .empty ⟨(-11), 362862, (some ⟨(-137544), (-89406), (-10243), 6874⟩)⟩ .empty))
private theorem g4rrlr_ok : g4rrlr.pass checker4 = true := by decide +kernel
def g4rrl : Staircase := .node g4rrll ⟨(-42), 319902, (some ⟨(-153208), (-93298), 0, 6566⟩)⟩ g4rrlr
private theorem g4rrl_point : checker4 ⟨(-42), 319902, (some ⟨(-153208), (-93298), 0, 6566⟩)⟩ = true := by decide +kernel
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rrl_point,g4rrll_ok⟩,g4rrlr_ok⟩
def g4rrr : Staircase := (.node (.node (.node (.node .empty ⟨7, 390070, (some ⟨(-126998), (-83425), (-11231), 0⟩)⟩ .empty) ⟨17, 404931, (some ⟨(-118918), (-82542), (-14081), 0⟩)⟩ .empty) ⟨27, 419682, (some ⟨(-111222), (-81382), (-16597), 0⟩)⟩ (.node .empty ⟨39, 437709, (some ⟨(-103577), (-77624), (-17501), (-2396)⟩)⟩ .empty)) ⟨54, 459794, (some ⟨(-104015), (-57498), (-5107), (-22569)⟩)⟩ (.node (.node .empty ⟨74, 484536, (some ⟨(-90022), (-54722), (-5782), (-24192)⟩)⟩ .empty) ⟨107, 515212, (some ⟨(-78003), (-38773), (-488), (-32394)⟩)⟩ (.node .empty ⟨154, 546511, (some ⟨(-54430), (-67144), (-6488), (-9445)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-2), 376584, (some ⟨(-132917), (-85306), (-10162), 2190⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-2), 376584, (some ⟨(-132917), (-85306), (-10162), 2190⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-59), 299966, (some ⟨(-162023), (-84938), 5738, 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-59), 299966, (some ⟨(-162023), (-84938), 5738, 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-80), 268821, (some ⟨(-161273), (-31107), 0, (-29946)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-80), 268821, (some ⟨(-161273), (-31107), 0, (-29946)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box021
