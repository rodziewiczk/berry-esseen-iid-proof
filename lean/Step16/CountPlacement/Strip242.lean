module

public import Step16.Cover.Strip242

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip242Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 0 (by decide +kernel)⟩

def strip242Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(121/420), (81/280)⟩, ⟨0, (1/8)⟩, strip242From0.certified 1 (by decide +kernel)⟩

def strip242Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(121/420), (81/280)⟩, ⟨(1/8), (3/16)⟩, strip242From0.certified 2 (by decide +kernel)⟩

def strip242Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(121/420), (81/280)⟩, ⟨(-13/16), (-3/4)⟩, strip242From0.certified 3 (by decide +kernel)⟩

def strip242Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From0.certified 4 (by decide +kernel)⟩

def strip242Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 5 (by decide +kernel)⟩

def strip242Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(121/420), (81/280)⟩, ⟨0, (1/8)⟩, strip242From0.certified 6 (by decide +kernel)⟩

def strip242Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(121/420), (97/336)⟩, ⟨(1/8), (5/32)⟩, strip242From0.certified 7 (by decide +kernel)⟩

def strip242Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(121/420), (323/1120)⟩, ⟨(5/32), (3/16)⟩, strip242From0.certified 8 (by decide +kernel)⟩

def strip242Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(323/1120), (97/336)⟩, ⟨(5/32), (3/16)⟩, strip242From0.certified 9 (by decide +kernel)⟩

def strip242Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(97/336), (81/280)⟩, ⟨(1/8), (5/32)⟩, strip242From0.certified 10 (by decide +kernel)⟩

def strip242Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(97/336), (971/3360)⟩, ⟨(5/32), (3/16)⟩, strip242From0.certified 11 (by decide +kernel)⟩

def strip242Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(971/3360), (81/280)⟩, ⟨(5/32), (3/16)⟩, strip242From0.certified 12 (by decide +kernel)⟩

def strip242Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(121/420), (97/336)⟩, ⟨(-13/16), (-25/32)⟩, strip242From0.certified 13 (by decide +kernel)⟩

def strip242Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(121/420), (97/336)⟩, ⟨(-25/32), (-3/4)⟩, strip242From0.certified 14 (by decide +kernel)⟩

def strip242Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(97/336), (81/280)⟩, ⟨(-13/16), (-25/32)⟩, strip242From0.certified 15 (by decide +kernel)⟩

def strip242Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(97/336), (81/280)⟩, ⟨(-25/32), (-3/4)⟩, strip242From16.certified 0 (by decide +kernel)⟩

def strip242Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From16.certified 1 (by decide +kernel)⟩

def strip242Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(121/420), (461352902441707/1600000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip242From16.certified 2 (by decide +kernel)⟩

def strip242Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From16.certified 3 (by decide +kernel)⟩

def strip242Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-1/4)⟩, strip242From16.certified 4 (by decide +kernel)⟩

def strip242Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From16.certified 5 (by decide +kernel)⟩

def strip242Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(121/420), (288343548631249/1000000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip242From16.certified 6 (by decide +kernel)⟩

def strip242Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From16.certified 7 (by decide +kernel)⟩

def strip242Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-1/4)⟩, strip242From16.certified 8 (by decide +kernel)⟩

def strip242Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From16.certified 9 (by decide +kernel)⟩

def strip242Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From16.certified 10 (by decide +kernel)⟩

def strip242Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(121/420), (81/280)⟩, ⟨0, (1/2)⟩, strip242From16.certified 11 (by decide +kernel)⟩

def strip242Box0 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-33639/20000), (-77781/100000)⟩, (17007/100000), (18063/20000), (23607/50000), (73647/100000), (17007/100000), (5687/50000), (143495424068421519294736951051602584601509701424312548443994609/111379779209511134915325215155212573061094865633817350000000000), ⟨(4528756693/10000000000), (4650041557/10000000000)⟩, ⟨(-156422747935923/200000000000000), (-352251224338233/1000000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell0, strip242Cell1, strip242Cell2, strip242Cell3, strip242Cell4]⟩]⟩

theorem strip242Box0_checked : strip242Box0.check 16 = true := by decide +kernel

def strip242Box1 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-42229/25000), (-77781/100000)⟩, (19391/100000), (89021/100000), (4927/10000), (9447/12500), (19391/100000), (12469/100000), (3411893625592242978414754289297233314665212447432662283121099/2662685377913654267717470533809165328275701690845000000000000), ⟨(4528756693/10000000000), (2333017707/5000000000)⟩, ⟨(-98521004748903/125000000000000), (-352251224338233/1000000000000000)⟩⟩,
   [⟨⟨(121/420), (323/1120)⟩, [strip242Cell5, strip242Cell6, strip242Cell7, strip242Cell8, strip242Cell13, strip242Cell14, strip242Cell17]⟩,
    ⟨⟨(323/1120), (97/336)⟩, [strip242Cell5, strip242Cell6, strip242Cell7, strip242Cell9, strip242Cell13, strip242Cell14, strip242Cell17]⟩,
    ⟨⟨(97/336), (971/3360)⟩, [strip242Cell5, strip242Cell6, strip242Cell10, strip242Cell11, strip242Cell15, strip242Cell16, strip242Cell17]⟩,
    ⟨⟨(971/3360), (81/280)⟩, [strip242Cell5, strip242Cell6, strip242Cell10, strip242Cell12, strip242Cell15, strip242Cell16, strip242Cell17]⟩]⟩

theorem strip242Box1_checked : strip242Box1.check 16 = true := by decide +kernel

def strip242Box2 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-38891/50000), (17883/50000)⟩, (4107/20000), (44083/50000), (50131/100000), (7551/10000), (4107/20000), (13933/100000), (23758442094790702402557043455204083063269761394547930817087841/18474939569883016146789799470630533703797637993021900000000000), ⟨(4528756693/10000000000), (934738177/2000000000)⟩, ⟨(-36352902441707/100000000000000), (16715922819291/100000000000000)⟩⟩,
   [⟨⟨(121/420), (461352902441707/1600000000000000)⟩, [strip242Cell18, strip242Cell19, strip242Cell20, strip242Cell21]⟩,
    ⟨⟨(461352902441707/1600000000000000), (81/280)⟩, [strip242Cell19, strip242Cell20, strip242Cell21]⟩]⟩

theorem strip242Box2_checked : strip242Box2.check 16 = true := by decide +kernel

def strip242Box3 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-38891/50000), (17883/50000)⟩, (20473/100000), (44149/50000), (48607/100000), (73607/100000), (20473/100000), (531/4000), (15753513681883092027563439899676060987712209572490488843993153/12294877988918821294409426964536563099575610483073700000000000), ⟨(4528756693/10000000000), (584159539/1250000000)⟩, ⟨(-22718548631249/62500000000000), (10446525035937/62500000000000)⟩⟩,
   [⟨⟨(121/420), (288343548631249/1000000000000000)⟩, [strip242Cell22, strip242Cell23, strip242Cell24, strip242Cell25]⟩,
    ⟨⟨(288343548631249/1000000000000000), (81/280)⟩, [strip242Cell23, strip242Cell24, strip242Cell25]⟩]⟩

theorem strip242Box3_checked : strip242Box3.check 16 = true := by decide +kernel

def strip242Box4 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(7153/20000), (4666/3125)⟩, (21481/100000), (43869/50000), (51473/100000), (77683/100000), (21481/100000), (13971/100000), (35015539980297376770172240514231994314100938786569204076442973/27373036437293517120041592679472650888756134101064200000000000), ⟨(4528756693/10000000000), (4680011911/10000000000)⟩, ⟨(32394196625029/200000000000000), (10918467788363/15625000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell26, strip242Cell27]⟩]⟩

theorem strip242Box4_checked : strip242Box4.check 16 = true := by decide +kernel

def strip242Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip242Box0, strip242Box0_checked⟩,
   ⟨strip242Box1, strip242Box1_checked⟩,
   ⟨strip242Box2, strip242Box2_checked⟩,
   ⟨strip242Box3, strip242Box3_checked⟩,
   ⟨strip242Box4, strip242Box4_checked⟩]

end Sharp.Step16.CountPlacement
