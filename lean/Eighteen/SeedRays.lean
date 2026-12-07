module

public import Eighteen.Seed
public import Sharp.RayEnvelope

/-! The two support radii belong to the same parent as the 14 skew
subintervals. Check both rays over the full interval up to 13/3. -/

@[expose] public section
namespace Sharp.Eighteen.Seed

/-- Bounds for sqrt(18/17) from above and sqrt(17) from below. -/
def envelope : SupportRay.Envelope := ⟨17, 10289915109/10000000000, 322117627/78125000⟩

def raysOK (m : MomentBand) : Bool :=
  m.signs.all fun s => envelope.check false m.rho.hi (-s.beta.lo) s.leftRadius &&
    envelope.check true m.rho.hi s.beta.hi s.rightRadius

set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "check_seed_rays " name:ident band:ident : command =>
  `(private theorem $name : raysOK ($band).val = true := by decide +kernel)

check_seed_rays rays00 band00
check_seed_rays rays01 band01
check_seed_rays rays02 band02
check_seed_rays rays03 band03
check_seed_rays rays04 band04
check_seed_rays rays05 band05
check_seed_rays rays06 band06
check_seed_rays rays07 band07
check_seed_rays rays08 band08
check_seed_rays rays09 band09
check_seed_rays rays10 band10
check_seed_rays rays11 band11
check_seed_rays rays12 band12
check_seed_rays rays13 band13
check_seed_rays rays14 band14
check_seed_rays rays15 band15
check_seed_rays rays16 band16
check_seed_rays rays17 band17
check_seed_rays rays18 band18
check_seed_rays rays19 band19
check_seed_rays rays20 band20
check_seed_rays rays21 band21
check_seed_rays rays22 band22
check_seed_rays rays23 band23

theorem all_rays : bands.all (fun m => raysOK m.val) = true := by
  simp only [bands,List.all_cons,List.all_nil,
    rays00,rays01,rays02,rays03,rays04,rays05,rays06,rays07,
    rays08,rays09,rays10,rays11,rays12,rays13,rays14,rays15,
    rays16,rays17,rays18,rays19,rays20,rays21,rays22,rays23,Bool.and_true]

theorem side_checks {m : {v : MomentBand // v.check = true}} (hm : m ∈ bands)
    {s : SignedBand} (hs : s ∈ m.val.signs) :
    envelope.check false m.val.rho.hi (-s.beta.lo) s.leftRadius ∧
      envelope.check true m.val.rho.hi s.beta.hi s.rightRadius := by
  have hr := List.all_eq_true.mp all_rays m hm
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr s hs)

end Sharp.Eighteen.Seed
