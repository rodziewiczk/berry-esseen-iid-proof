module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip209.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/2, 211/420⟩
  | .rho => ⟨14433756729/10000000000, 3041719640741/2100000000000⟩
  | .gamma => ⟨46188021533/40000000000, 650747720239/560000000000⟩
  | .fourth => ⟨7/3, 309963/131879⟩
def t : StripProblem Step15.step.index := ⟨⟨209/840, 1/4⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨38516317623/160000000000, 8454322461/16000000000⟩, ⟨75843607457/140000000000, 114895797/109375000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9705928697/20000000000⟩, 124615646038371856585982353563595333290108309897/29072262868498045785075234077792000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 26792659081243859801465242619215274697307/48456095705964690406098049152000000000000⟩, ⟨8310719655/20033631472, 88804186737/77529705536⟩, 35304468319359018858470623096903211236930079/81638746680000000000000000000000000000000000, ⟨10819037/5000000, 17883021/10000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨20931/10000, 363477/100000⟩
def last : NineSteps := ⟨[⟨8310719655/20033631472, 88804186737/77529705536, 9115299/100000000⟩, ⟨8310719655/20033631472, 26015123/20000000, 8042699/100000000⟩, ⟨8310719655/20033631472, 134406793/100000000, 195207/2500000⟩, ⟨8310719655/20033631472, 67718977/50000000, 7748273/100000000⟩, ⟨8310719655/20033631472, 67840979/50000000, 1933529/25000000⟩, ⟨8310719655/20033631472, 33934831/25000000, 7730779/100000000⟩, ⟨8310719655/20033631472, 67876401/50000000, 1932499/25000000⟩, ⟨8310719655/20033631472, 135755967/100000000, 7729811/100000000⟩], ⟨8310719655/20033631472, 135755967/100000000, 7729811/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip209.Node000
