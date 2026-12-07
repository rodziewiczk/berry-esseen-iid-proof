module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip213.Node005
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def t : StripProblem Step15.step.index := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨20597143/80000000, 804197241/1600000000⟩, ⟨205061987467/210000000000, 13102192329/10000000000⟩⟩, ⟨21303895486577043/63943600000000000, 9662878147/20000000000⟩, 6007716308662577604257905945407411274722278077/1294238965747428303075837722358000000000000000, ⟨-14955679140916936505439980911995306461/6477163106825943630864000000000000000, 12398526296284725182316825509482296051191/17535702317818209349660315200000000000000⟩, ⟨13781092011/35559273272, 833719252/743298319⟩, 2901901655624620666500301028385359/6986605321751600000000000000000000, ⟨23442741/10000000, -3775357/10000000, 31253891/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨211719/100000, 364681/100000⟩
def last : NineSteps := ⟨[⟨13781092011/35559273272, 833719252/743298319, 10759401/100000000⟩, ⟨13781092011/35559273272, 29761257/25000000, 9597117/100000000⟩, ⟨13781092011/35559273272, 122210209/100000000, 9445161/100000000⟩, ⟨13781092011/35559273272, 61587331/50000000, 4694253/50000000⟩, ⟨13781092011/35559273272, 61736807/50000000, 374847/4000000⟩, ⟨13781092011/35559273272, 123565419/100000000, 9365831/100000000⟩, ⟨13781092011/35559273272, 123593579/100000000, 292631/3125000⟩, ⟨13781092011/35559273272, 123602211/100000000, 9363689/100000000⟩], ⟨13781092011/35559273272, 123602211/100000000, 9363689/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip213.Node005
