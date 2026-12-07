module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip203.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨18/35, 31/60⟩
  | .rho => ⟨516046720291/350000000000, 59190106049/40000000000⟩
  | .gamma => ⟨839533721839/700000000000, 1448282358061/1200000000000⟩
  | .fourth => ⟨2197/901, 6483/2639⟩
def t : StripProblem Step15.step.index := ⟨⟨29/120, 17/70⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨8645345949/40000000000, 8645345949/16000000000⟩, ⟨208491343/350000000, 37857961329/35000000000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9763637877/20000000000⟩, 126361361262711530138620313169885206723573126793/29072262868498045785075234077792000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨28235350327/69081728344, 43387021129/39054551508⟩, 1652634267458191924065060531748257350609573871/3923013907129600000000000000000000000000000000, ⟨22405941/10000000, 17883021/10000000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨217741/100000, 92977/25000⟩
def last : NineSteps := ⟨[⟨28235350327/69081728344, 43387021129/39054551508, 4664407/50000000⟩, ⟨28235350327/69081728344, 131802591/100000000, 4135247/50000000⟩, ⟨28235350327/69081728344, 137322877/100000000, 1988471/25000000⟩, ⟨28235350327/69081728344, 27730441/20000000, 7875313/100000000⟩, ⟨28235350327/69081728344, 27793039/20000000, 7856717/100000000⟩, ⟨28235350327/69081728344, 139038469/100000000, 7852357/100000000⟩, ⟨28235350327/69081728344, 139055601/100000000, 7851337/100000000⟩, ⟨28235350327/69081728344, 69529803/50000000, 7851099/100000000⟩], ⟨28235350327/69081728344, 69529803/50000000, 7851099/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip203.Node000
