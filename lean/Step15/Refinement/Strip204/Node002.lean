module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip204.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨43/84, 18/35⟩
  | .rho => ⟨246814193287/168000000000, 258023360163/175000000000⟩
  | .gamma => ⟨2288262751/1920000000, 839533721909/700000000000⟩
  | .fourth => ⟨12603/5207, 2197/901⟩
def t : StripProblem Step15.step.index := ⟨⟨17/70, 41/168⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨8645345949/40000000000, 8645345949/16000000000⟩, ⟨208491343/350000000, 37857961329/35000000000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9763637877/20000000000⟩, 126361361262711530138620313169885206723573126793/29072262868498045785075234077792000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨28509397191/69594690592, 43387021129/39054551508⟩, 14990996073187327316585544785734316155486164839/35424412830230000000000000000000000000000000000, ⟨22173937/10000000, -471693/1250000, 15626039/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨211719/100000, 362273/100000⟩
def last : NineSteps := ⟨[⟨28509397191/69594690592, 43387021129/39054551508, 2308349/25000000⟩, ⟨28509397191/69594690592, 6585571/5000000, 2044407/25000000⟩, ⟨28509397191/69594690592, 8572547/6250000, 7866543/100000000⟩, ⟨28509397191/69594690592, 34615271/25000000, 7789999/100000000⟩, ⟨28509397191/69594690592, 2775293/2000000, 194301/2500000⟩, ⟨28509397191/69594690592, 138835123/100000000, 1553573/20000000⟩, ⟨28509397191/69594690592, 138851463/100000000, 7766897/100000000⟩, ⟨28509397191/69594690592, 555421/400000, 485417/6250000⟩], ⟨28509397191/69594690592, 555421/400000, 485417/6250000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip204.Node002
