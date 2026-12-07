module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip205.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨107/210, 43/84⟩
  | .rho => ⟨6148341720937/4200000000000, 1234070966519/840000000000⟩
  | .gamma => ⟨59215518203/50000000000, 286032843899/240000000000⟩
  | .fourth => ⟨78447/32651, 12603/5207⟩
def t : StripProblem Step15.step.index := ⟨⟨41/168, 103/420⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨8645345949/40000000000, 8454322461/16000000000⟩, ⟨8202424959/14000000000, 224718811651/210000000000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9763637877/20000000000⟩, 126361361262711530138620313169885206723573126793/29072262868498045785075234077792000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨28509397191/69594690592, 43387021129/39054551508⟩, 15107739480939727316585544785734316155486164839/35541156237982400000000000000000000000000000000, ⟨339803/156250, 17883021/10000000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨53231/25000, 363477/100000⟩
def last : NineSteps := ⟨[⟨28509397191/69594690592, 43387021129/39054551508, 9011483/100000000⟩, ⟨28509397191/69594690592, 13226443/10000000, 7969431/100000000⟩, ⟨28509397191/69594690592, 68840851/50000000, 7660083/100000000⟩, ⟨28509397191/69594690592, 138942473/100000000, 1896563/25000000⟩, ⟨28509397191/69594690592, 34807327/25000000, 3784681/50000000⟩, ⟨28509397191/69594690592, 139294231/100000000, 1513107/20000000⟩, ⟨28509397191/69594690592, 139308907/100000000, 7564669/100000000⟩, ⟨28509397191/69594690592, 5572489/4000000, 3782237/50000000⟩], ⟨28509397191/69594690592, 5572489/4000000, 3782237/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip205.Node000
