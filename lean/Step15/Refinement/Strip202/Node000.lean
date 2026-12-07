module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip202.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨31/60, 109/210⟩
  | .rho => ⟨11838021209/8000000000, 3118779160937/2100000000000⟩
  | .gamma => ⟨1448282357941/1200000000000, 1700311534127/1400000000000⟩
  | .fourth => ⟨6483/2639, 79743/32219⟩
def t : StripProblem Step15.step.index := ⟨⟨101/420, 29/120⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨8645345949/40000000000, 8645345949/16000000000⟩, ⟨208491343/350000000, 227423828179/210000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 9763637877/20000000000⟩, 126361361262711530138620313169885206723573126793/29072262868498045785075234077792000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨4017551185/9942098656, 43387021129/39054551508⟩, 12232208558005284200723948181687146463353/30203661161080890001724562500000000000000, ⟨22405941/10000000, 17883021/10000000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨217741/100000, 92977/25000⟩
def last : NineSteps := ⟨[⟨4017551185/9942098656, 43387021129/39054551508, 4617003/50000000⟩, ⟨4017551185/9942098656, 132650743/100000000, 8240583/100000000⟩, ⟨4017551185/9942098656, 138242037/100000000, 1978413/25000000⟩, ⟨4017551185/9942098656, 139582297/100000000, 156683/2000000⟩, ⟨4017551185/9942098656, 13989509/10000000, 1953863/25000000⟩, ⟨4017551185/9942098656, 139967727/100000000, 3905553/50000000⟩, ⟨4017551185/9942098656, 34996143/25000000, 3905049/50000000⟩, ⟨4017551185/9942098656, 139988477/100000000, 976233/12500000⟩], ⟨4017551185/9942098656, 139988477/100000000, 976233/12500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip202.Node000
