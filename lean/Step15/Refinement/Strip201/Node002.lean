module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip201.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨109/210, 73/140⟩
  | .rho => ⟨3118779160727/2100000000000, 2086784751277/1400000000000⟩
  | .gamma => ⟨1700311533987/1400000000000, 3422028987617/2800000000000⟩
  | .fourth => ⟨79743/32219, 35587/14271⟩
def t : StripProblem Step15.step.index := ⟨⟨67/280, 101/420⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨8645345949/40000000000, 8645345949/16000000000⟩, ⟨208491343/350000000, 21772930837/20000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 9763637877/20000000000⟩, 126361361262711530138620313169885206723573126793/29072262868498045785075234077792000000000000000, ⟨-1372231226612763/560000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨27600238367/69081728344, 43387021129/39054551508⟩, 4160797157133026838538632038818691236930079/10325005399987959628281842750000000000000000, ⟨22618883/10000000, -471693/1250000, 15626039/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨216537/100000, 369499/100000⟩
def last : NineSteps := ⟨[⟨27600238367/69081728344, 43387021129/39054551508, 1869033/20000000⟩, ⟨27600238367/69081728344, 132698627/100000000, 8346511/100000000⟩, ⟨27600238367/69081728344, 17296469/12500000, 160251/2000000⟩, ⟨27600238367/69081728344, 139748021/100000000, 7930367/100000000⟩, ⟨27600238367/69081728344, 17509111/12500000, 3955407/50000000⟩, ⟨27600238367/69081728344, 70074589/50000000, 3953109/50000000⟩, ⟨27600238367/69081728344, 35041767/25000000, 395257/5000000⟩, ⟨27600238367/69081728344, 140171261/100000000, 7904887/100000000⟩], ⟨27600238367/69081728344, 140171261/100000000, 7904887/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip201.Node002
