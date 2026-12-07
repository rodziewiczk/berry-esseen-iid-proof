module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip200.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨73/140, 11/21⟩
  | .rho => ⟨2086784751137/1400000000000, 7854188771/5250000000⟩
  | .gamma => ⟨3422028987337/2800000000000, 17217723427/14000000000⟩
  | .fourth => ⟨35587/14271, 201/80⟩
def t : StripProblem Step15.step.index := ⟨⟨5/21, 67/280⟩, ⟨⟨⟨12961/9600, 159859/96000⟩, ⟨8645345949/40000000000, 8645345949/16000000000⟩, ⟨208491343/350000000, 21772930837/20000000000⟩⟩, ⟨118227731387601295341/358029746470000000000, 9763637877/20000000000⟩, 126361361262711530138620313169885206723573126793/29072262868498045785075234077792000000000000000, ⟨-1372231226612763/560000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨27600238367/69081728344, 43387021129/39054551508⟩, 152806909157260906690078656530321897664077/381110918151888047050938312500000000000000, ⟨22618883/10000000, -471693/1250000, 15626039/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨216537/100000, 369499/100000⟩
def last : NineSteps := ⟨[⟨27600238367/69081728344, 43387021129/39054551508, 9269889/100000000⟩, ⟨27600238367/69081728344, 133652231/100000000, 129441/1562500⟩, ⟨27600238367/69081728344, 139443639/100000000, 248127/3125000⟩, ⟨27600238367/69081728344, 35207809/25000000, 3928547/50000000⟩, ⟨27600238367/69081728344, 141153963/100000000, 391881/5000000⟩, ⟨27600238367/69081728344, 35307167/25000000, 1958277/25000000⟩, ⟨27600238367/69081728344, 141245937/100000000, 1566413/20000000⟩, ⟨27600238367/69081728344, 141249927/100000000, 489489/6250000⟩], ⟨27600238367/69081728344, 141249927/100000000, 489489/6250000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip200.Node002
