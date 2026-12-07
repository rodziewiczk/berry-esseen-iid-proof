module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip211.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨52/105, 209/420⟩
  | .rho => ⟨3010101496627/2100000000000, 6041099660207/4200000000000⟩
  | .gamma => ⟨171016036661/150000000000, 458954595449/400000000000⟩
  | .fourth => ⟨19137/8321, 307443/132719⟩
def t : StripProblem Seventeen.step.index := ⟨⟨211/840, 53/210⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨5502331089/20000000000, 2818107487/5000000000⟩, ⟨136596690827/210000000000, 8187876911/6000000000⟩⟩, ⟨108304667397543412289/326037500000000000000, 9614108807/20000000000⟩, 38007476841452587877635536726381093147081755971/8765638100720807186057017765632000000000000000, ⟨-58124257901028008918309288541973369308970477/24004577456549176420986875928000000000000000, 203370048905147777843674977691211539494877/486858133662748451121341476800000000000000⟩, ⟨1055525562/2829995213, 11781069592/9575767991⟩, 3672374229293268707848624650451610227191239/8845260561514062500000000000000000000000000, ⟨610439/312500, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨200879/100000, 176921/50000⟩
def last : NineSteps := ⟨[⟨1055525562/2829995213, 11781069592/9575767991, 3962237/50000000⟩, ⟨1055525562/2829995213, 136000381/100000000, 7000073/100000000⟩, ⟨1055525562/2829995213, 69571773/50000000, 3413651/50000000⟩, ⟨1055525562/2829995213, 2796003/2000000, 6788503/100000000⟩, ⟨1055525562/2829995213, 139937829/100000000, 1356087/20000000⟩, ⟨1055525562/2829995213, 139966531/100000000, 1694687/25000000⟩, ⟨1055525562/2829995213, 27994503/20000000, 6778397/100000000⟩, ⟨1055525562/2829995213, 69986881/50000000, 1694581/25000000⟩], ⟨1055525562/2829995213, 69986881/50000000, 1694581/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip211.Node001
