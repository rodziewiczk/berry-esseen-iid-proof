module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip211.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨52/105, 209/420⟩
  | .rho => ⟨3010101496627/2100000000000, 6041099660207/4200000000000⟩
  | .gamma => ⟨171016036661/150000000000, 458954595449/400000000000⟩
  | .fourth => ⟨19137/8321, 307443/132719⟩
def t : StripProblem Step15.step.index := ⟨⟨211/840, 53/210⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨38516317623/160000000000, 8454322461/16000000000⟩, ⟨225303588631/420000000000, 146183212537/140000000000⟩⟩, ⟨1161582149402803886023/3470761855560000000000, 9705928697/20000000000⟩, 422107989646222214709496354454994606082568559307/102707732575312731410931946217702400000000000000, ⟨-5907935283300309054744004228511566472295613519/2564355479479755816264744692736000000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨29099475511/69594690592, 88804186737/77529705536⟩, 45259317673142301722210440904987731236930079/111373699073892954327271184000000000000000000, ⟨21318503/10000000, 17776663/10000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨20931/10000, 363477/100000⟩
def last : NineSteps := ⟨[⟨29099475511/69594690592, 88804186737/77529705536, 1777441/20000000⟩, ⟨29099475511/69594690592, 32410419/25000000, 793127/10000000⟩, ⟨29099475511/69594690592, 26743353/20000000, 7709557/100000000⟩, ⟨29099475511/69594690592, 134682049/100000000, 3826981/50000000⟩, ⟨29099475511/69594690592, 134908723/100000000, 3820459/50000000⟩, ⟨29099475511/69594690592, 134961657/100000000, 3818933/50000000⟩, ⟨29099475511/69594690592, 134974009/100000000, 3818577/50000000⟩, ⟨29099475511/69594690592, 13497689/10000000, 1909247/25000000⟩], ⟨29099475511/69594690592, 13497689/10000000, 1909247/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip211.Node000
