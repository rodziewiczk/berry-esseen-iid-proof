module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip209.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨1/2, 211/420⟩
  | .rho => ⟨14433756729/10000000000, 3041719640741/2100000000000⟩
  | .gamma => ⟨46188021533/40000000000, 650747720239/560000000000⟩
  | .fourth => ⟨7/3, 309963/131879⟩
def t : StripProblem Step16.step.index := ⟨⟨209/840, 1/4⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨19726752409/80000000000, 8454322461/16000000000⟩, ⟨136596690827/210000000000, 37857961329/35000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 1211401649/2500000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-189923892264333443/80640000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨3737060338/8805754933, 91137206833/77529705536⟩, 22299022259801703951060785680727473544317/57253273361816406250000000000000000000000, ⟨19974233/10000000, 16265061/20000000, 208767/625000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨205697/100000, 352637/100000⟩
def last : NineSteps := ⟨[⟨3737060338/8805754933, 91137206833/77529705536, 3869457/50000000⟩, ⟨3737060338/8805754933, 136619501/100000000, 867017/12500000⟩, ⟨3737060338/8805754933, 17578073/12500000, 670631/10000000⟩, ⟨3737060338/8805754933, 1414417/1000000, 1665019/25000000⟩, ⟨3737060338/8805754933, 2212569/1562500, 207837/3125000⟩, ⟨3737060338/8805754933, 141636777/100000000, 3324469/50000000⟩, ⟨3737060338/8805754933, 28328641/20000000, 6648571/100000000⟩, ⟨3737060338/8805754933, 70822241/50000000, 3324249/50000000⟩], ⟨3737060338/8805754933, 70822241/50000000, 3324249/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip209.Node001
