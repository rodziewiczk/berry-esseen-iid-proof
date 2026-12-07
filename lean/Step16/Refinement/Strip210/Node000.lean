module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip210.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨209/420, 1/2⟩
  | .rho => ⟨6041099659787/4200000000000, 1443375673/1000000000⟩
  | .gamma => ⟨458954595409/400000000000, 46188021537/40000000000⟩
  | .fourth => ⟨307443/132719, 7/3⟩
def t : StripProblem Step16.step.index := ⟨⟨1/4, 211/840⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨19726752409/80000000000, 8454322461/16000000000⟩, ⟨136596690827/210000000000, 224718811651/210000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 1211401649/2500000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-189923892264333443/80640000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨1922574754/4444136143, 91137206833/77529705536⟩, 29741497665103665069440919455602447499131391/75985971873069116210937500000000000000000000, ⟨19974233/10000000, 8751869/5000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨104053/50000, 44983/12500⟩
def last : NineSteps := ⟨[⟨1922574754/4444136143, 91137206833/77529705536, 7752243/100000000⟩, ⟨1922574754/4444136143, 27192489/20000000, 3473493/50000000⟩, ⟨1922574754/4444136143, 17483629/12500000, 6725777/100000000⟩, ⟨1922574754/4444136143, 14066707/10000000, 1670221/25000000⟩, ⟨1922574754/4444136143, 14082661/10000000, 41699/625000⟩, ⟨1922574754/4444136143, 2817169/2000000, 1334007/20000000⟩, ⟨1922574754/4444136143, 140864799/100000000, 266787/4000000⟩, ⟨1922574754/4444136143, 28173213/20000000, 1667401/25000000⟩], ⟨1922574754/4444136143, 28173213/20000000, 1667401/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip210.Node000
