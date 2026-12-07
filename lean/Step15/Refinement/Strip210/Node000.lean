module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip210.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨209/420, 1/2⟩
  | .rho => ⟨6041099659787/4200000000000, 1443375673/1000000000⟩
  | .gamma => ⟨458954595409/400000000000, 46188021537/40000000000⟩
  | .fourth => ⟨307443/132719, 7/3⟩
def t : StripProblem Step15.step.index := ⟨⟨1/4, 211/840⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨38516317623/160000000000, 8454322461/16000000000⟩, ⟨75843607457/140000000000, 73093553139/70000000000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9705928697/20000000000⟩, 122654820396630097860777073745060607514643493001/29072262868498045785075234077792000000000000000, ⟨-5907935283300309054744004228511566472295613519/2564355479479755816264744692736000000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨29099475511/69594690592, 88804186737/77529705536⟩, 15683292645033727316585544785734316155486164839/36116709402076400000000000000000000000000000000, ⟨10677339/5000000, 17776663/10000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨20931/10000, 363477/100000⟩
def last : NineSteps := ⟨[⟨29099475511/69594690592, 88804186737/77529705536, 896529/10000000⟩, ⟨29099475511/69594690592, 4070357/3125000, 316117/4000000⟩, ⟨29099475511/69594690592, 134539491/100000000, 1917921/25000000⟩, ⟨29099475511/69594690592, 135543/100000, 7613633/100000000⟩, ⟨29099475511/69594690592, 135776409/100000000, 760017/10000000⟩, ⟨29099475511/69594690592, 135830359/100000000, 7597051/100000000⟩, ⟨29099475511/69594690592, 135842821/100000000, 759633/10000000⟩, ⟨29099475511/69594690592, 135845699/100000000, 1899041/25000000⟩], ⟨29099475511/69594690592, 135845699/100000000, 1899041/25000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip210.Node000
