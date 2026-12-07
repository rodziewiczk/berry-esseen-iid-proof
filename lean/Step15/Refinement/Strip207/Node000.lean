module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip207.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨53/105, 71/140⟩
  | .rho => ⟨381555365183/262500000000, 2042173120947/1400000000000⟩
  | .gamma => ⟨613952756167/525000000000, 3295191075363/2800000000000⟩
  | .fourth => ⟨4863/2054, 34723/14559⟩
def t : StripProblem Step15.step.index := ⟨⟨69/280, 26/105⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨8645345949/40000000000, 8454322461/16000000000⟩, ⟨75843607457/140000000000, 147498921993/140000000000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9763637877/20000000000⟩, 2081504653828049712635059766880201154225724792143/479115293673934118716494147574336000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨28509397191/69594690592, 43387021129/39054551508⟩, 15339593521510927316585544785734316155486164839/35773010278553600000000000000000000000000000000, ⟨21695019/10000000, 17883021/10000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨53231/25000, 363477/100000⟩
def last : NineSteps := ⟨[⟨28509397191/69594690592, 43387021129/39054551508, 1139507/12500000⟩, ⟨28509397191/69594690592, 5225343/4000000, 8051877/100000000⟩, ⟨28509397191/69594690592, 135833803/100000000, 7760281/100000000⟩, ⟨28509397191/69594690592, 8566733/6250000, 7688251/100000000⟩, ⟨28509397191/69594690592, 2747103/2000000, 3835709/50000000⟩, ⟨28509397191/69594690592, 8588857/6250000, 7667513/100000000⟩, ⟨28509397191/69594690592, 13743711/10000000, 7666609/100000000⟩, ⟨28509397191/69594690592, 4295021/3125000, 9583/125000⟩], ⟨28509397191/69594690592, 4295021/3125000, 9583/125000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip207.Node000
