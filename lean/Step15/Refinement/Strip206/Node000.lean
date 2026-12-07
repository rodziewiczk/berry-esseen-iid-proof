module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip206.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨71/140, 107/210⟩
  | .rho => ⟨2042173120807/1400000000000, 6148341721357/4200000000000⟩
  | .gamma => ⟨3295191075083/2800000000000, 115655309/97656250⟩
  | .fourth => ⟨34723/14559, 78447/32651⟩
def t : StripProblem Step15.step.index := ⟨⟨103/420, 69/280⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨8645345949/40000000000, 8454322461/16000000000⟩, ⟨8202424959/14000000000, 224718811651/210000000000⟩⟩, ⟨6806928702479627202161/20866400000000000000000, 9763637877/20000000000⟩, 2081504653828049712635059766880201154225724792143/479115293673934118716494147574336000000000000000, ⟨-1766466546756373667159821856877191174429701/746959034822919229743338088000000000000000, 44135513465576327014643511433792314116240329/56055621220609278622091650668000000000000000⟩, ⟨28509397191/69594690592, 43387021129/39054551508⟩, 1691548736708991924065060531748257350609573871/3961928376380400000000000000000000000000000000, ⟨21695019/10000000, 17883021/10000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨53231/25000, 363477/100000⟩
def last : NineSteps := ⟨[⟨28509397191/69594690592, 43387021129/39054551508, 1130791/12500000⟩, ⟨28509397191/69594690592, 131534577/100000000, 7994821/100000000⟩, ⟨28509397191/69594690592, 34212413/25000000, 96173/1250000⟩, ⟨28509397191/69594690592, 69047931/50000000, 7620991/100000000⟩, ⟨28509397191/69594690592, 69191023/50000000, 3802093/50000000⟩, ⟨28509397191/69594690592, 138447411/100000000, 7600343/100000000⟩, ⟨28509397191/69594690592, 69231161/50000000, 3799733/50000000⟩, ⟨28509397191/69594690592, 138465723/100000000, 3799633/50000000⟩], ⟨28509397191/69594690592, 138465723/100000000, 3799633/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip206.Node000
