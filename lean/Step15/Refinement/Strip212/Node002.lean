module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip212.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨69/140, 52/105⟩
  | .rho => ⟨3999657377939/2800000000000, 3010101496837/2100000000000⟩
  | .gamma => ⟨793002961111/700000000000, 42754009169/37500000000⟩
  | .fourth => ⟨33883/14839, 19137/8321⟩
def t : StripProblem Step15.step.index := ⟨⟨53/210, 71/280⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨1876460229/8000000000, 8454322461/16000000000⟩, ⟨225303588631/420000000000, 146183212537/140000000000⟩⟩, ⟨40117451164222020687/118600318850000000000, 2430255601/5000000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨29099475511/69594690592, 88804186737/77529705536⟩, 51592604700465670436778739626448658353519/130453689208238869825360937500000000000000, ⟨21318503/10000000, 16152463/20000000, 3775357/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨103451/50000, 176921/50000⟩
def last : NineSteps := ⟨[⟨29099475511/69594690592, 88804186737/77529705536, 4450593/50000000⟩, ⟨29099475511/69594690592, 128844997/100000000, 3991121/50000000⟩, ⟨29099475511/69594690592, 132754973/100000000, 7770293/100000000⟩, ⟨29099475511/69594690592, 6684651/5000000, 7716403/100000000⟩, ⟨29099475511/69594690592, 133916281/100000000, 770359/10000000⟩, ⟨29099475511/69594690592, 66984563/50000000, 7700551/100000000⟩, ⟨29099475511/69594690592, 1071853/800000, 962479/12500000⟩, ⟨29099475511/69594690592, 133984581/100000000, 3849831/50000000⟩], ⟨29099475511/69594690592, 133984581/100000000, 3849831/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip212.Node002
