module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip213.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def t : StripProblem Step15.step.index := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨1876460229/8000000000, 8454322461/16000000000⟩, ⟨225303588631/420000000000, 146183212537/140000000000⟩⟩, ⟨40117451164222020687/118600318850000000000, 2430255601/5000000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨29099475511/69594690592, 88804186737/77529705536⟩, 467964237751525938792378969138037925181671/1177713998321484733289618750000000000000000, ⟨21318503/10000000, 8793797/5000000, -16152463/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨42103/20000, 362273/100000⟩
def last : NineSteps := ⟨[⟨29099475511/69594690592, 88804186737/77529705536, 4481701/50000000⟩, ⟨29099475511/69594690592, 32000687/25000000, 2008363/25000000⟩, ⟨29099475511/69594690592, 131787329/100000000, 7830889/100000000⟩, ⟨29099475511/69594690592, 26541041/20000000, 3889117/50000000⟩, ⟨29099475511/69594690592, 132926693/100000000, 7765561/100000000⟩, ⟨29099475511/69594690592, 66489913/50000000, 3881257/50000000⟩, ⟨29099475511/69594690592, 132992563/100000000, 7761783/100000000⟩, ⟨29099475511/69594690592, 132995617/100000000, 970201/12500000⟩], ⟨29099475511/69594690592, 132995617/100000000, 970201/12500000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip213.Node000
