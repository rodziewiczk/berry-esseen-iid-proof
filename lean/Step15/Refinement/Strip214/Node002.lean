module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip214.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨41/84, 103/210⟩
  | .rho => ⟨2383433817467/1680000000000, 1992982383711/1400000000000⟩
  | .gamma => ⟨62634360133/56000000000, 2363863841077/2100000000000⟩
  | .fourth => ⟨12099/5375, 75927/33491⟩
def t : StripProblem Step15.step.index := ⟨⟨107/420, 43/168⟩, ⟨⟨⟨42083/32000, 26083/16000⟩, ⟨1876460229/8000000000, 8454322461/16000000000⟩, ⟨225303588631/420000000000, 54270470099/52500000000⟩⟩, ⟨40117451164222020687/118600318850000000000, 2430255601/5000000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨29099475511/69594690592, 88804186737/77529705536⟩, 471577450654321691572096156638037925181671/1181327211224280486069335937500000000000000, ⟨21318503/10000000, 16152463/20000000, 3775357/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨103451/50000, 176921/50000⟩
def last : NineSteps := ⟨[⟨29099475511/69594690592, 88804186737/77529705536, 4512319/50000000⟩, ⟨29099475511/69594690592, 31792139/25000000, 4041873/50000000⟩, ⟨29099475511/69594690592, 130824879/100000000, 3945327/50000000⟩, ⟨29099475511/69594690592, 26344243/20000000, 489957/6250000⟩, ⟨29099475511/69594690592, 32985123/25000000, 1956701/25000000⟩, ⟨29099475511/69594690592, 32998451/25000000, 1564751/20000000⟩, ⟨29099475511/69594690592, 66003379/50000000, 1564603/20000000⟩, ⟨29099475511/69594690592, 132009903/100000000, 1564567/20000000⟩], ⟨29099475511/69594690592, 132009903/100000000, 1564567/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip214.Node002
