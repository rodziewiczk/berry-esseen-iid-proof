module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip222.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨197/420, 33/70⟩
  | .rho => ⟨11603671130683/8400000000000, 970140954493/700000000000⟩
  | .gamma => ⟨371765643843/350000000000, 1496761131987/1400000000000⟩
  | .fourth => ⟨292827/137591, 8167/3811⟩
def t : StripProblem Seventeen.step.index := ⟨⟨37/140, 223/840⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨268065747/1000000000, 16506993267/32000000000⟩, ⟨124004350349/210000000000, 138949587381/140000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 2408501551/5000000000⟩, 160586546174576360413747896478815246696084187/40106394490177230379146423449600000000000000, ⟨-467883163913779681957781415658075124852871/213199558518986104189187993600000000000000, 1316091294034630019407526219593695598678837/4244551928651711854503830196000000000000000⟩, ⟨4356187103/9057755610, 11836682477/9634006204⟩, 32530877143291360381940919455602447499131391/78775351351256811523437500000000000000000000, ⟨17629701/10000000, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98633/50000, 171501/50000⟩
def last : NineSteps := ⟨[⟨4356187103/9057755610, 11836682477/9634006204, 1333961/20000000⟩, ⟨4356187103/9057755610, 27075103/20000000, 2963431/50000000⟩, ⟨4356187103/9057755610, 137833861/100000000, 5803419/100000000⟩, ⟨4356187103/9057755610, 138265583/100000000, 231221/4000000⟩, ⟨4356187103/9057755610, 34585423/25000000, 1444129/25000000⟩, ⟨4356187103/9057755610, 8647191/6250000, 5775811/100000000⟩, ⟨4356187103/9057755610, 69178701/50000000, 5775687/100000000⟩, ⟨4356187103/9057755610, 27671563/20000000, 1155133/20000000⟩], ⟨4356187103/9057755610, 27671563/20000000, 1155133/20000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip222.Node001
