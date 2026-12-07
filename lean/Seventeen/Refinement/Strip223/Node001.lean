module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip223.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨7/15, 197/420⟩
  | .rho => ⟨8261410841/6000000000, 11603671131523/8400000000000⟩
  | .gamma => ⟨158293455893/150000000000, 185882821939/175000000000⟩
  | .fourth => ⟨93/44, 292827/137591⟩
def t : StripProblem Seventeen.step.index := ⟨⟨223/840, 4/15⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨268065747/1000000000, 16506993267/32000000000⟩, ⟨124004350349/210000000000, 205607600407/210000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 2408501551/5000000000⟩, 160586546174576360413747896478815246696084187/40106394490177230379146423449600000000000000, ⟨-467883163913779681957781415658075124852871/213199558518986104189187993600000000000000, 3683872312278240184346436466752818221/13037917642711721895119062500000000000⟩, ⟨4356187103/9057755610, 11836682477/9634006204⟩, 668487398114353037928641213379641785696559/1612252177868750000000000000000000000000000, ⟨8720177/5000000, 3950921/5000000, 1660451/5000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98633/50000, 171501/50000⟩
def last : NineSteps := ⟨[⟨4356187103/9057755610, 11836682477/9634006204, 132209/2000000⟩, ⟨4356187103/9057755610, 135161347/100000000, 5869127/100000000⟩, ⟨4356187103/9057755610, 27514517/20000000, 2874421/50000000⟩, ⟨4356187103/9057755610, 137992879/100000000, 572661/10000000⟩, ⟨4356187103/9057755610, 69033261/50000000, 715343/12500000⟩, ⟨4356187103/9057755610, 138079371/100000000, 1430517/25000000⟩, ⟨4356187103/9057755610, 138081613/100000000, 114439/2000000⟩, ⟨4356187103/9057755610, 27616401/20000000, 572193/10000000⟩], ⟨4356187103/9057755610, 27616401/20000000, 572193/10000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip223.Node001
