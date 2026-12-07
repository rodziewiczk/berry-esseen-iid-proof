module
public import integration.CompactConservation
public import Seventeen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Seventeen.Refinement.Strip222.Node002
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨197/420, 33/70⟩
  | .rho => ⟨11603671130683/8400000000000, 970140954493/700000000000⟩
  | .gamma => ⟨371765643843/350000000000, 1496761131987/1400000000000⟩
  | .fourth => ⟨292827/137591, 8167/3811⟩
def t : StripProblem Seventeen.step.index := ⟨⟨37/140, 223/840⟩, ⟨⟨⟨42083/32000, 71527/48000⟩, ⟨5212473863/16000000000, 5212473863/10000000000⟩, ⟨99958202467/105000000000, 35151871313/30000000000⟩⟩, ⟨86662667809402305825147/228886400000000000000000, 945445737/2000000000⟩, 1745406763529150794341944740686611004679533764113/511704099110045591758230574399488000000000000000, ⟨-3309651676742015438832828300782532130205491/1550390074486646823278685480000000000000000, -2947887288927589616986557275360665781054539/28401303616687829709578656512000000000000000⟩, ⟨3676445426/8724690215, 97944698579/75635658960⟩, 1193063610588288338183183656319208195034930920431/4505157944990969600000000000000000000000000000000, ⟨1036651/625000, 16040723/20000000, 3241889/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨86589/50000, 323731/100000⟩
def last : NineSteps := ⟨[⟨3676445426/8724690215, 97944698579/75635658960, 2952529/50000000⟩, ⟨3676445426/8724690215, 5544143/4000000, 690861/12500000⟩, ⟨3676445426/8724690215, 70058557/50000000, 2718811/50000000⟩, ⟨3676445426/8724690215, 140382603/100000000, 2711289/50000000⟩, ⟨3676445426/8724690215, 140428249/100000000, 1083991/20000000⟩, ⟨3676445426/8724690215, 140436123/100000000, 338719/6250000⟩, ⟨3676445426/8724690215, 140437479/100000000, 2709713/50000000⟩, ⟨3676445426/8724690215, 140437713/100000000, 5419413/100000000⟩], ⟨3676445426/8724690215, 140437713/100000000, 5419413/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Seventeen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Seventeen.Refinement.Strip222.Node002
