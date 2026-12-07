module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip217.Node004
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨101/210, 29/60⟩
  | .rho => ⟨5898537974671/4200000000000, 338193233657/240000000000⟩
  | .gamma => ⟨2303972126507/2100000000000, 662526713107/600000000000⟩
  | .fourth => ⟨74703/33899, 6123/2759⟩
def t : StripProblem Step15.step.index := ⟨⟨31/120, 109/420⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨1876460229/8000000000, 16506993267/32000000000⟩, ⟨44538094987/84000000000, 35501406683/35000000000⟩⟩, ⟨40117451164222020687/118600318850000000000, 2430255601/5000000000⟩, 242634545352743160802366929882706444559613117/59847517169244180188502000993920000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 102180023355926321034974679344863432710131/213283731112767730946472919950000000000000⟩, ⟨69504211/163132090, 178735165447/155294859152⟩, 482311594095474037421328969138037925181671/1192061354665432831918568750000000000000000, ⟨10300633/5000000, -3775357/10000000, 31253891/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨204493/100000, 352637/100000⟩
def last : NineSteps := ⟨[⟨69504211/163132090, 178735165447/155294859152, 8671383/100000000⟩, ⟨69504211/163132090, 127409373/100000000, 7746397/100000000⟩, ⟨69504211/163132090, 130847311/100000000, 3784033/50000000⟩, ⟨69504211/163132090, 131655967/100000000, 940297/12500000⟩, ⟨69504211/163132090, 16480789/12500000, 7511681/100000000⟩, ⟨69504211/163132090, 131890849/100000000, 7509173/100000000⟩, ⟨69504211/163132090, 8243829/6250000, 3754293/50000000⟩, ⟨69504211/163132090, 1319037/1000000, 7508449/100000000⟩], ⟨69504211/163132090, 1319037/1000000, 7508449/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip217.Node004
