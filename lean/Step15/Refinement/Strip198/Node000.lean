module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip198.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨221/420, 37/70⟩
  | .rho => ⟨98539855217/65625000000, 2109985188761/1400000000000⟩
  | .gamma => ⟨10395514832609/8400000000000, 108965976209/87500000000⟩
  | .fourth => ⟨322923/127559, 9007/3531⟩
def t : StripProblem Step15.step.index := ⟨⟨33/140, 199/840⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨384937401/3200000000, 2291734923/4000000000⟩, ⟨2066103587/4375000000, 158299388603/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 1985476879/4000000000⟩, 753547201837093925151486675764410513797561594353/128171602956019879138698156456192000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 272529247136386728852164426248291530406519/149547282395274599038248528000000000000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160⟩, 101131012702237824905582628448414758839/181186010872256921600000000000000000000, ⟨6816979/2000000, 996391/500000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨256283/100000, 104419/25000⟩
def last : NineSteps := ⟨[⟨29289068725/75772266912, 68784361393/79419075160, 19806019/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16868287/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16699851/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16690407/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16689879/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16689849/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16689847/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16689847/100000000⟩], ⟨29289068725/75772266912, 68784361393/79419075160, 16689847/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip198.Node000
