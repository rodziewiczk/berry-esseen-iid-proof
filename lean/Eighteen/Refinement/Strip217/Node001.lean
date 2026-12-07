module
public import integration.CompactConservation
public import Eighteen.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Eighteen.Refinement.Strip217.Node001
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨101/210, 29/60⟩
  | .rho => ⟨5898537974671/4200000000000, 338193233657/240000000000⟩
  | .gamma => ⟨2303972126507/2100000000000, 662526713107/600000000000⟩
  | .fourth => ⟨74703/33899, 6123/2759⟩
def t : StripProblem Eighteen.step.index := ⟨⟨31/120, 109/420⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨2818107487/10000000000, 5502331089/10000000000⟩, ⟨6938549019/10000000000, 7907436631/6000000000⟩⟩, ⟨21129840343413365606067/61254800000000000000000, 959470011/2000000000⟩, 774318273387522163979020677615864515347788246521/188933985906794532614587164623360000000000000000, ⟨-104379494014784304483629649962527657589007/44896073492550986720802949000000000000000, 3376506433313677145388552043680874841/9677629590466432746892500000000000000⟩, ⟨3484558805/8566828134, 2408897387/1918940022⟩, 121092039005613076229851514448207658041801056351/317985376451332400000000000000000000000000000000, ⟨8704757/5000000, -5852191/20000000, 55632627/40000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨98031/50000, 10907/3125⟩
def last : NineSteps := ⟨[⟨3484558805/8566828134, 2408897387/1918940022, 5106/78125⟩, ⟨3484558805/8566828134, 69480587/50000000, 5854289/100000000⟩, ⟨3484558805/8566828134, 5658261/4000000, 5717039/100000000⟩, ⟨3484558805/8566828134, 17737437/12500000, 5692529/100000000⟩, ⟨3484558805/8566828134, 70988669/50000000, 5688213/100000000⟩, ⟨3484558805/8566828134, 70995499/50000000, 1137491/20000000⟩, ⟨3484558805/8566828134, 70996697/50000000, 2843661/50000000⟩, ⟨3484558805/8566828134, 28398763/20000000, 5687299/100000000⟩], ⟨3484558805/8566828134, 28398763/20000000, 5687299/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Eighteen.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Eighteen.Refinement.Strip217.Node001
