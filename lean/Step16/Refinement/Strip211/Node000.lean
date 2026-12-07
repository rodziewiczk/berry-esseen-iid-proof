module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip211.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨52/105, 209/420⟩
  | .rho => ⟨3010101496627/2100000000000, 6041099660207/4200000000000⟩
  | .gamma => ⟨171016036661/150000000000, 458954595449/400000000000⟩
  | .fourth => ⟨19137/8321, 307443/132719⟩
def t : StripProblem Step16.step.index := ⟨⟨211/840, 53/210⟩, ⟨⟨⟨42083/32000, 153137/96000⟩, ⟨19726752409/80000000000, 8454322461/16000000000⟩, ⟨136596690827/210000000000, 147498921993/140000000000⟩⟩, ⟨323825189424856365507/957106250000000000000, 1211401649/2500000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨3863797189/8888272286, 91137206833/77529705536⟩, 29980243815022439483503419455602447499131391/76224718022987890625000000000000000000000000, ⟨19805221/10000000, 8679553/5000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨25411/12500, 352637/100000⟩
def last : NineSteps := ⟨[⟨3863797189/8888272286, 91137206833/77529705536, 7694931/100000000⟩, ⟨3863797189/8888272286, 27138861/20000000, 6890219/100000000⟩, ⟨3863797189/8888272286, 13953283/10000000, 6674329/100000000⟩, ⟨3863797189/8888272286, 1403121/1000000, 6630667/100000000⟩, ⟨3863797189/8888272286, 70233549/50000000, 3310961/50000000⟩, ⟨3863797189/8888272286, 14049787/10000000, 3310093/50000000⟩, ⟨3863797189/8888272286, 5620159/4000000, 6619841/100000000⟩, ⟨3863797189/8888272286, 70252593/50000000, 6619773/100000000⟩], ⟨3863797189/8888272286, 70252593/50000000, 6619773/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip211.Node000
