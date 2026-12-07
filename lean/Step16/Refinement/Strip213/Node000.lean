module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip213.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨103/210, 69/140⟩
  | .rho => ⟨1992982383571/1400000000000, 3999657378219/2800000000000⟩
  | .gamma => ⟨2363863840867/2100000000000, 793002961181/700000000000⟩
  | .fourth => ⟨75927/33491, 33883/14839⟩
def t : StripProblem Step16.step.index := ⟨⟨71/280, 107/420⟩, ⟨⟨⟨42083/32000, 153137/96000⟩, ⟨19726752409/80000000000, 16506993267/32000000000⟩, ⟨33586574533/52500000000, 114895797/109375000⟩⟩, ⟨323825189424856365507/957106250000000000000, 1211401649/2500000000⟩, 497908853636373595651800493902624142310045355017/121191222267719464881716552012688000000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 14012130376689754093293010279081145117446111/25594047733532127713576750394000000000000000⟩, ⟨3863797189/8888272286, 91137206833/77529705536⟩, 30454300918458279327253419455602447499131391/76698775126423730468750000000000000000000000, ⟨9582817/5000000, 8679553/5000000, -16164471/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨25411/12500, 351433/100000⟩
def last : NineSteps := ⟨[⟨3863797189/8888272286, 91137206833/77529705536, 3705993/50000000⟩, ⟨3863797189/8888272286, 34004421/25000000, 6621401/100000000⟩, ⟨3863797189/8888272286, 139765313/100000000, 3205739/50000000⟩, ⟨3863797189/8888272286, 140500733/100000000, 3185343/50000000⟩, ⟨3863797189/8888272286, 17580247/12500000, 636279/10000000⟩, ⟨3863797189/8888272286, 140669067/100000000, 1590319/25000000⟩, ⟨3863797189/8888272286, 7033713/5000000, 1272197/20000000⟩, ⟨3863797189/8888272286, 17584407/12500000, 636093/10000000⟩], ⟨3863797189/8888272286, 17584407/12500000, 636093/10000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip213.Node000
