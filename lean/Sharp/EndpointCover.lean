module

public import Sharp.EndpointCertificate

/-! A probability strip may need several rational Gaussian comparisons at
the same phase. Subdivision preserves the original normalized target. -/

@[expose] public section
namespace Sharp

structure EndpointTarget where
  count : ℕ
  lo : ℚ
  hi : ℚ
  phase : ℚ
  lower : ℚ

namespace EndpointTarget

/-- Adjacent closed pieces cover the parent strip. A row is accepted only
when its reference count, phase and claimed lower gain match the parent. -/
def chain (s : EndpointTarget) (n : ℕ) (lo : ℚ) : List Endpoint → Bool
  | [] => false
  | r :: rs => decide (r.lo = lo ∧ r.hi ≤ s.hi ∧ r.count = s.count ∧
      r.phase = s.phase ∧ r.lower = s.lower) && r.check n &&
      (if rs.isEmpty then decide (r.hi = s.hi) else s.chain n r.hi rs)

theorem sound (s : EndpointTarget) {n : ℕ} {rows : List Endpoint} {p : ℝ}
    (h : s.chain n s.lo rows = true) (hp : p ∈ Set.Icc (s.lo:ℝ) s.hi) :
    (s.lower:ℝ) ≤ referenceGain ((s.count:ℝ)-n*p) (Real.sqrt (n*(p*(1-p))))
      (binomialMass n s.count p) (BerryEsseen.esseenConstant*bernoulliMoment (p*(1-p))/Real.sqrt n -
        ∑ j ∈ Finset.range (s.count+1), binomialMass n j p) s.phase := by
  suffices cover : ∀ (pieces : List Endpoint) (l : ℚ), s.chain n l pieces = true →
      p ∈ Set.Icc (l:ℝ) s.hi → ∃ r ∈ pieces, r.check n = true ∧
      r.count = s.count ∧ r.phase = s.phase ∧ r.lower = s.lower ∧ p ∈ Set.Icc (r.lo:ℝ) r.hi by
    obtain ⟨r,_,ok,k,u,bnd,inside⟩ := cover rows s.lo h hp
    simpa only [k,u,bnd] using Endpoint.sound ok inside
  intro pieces
  induction pieces with
  | nil => simp [chain]
  | cons r rs ih =>
    intro l ok inside
    obtain ⟨⟨data,checked⟩,rest⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨hl,_,k,u,bnd⟩ := of_decide_eq_true data
    by_cases bound : p ≤ (r.hi:ℝ)
    · exact ⟨r,List.mem_cons_self,checked,k,u,bnd,by rw [hl]; exact inside.1,bound⟩
    · cases rs with
      | nil =>
        have he : r.hi = s.hi := by simpa using rest
        exact (bound (he ▸ inside.2)).elim
      | cons t ts =>
        have rem : s.chain n r.hi (t::ts) = true := by simpa using rest
        obtain ⟨v,hv,valid⟩ := ih r.hi rem ⟨(lt_of_not_ge bound).le,inside.2⟩
        exact ⟨v,List.mem_cons_of_mem _ hv,valid⟩

end EndpointTarget

structure EndpointPartition where
  target : EndpointTarget
  pieces : List Endpoint

def EndpointPartition.check (s : EndpointPartition) (n : ℕ) : Bool :=
  s.target.chain n s.target.lo s.pieces

structure VerifiedEndpointBatch (n : ℕ) where
  rows : List EndpointPartition
  checked : ∀ s ∈ rows, s.check n = true

end Sharp
