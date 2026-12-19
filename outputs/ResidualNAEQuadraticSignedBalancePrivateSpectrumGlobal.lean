import ResidualNAEQuadraticSignedBalancePrivateSpectrumMath

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Global

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open BoundaryAgreement (support)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

abbrev outside := WidePortObstruction.ParityRow.PrivatePairs.Extract.exterior
abbrev rowNames := WidePortObstruction.ParityRow.PrivatePairs.Extract.names

def privateNames (s : State) (r : Vertices) : List Nat := rowNames (privatePart (outside s r) r)

def ProjectedModels (s : State) (a : Nat→Bool) : Prop :=
  s.1.Holds a ∧ ∀ r∈s.2,Allows (outside s r) r a

theorem private_iff (s : State) (r : Vertices) (x : Nat) :
    x∈privateNames s r↔x∈rowNames r ∧ x∉outside s r := by
  constructor
  · intro h
    obtain ⟨l,lm,rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_map_of_mem (List.mem_filter.mp lm).1,private_scope (outside s r) r l lm⟩
  · rintro ⟨h,off⟩
    obtain ⟨l,lm,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨lm,by simp [off]⟩,rfl⟩

theorem unique_owner (s : State) (r q : Vertices) (qm : q∈s.2) (x : Nat)
    (xm : x∈privateNames s r) (xq : x∈rowNames q) : r=q := by
  by_contra ne
  have qne : q≠r := fun eq=>ne eq.symm
  have present : q∈s.2.filter (fun t=>t != r) := List.mem_filter.mpr ⟨qm,by simp [qne]⟩
  exact ((private_iff s r x).mp xm).2 (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨q,present,xq⟩))

theorem forward (s : State) (a : Nat→Bool) (fit : Models s a) : ProjectedModels s a :=
  ⟨fit.1,fun r rm=>(local_exact (outside s r) r a).mp ⟨a,fun _ _=>rfl,fit.2 r rm⟩⟩

/-- All private rowNames can be recovered independently, including duplicate rows. -/
theorem reconstruct (s : State) (a : Nat→Bool) (fit : ProjectedModels s a) :
    ∃ b : Nat→Bool,Models s b ∧ (∀ x,(∀ r∈s.2,x∉privateNames s r)→b x=a x) := by
  classical
  let chosen (r : Vertices) : Nat→Bool := if rm : r∈s.2 then
    Classical.choose ((local_exact (outside s r) r a).mpr (fit.2 r rm)) else a
  have chosen_fit (r : Vertices) (rm : r∈s.2) :
      (∀ x∈outside s r,chosen r x=a x) ∧ |tally (chosen r) r|≤1 := by
    simpa [chosen,rm] using Classical.choose_spec ((local_exact (outside s r) r a).mpr (fit.2 r rm))
  let owner (x : Nat) := s.2.find? (fun r=>(privateNames s r).contains x)
  let out (x : Nat) := (owner x).elim (a x) (fun r=>chosen r x)
  have owns (x : Nat) (r : Vertices) (rm : r∈s.2) (px : x∈privateNames s r) : owner x=some r := by
    cases h : owner x with
    | none =>
      have impossible := List.find?_eq_none.mp h r rm
      rw [List.contains_iff_mem.mpr px] at impossible
      contradiction
    | some q =>
      have qm : q∈s.2 := List.mem_of_find?_eq_some h
      have xq : x∈privateNames s q := List.contains_iff_mem.mp (List.find?_some (p:=fun r=>(privateNames s r).contains x) h)
      have equal := unique_owner s q r rm x xq ((private_iff s r x).mp px).1
      rw [equal]
  have no_owner (x : Nat) (off : ∀ r∈s.2,x∉privateNames s r) : out x=a x := by
    cases h : owner x with
    | none => simp [out,h]
    | some r =>
      have rm : r∈s.2 := List.mem_of_find?_eq_some h
      have xm : x∈privateNames s r := List.contains_iff_mem.mp (List.find?_some (p:=fun r=>(privateNames s r).contains x) h)
      exact (off r rm xm).elim
  refine ⟨out,⟨?_,?_⟩,no_owner⟩
  · intro e em
    have old : e.Holds a := fit.1 e em
    have same : e.vars.map out=e.vars.map a := by
      apply List.map_congr_left
      intro x xm
      apply no_owner
      intro r _ px
      exact ((private_iff s r x).mp px).2 (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,em,xm⟩))
    unfold AffineEquation.Holds at old ⊢
    rwa [same]
  · intro r rm
    have agree (l : Vertex) (lm : l∈r) : out l.1=chosen r l.1 := by
      have xn : l.1∈rowNames r := List.mem_map_of_mem lm
      by_cases px : l.1∈privateNames s r
      · simp [out,owns _ r rm px]
      · have ext : l.1∈outside s r := by
          by_contra off
          exact px ((private_iff s r l.1).mpr ⟨xn,off⟩)
        have unchanged : out l.1=a l.1 := by
          apply no_owner
          intro q _ pq
          have eq := unique_owner s q r rm l.1 pq xn
          exact px (eq ▸ pq)
        exact unchanged.trans ((chosen_fit r rm).1 _ ext).symm
    rw [Components.tally_agree out (chosen r) r agree]
    exact (chosen_fit r rm).2

theorem projection_exact (s : State) : (∃ a,ProjectedModels s a)↔∃ a,Models s a := by
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨b,works,_⟩ := reconstruct s a fit
    exact ⟨b,works⟩
  · rintro ⟨a,fit⟩
    exact ⟨a,forward s a fit⟩

#print axioms private_iff
#print axioms reconstruct
#print axioms projection_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Global

