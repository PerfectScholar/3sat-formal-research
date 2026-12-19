import ResidualHornSharedProductFactoredTransversalGeometry

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF visiblePorts)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck_exact)

set_option maxRecDepth 19000
set_option maxHeartbeats 4500000

theorem board_labels (f : CNF Nat) (v : Nat) :
    v ∈ XORSAT.labels (board f) ↔ v < 3*(f.length+1) := by
  rw [XORSAT.mem_labels]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have small := List.mem_range.mp hi
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> dsimp [slot] <;> omega
  · intro small
    refine ⟨row (v/3),List.mem_map_of_mem (List.mem_range.mpr (by omega)),?_⟩
    simp only [row,List.mem_cons,List.not_mem_nil,or_false,slot]
    omega

private theorem mark_scope {f : CNF Nat} {l : Mark} (hl : l ∈ marks f) :
    l.1 < 3*(f.length+1) := by
  obtain ⟨⟨c,i⟩,hi,j,hj,rfl⟩ := mark_mem.mp hl
  have inList := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)).1
  dsimp [mark,slot]
  omega

private theorem marks_cover {f : CNF Nat} {v : Nat}
    (start : 3 ≤ v) (stop : v < 3*(f.length+1)) : ∃ l ∈ marks f,l.1 = v := by
  let i := v/3-1
  have inside : i < f.length := by dsimp [i]; omega
  refine ⟨mark (f[i],i) (v%3),mark_mem.mpr ⟨(f[i],i),?_,_,by omega,rfl⟩,?_⟩
  · exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside)
  · dsimp [mark,slot,i]
    omega

theorem shared_support (f : CNF Nat) (v : Nat) :
    v ∈ (ordinary f).vars ↔ v ∈ XORSAT.labels (board f) := by
  rw [board_labels]
  constructor
  · intro hv
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
    simp only [ordinary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with ((rfl | rfl) | attached) | conflict
    · simp [edge] at hl
      omega
    · simp [edge] at hl
      omega
    · obtain ⟨l,hr,rfl⟩ := List.mem_map.mp attached
      have small := mark_scope hr
      simp [edge] at hl
      omega
    · obtain ⟨l,hl',r,hr,_,rfl⟩ := conflict_mem.mp conflict
      have left := mark_scope hl'
      have right := mark_scope hr
      simp [edge] at hl
      omega
  · intro hv
    have attach (u w : Nat) (h : edge u w ∈ ordinary f) :
        u ∈ (ordinary f).vars ∧ w ∈ (ordinary f).vars :=
      ⟨CNF.mem_vars.mpr ⟨_,h,false,by simp [edge]⟩,
        CNF.mem_vars.mpr ⟨_,h,false,by simp [edge]⟩⟩
    have left : edge 0 1 ∈ ordinary f := by simp [ordinary]
    have right : edge 0 2 ∈ ordinary f := by simp [ordinary]
    by_cases small : v < 3
    · have bits : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases bits with rfl | rfl | rfl
      · exact (attach 0 1 left).1
      · exact (attach 0 1 left).2
      · exact (attach 0 2 right).2
    · obtain ⟨l,hl,rfl⟩ := marks_cover (by omega) hv
      exact (attach 0 l.1 (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hl)))).2

private theorem projected_labels (f : CNF Nat) :
    XORSAT.labels (board f) ⊆ XORSAT.labels (AffineRows.project (board f) []) := by
  let f0 := board f
  intro v used
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  let canon := AffineRows.canonical (XORSAT.labels f0) (row i)
  have distinct : (row i).vars.Nodup := by
    simp [row,slot]
  have keep : v ∈ canon.vars := List.mem_filter.mpr ⟨used,by
    rw [AffineRows.coefficient_mem _ distinct]
    exact List.contains_iff_mem.mpr hv⟩
  have nontrivial : AffineRows.nontrivial canon = true := by
    simp [AffineRows.nontrivial,canon,AffineRows.canonical,row]
  have inCanon : canon ∈ (f0.map (AffineRows.canonical (XORSAT.labels f0))) :=
    List.mem_map_of_mem (List.mem_map_of_mem hi)
  exact XORSAT.mem_labels.mpr ⟨canon,List.mem_dedup.mpr (List.mem_filter.mpr ⟨inCanon,nontrivial⟩),keep⟩

theorem frontier_fixed_on_board (f : CNF Nat) (clauses : CNF Nat)
    (short : Thin clauses)
    (whole : ∀ x, x ∈ clauses.vars ↔ x ∈ XORSAT.labels (board f))
    (falsifies : ∀ c ∈ clauses, c.eval (fun _ => true) = false) :
    Frontier.step (clauses,board f) = (clauses,board f) := by
  let p : SharedJoinHardness.Frames := (clauses,board f)
  have never (q : Equations) (on : q.Holds (fun _ => true)) {c : Clause Nat} (hc : c ∈ p.1) :
      ConsequenceClosure.affineImplies q c = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true ((falsifies c hc).symm.trans ((AffineAbsorption.affineImplies_exact ..).mp yes _ on))
  have first : Frontier.absorb p = p := by
    unfold Frontier.absorb AffineAbsorption.retain
    rw [List.filter_eq_self.mpr (fun c hc => by simp [never p.2 (one_affine f) hc])]
  have outside : Frontier.affineExterior p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨left,right⟩ := (Frontier.affineExterior_mem p v).mp hv
    exact right ((whole v).mpr left)
  let g := AffineRows.project p.2 []
  have stays : XORSAT.labels p.2 ⊆ XORSAT.labels g := projected_labels f
  have good : g.Holds (fun _ => true) := (AffineRows.project_exact ..).mpr ⟨_,fun _ _ => rfl,one_affine f⟩
  have candidate : Frontier.candidate p =
      (AffineAbsorption.retain (g,boundaryCNF p.1 (XORSAT.labels g)),g) := by
    rw [Frontier.candidate,first]
    simp only [Frontier.absorb,Frontier.forgetBinary,Frontier.forgetAffine,outside,g]
  have ordinary_kept : p.1 ⊆ (Frontier.candidate p).1 := by
    intro c hc
    have small := short c hc
    have within (l : Literal Nat) (hl : l ∈ c) : l.1 ∈ visiblePorts p.1 (XORSAT.labels g) := by
      have found : l.1 ∈ p.1.vars := CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩
      exact List.mem_filter.mpr ⟨stays ((whole l.1).mp found),List.contains_iff_mem.mpr found⟩
    have checked := (clauseCheck_exact short c small).mpr
      (fun _ on => (CNF.eval_eq_true_iff ..).mp on c hc)
    have after : c ∈ boundaryCNF p.1 (XORSAT.labels g) :=
      List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec ..).mpr ⟨small,within⟩,checked⟩
    rw [candidate]
    exact List.mem_filter.mpr ⟨after,by simp [never g good hc]⟩
  have ordinary_vars : p.1.vars ⊆ (Frontier.candidate p).1.vars := by
    intro v hv
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
    exact CNF.mem_vars.mpr ⟨c,ordinary_kept hc,b,hl⟩
  have affine_vars : XORSAT.labels p.2 ⊆ XORSAT.labels (Frontier.candidate p).2 := by
    rw [candidate]
    exact stays
  have counts : Frontier.size p ≤ Frontier.size (Frontier.candidate p) := by
    rw [Frontier.size_card,Frontier.size_card]
    refine Nat.add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)
    · intro v hv
      exact List.mem_toFinset.mpr (ordinary_vars (List.mem_toFinset.mp hv))
    · intro v hv
      exact List.mem_toFinset.mpr (affine_vars (List.mem_toFinset.mp hv))
  exact ite_eq_right (Nat.not_lt_of_ge counts)

theorem frontier_fixed (f : CNF Nat) : Frontier.step (encode f) = encode f :=
  frontier_fixed_on_board f (ordinary f) (thin f) (shared_support f) (fun _ => one_falsifies)

def Fixed (p : SharedJoinHardness.Frames) : Prop :=
  Frontier.step p = p ∧ AliasQuotient.Separated p.2 ∧ reduce p = p

theorem encode_fixed (f : CNF Nat) : Fixed (encode f) :=
  ⟨frontier_fixed f,separated f,factored_fixed f⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal
