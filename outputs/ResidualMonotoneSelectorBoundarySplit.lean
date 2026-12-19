import ResidualMonotoneSelectorBoundaryReach

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.OppositeBinaryBalance.Separated
  (other boardOn bodyOn located glue glue_board_left glue_board_right glue_row_left glue_row_right)
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2800000

abbrev Split := Closed × Closed

def deltaSeeds (p : Plan) : Names := (select p.2.1 p.2.2.flatten).vars

def cut (c : Closed) (area : Names) : Split :=
  ((c.1.filter (fun e => hits area e.vars),c.2.filter (fun r => hits area (r.map Prod.fst))),
    (c.1.filter (fun e => !hits area e.vars),c.2.filter (fun r => !hits area (r.map Prod.fst))))

def splitCore (p : Plan) (c : Closed) : Split := cut c (reachable c (deltaSeeds p))

theorem deltaSeeds_cover {p : Plan} {k : Keys} (chosen : k ∈ p.2.2) :
    (select p.2.1 k).vars ⊆ deltaSeeds p := by
  intro n used
  obtain ⟨r,inDelta,b,occurs⟩ := CNF.mem_vars.mp used
  obtain ⟨posting,marked,eq⟩ := List.mem_map.mp inDelta
  have ⟨inTable,on⟩ := List.mem_filter.mp marked
  have inUnion : posting.1 ∈ p.2.2.flatten :=
    List.mem_flatten.mpr ⟨k,chosen,List.contains_iff_mem.mp on⟩
  exact CNF.mem_vars.mpr ⟨r,List.mem_map.mpr
    ⟨posting,List.mem_filter.mpr ⟨inTable,List.contains_iff_mem.mpr inUnion⟩,eq⟩,b,occurs⟩

theorem deltaSeeds_exact (p : Plan) (n : Nat) :
    n ∈ deltaSeeds p ↔ ∃ k ∈ p.2.2,n ∈ (select p.2.1 k).vars := by
  constructor
  · intro used
    obtain ⟨r,chosen,b,occurs⟩ := CNF.mem_vars.mp used
    obtain ⟨posting,marked,eq⟩ := List.mem_map.mp chosen
    obtain ⟨inTable,inUnion⟩ := List.mem_filter.mp marked
    obtain ⟨k,seen,on⟩ := List.mem_flatten.mp (List.contains_iff_mem.mp inUnion)
    exact ⟨k,seen,CNF.mem_vars.mpr ⟨r,List.mem_map.mpr
      ⟨posting,List.mem_filter.mpr ⟨inTable,List.contains_iff_mem.mpr on⟩,eq⟩,b,occurs⟩⟩
  · rintro ⟨k,seen,used⟩
    exact deltaSeeds_cover seen used

theorem boundary_minimal {p : Plan} {c : Closed} {area : Names}
    (covers : ∀ k ∈ p.2.2,(select p.2.1 k).vars ⊆ area)
    (closed : ClosedUnder (supports c) area) : reachable c (deltaSeeds p) ⊆ area := by
  apply reachable_least _ closed
  intro n used
  obtain ⟨k,seen,inside⟩ := (deltaSeeds_exact p n).mp used
  exact covers k seen inside

private theorem board_support {c : Closed} {e : Eqn} (used : e ∈ c.1) : e.vars ∈ supports c :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e,used,rfl⟩)

private theorem row_support {c : Closed} {r : Clause Nat} (used : r ∈ c.2) :
    r.map Prod.fst ∈ supports c := List.mem_append_right _ (List.mem_map.mpr ⟨r,used,rfl⟩)

theorem cut_located {c : Closed} {area : Names} (closed : ClosedUnder (supports c) area) :
    located area.contains (cut c area).1 ∧ located (other area.contains) (cut c area).2 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e used n hv
    obtain ⟨inCore,near⟩ := List.mem_filter.mp used
    exact List.contains_iff_mem.mpr (closed _ (board_support inCore) ((hits_exact ..).mp near) hv)
  · intro r used l hl
    obtain ⟨inCore,near⟩ := List.mem_filter.mp used
    exact List.contains_iff_mem.mpr (closed _ (row_support inCore) ((hits_exact ..).mp near)
      (List.mem_map.mpr ⟨l,hl,rfl⟩))
  · intro e used n hv
    have far := (List.mem_filter.mp used).2
    rw [Bool.not_eq_true'] at far
    change (!area.contains n) = true
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun yes =>
      Bool.false_ne_true (far.symm.trans
        ((hits_exact ..).mpr ⟨n,hv,List.contains_iff_mem.mp yes⟩)))
  · intro r used l hl
    have far := (List.mem_filter.mp used).2
    rw [Bool.not_eq_true'] at far
    change (!area.contains l.1) = true
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun yes =>
      Bool.false_ne_true (far.symm.trans
        ((hits_exact ..).mpr ⟨l.1,List.mem_map.mpr ⟨l,hl,rfl⟩,List.contains_iff_mem.mp yes⟩)))

theorem cut_holds (c : Closed) (area : Names) (a : Assignment) :
    AffineUnitPropagation.Holds c a ↔
      AffineUnitPropagation.Holds (cut c area).1 a ∧ AffineUnitPropagation.Holds (cut c area).2 a := by
  constructor
  · rintro ⟨board,rows⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro e used; exact board e (List.mem_filter.mp used).1
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r used; exact (CNF.eval_eq_true_iff ..).mp rows r (List.mem_filter.mp used).1
    · intro e used; exact board e (List.mem_filter.mp used).1
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r used; exact (CNF.eval_eq_true_iff ..).mp rows r (List.mem_filter.mp used).1
  · rintro ⟨⟨aBoard,aRows⟩,⟨bBoard,bRows⟩⟩
    refine ⟨?_,?_⟩
    · intro e used
      cases bit : hits area e.vars
      · exact bBoard e (List.mem_filter.mpr ⟨used,by simp only [bit,Bool.not_false]⟩)
      · exact aBoard e (List.mem_filter.mpr ⟨used,bit⟩)
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      cases bit : hits area (r.map Prod.fst)
      · exact (CNF.eval_eq_true_iff ..).mp bRows r
          (List.mem_filter.mpr ⟨used,by simp only [bit,Bool.not_false]⟩)
      · exact (CNF.eval_eq_true_iff ..).mp aRows r (List.mem_filter.mpr ⟨used,bit⟩)

theorem delta_located {p : Plan} {c : Closed} {k : Keys} (chosen : k ∈ p.2.2) :
    bodyOn (reachable c (deltaSeeds p)).contains (select p.2.1 k) := by
  intro r used l hl
  have live := deltaSeeds_cover chosen (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)
  exact List.contains_iff_mem.mpr (reachable_contains c (deltaSeeds p) live)

theorem split_sat {p : Plan} {c : Closed} {k : Keys} (chosen : k ∈ p.2.2) :
    AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) ↔
      AffineClauseVolume.Satisfiable (splitCore p c).2 ∧
        AffineClauseVolume.Satisfiable (attach (splitCore p c).1 (select p.2.1 k)) := by
  let area := reachable c (deltaSeeds p)
  let part := cut c area
  have ⟨insideLocated,outsideLocated⟩ := cut_located (reachable_closed c (deltaSeeds p))
  constructor
  · rintro ⟨a,board,fit⟩
    have ⟨base,extra⟩ := Bool.and_eq_true_iff.mp (by
      simpa only [attach,CNF.eval_append] using fit :
        (c.2.eval a && (select p.2.1 k).eval a) = true)
    obtain ⟨inside,outside⟩ := (cut_holds c area a).mp ⟨board,base⟩
    have innerFit : (attach part.1 (select p.2.1 k)).2.eval a = true := by
      change (part.1.2 ++ select p.2.1 k : CNF Nat).eval a = true
      rw [CNF.eval_append,Bool.and_eq_true]
      exact ⟨inside.2,extra⟩
    exact ⟨⟨a,outside⟩,⟨a,inside.1,innerFit⟩⟩
  · rintro ⟨⟨b,outer⟩,⟨a,iBoard,iRows⟩⟩
    change (part.1.2 ++ select p.2.1 k : CNF Nat).eval a = true at iRows
    have ⟨inner,added⟩ := Bool.and_eq_true_iff.mp (by simpa only [attach,CNF.eval_append] using iRows :
      (part.1.2.eval a && (select p.2.1 k).eval a) = true)
    let both := glue area.contains a b
    have keepLeft {f : CNF Nat} (loc : bodyOn area.contains f) (fit : f.eval a = true) : f.eval both = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r used =>
        (glue_row_left (loc r used) a b).trans ((CNF.eval_eq_true_iff ..).mp fit r used))
    have keepRight {f : CNF Nat} (loc : bodyOn (other area.contains) f) (fit : f.eval b = true) : f.eval both = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r used =>
        (glue_row_right (loc r used) a b).trans ((CNF.eval_eq_true_iff ..).mp fit r used))
    have live := (cut_holds c area both).mpr
      ⟨⟨glue_board_left insideLocated.1 iBoard,keepLeft insideLocated.2 inner⟩,
        ⟨glue_board_right outsideLocated.1 outer.1,keepRight outsideLocated.2 outer.2⟩⟩
    have rest := keepLeft (delta_located chosen) added
    exact ⟨both,live.1,by simp only [attach,CNF.eval_append,live.2,rest,Bool.and_self]⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary
