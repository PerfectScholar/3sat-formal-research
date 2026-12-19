import ResidualFanoOverlapOppositePairClosure

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open Projection (packet)
open Feedback (Base good_frame)

set_option maxHeartbeats 1800000

def pending (q : List Located × State) : List Located :=
  let finished := q.2.map Prod.fst
  q.1.filter (fun p => !finished.contains p)

def finish (q : Base × State) : CNF Nat :=
  current (q.1.1,q.2) ++ (pending (q.1.2,q.2)).flatMap (fun p => packet p.1)

def compile (q : Base) : CNF Nat :=
  let w := setup q
  finish ((w.1,q.2),close w)

def prepare (f : CNF Nat) : CNF Nat :=
  let sites := catalog f
  compile (exterior (f,sites),locate sites)

def solve (f : CNF Nat) : Option Bool := decidePrepared (prepare f)

theorem pending_mem {ps : List Located} {s : State} {p : Located} :
    p ∈ pending (ps,s) ↔ p ∈ ps ∧ ¬∃ t : Split,(p,t) ∈ s := by
  constructor
  · intro live
    obtain ⟨known,miss⟩ := List.mem_filter.mp live
    have missing : (s.map Prod.fst).contains p = false := by
      simpa only [Bool.not_eq_true'] using miss
    refine ⟨known,?_⟩
    rintro ⟨t,used⟩
    have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := Prod.fst) used)
    rw [missing] at present
    contradiction
  · rintro ⟨known,missing⟩
    apply List.mem_filter.mpr
    refine ⟨known,?_⟩
    have absent : (s.map Prod.fst).contains p = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨⟨e,t⟩,used,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
      exact missing ⟨t,used⟩
    change (!(s.map Prod.fst).contains p) = true
    rw [absent]
    rfl

theorem compile_exact (outer : CNF Nat) (sites : List Site) (a : Nat → Bool) :
    (compile (outer,locate sites)).eval a = true ↔
      outer.eval a = true ∧ ∀ s ∈ sites,(packet s).eval a = true := by
  let q : Base := (outer,locate sites)
  let w := setup q
  let s := close w
  change (current (w.1,s) ++ (pending (q.2,s)).flatMap (fun p => packet p.1)).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨currentModel,restModels⟩
    have combined : (frame q ++ facts s).eval a = true := currentModel
    have split : (frame q).eval a = true ∧ (facts s).eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using combined
    have exteriorModel := split.1
    change (outer ++ (locate sites).flatMap tie).eval a = true at exteriorModel
    rw [CNF.eval_append,Bool.and_eq_true] at exteriorModel
    refine ⟨exteriorModel.1,?_⟩
    intro site named
    let p : Located := (site,Batch.representative (network sites) (anchor site))
    have inList : p ∈ q.2 := located_iff.mpr ⟨named,rfl⟩
    by_cases ready : ∃ t : Split,(p,t) ∈ s
    · obtain ⟨t,seen⟩ := ready
      have inv : (p,t) ∈ inventory q.2 := (reached_bounded w w.2.length).subset seen
      obtain ⟨same,ports⟩ := frame_has_tie split.1 inList
      have diff := reached_verified w w.2.length currentModel seen
      have reducedOK := (CNF.eval_flatMap_eq_true_iff ..).mp split.2 (p,t) seen
      exact (replacement_exact (inventory_mem.mp inv).2 same ports diff).mp reducedOK
    · exact restModels p (pending_mem.mpr ⟨inList,ready⟩)
  · rintro ⟨outside,models⟩
    have base := good_frame outside models
    have packets (p : Located) (used : p ∈ q.2) : (packet p.1).eval a = true :=
      models _ (located_iff.mp used).1
    have allFacts : (facts s).eval a = true := accepted_implies_rows w.2.length base packets
    have combined : (current (w.1,s)).eval a = true := by
      simp only [current,CNF.eval_append,Bool.and_eq_true]
      exact ⟨base,allFacts⟩
    exact ⟨combined,fun p used => packets p (pending_mem.mp used).1⟩

theorem compile_binary {q : Base} (outside : ∀ r ∈ q.1,r.length ≤ 2)
    (covered : ∀ p ∈ q.2,∃ t : Split,(p,t) ∈ close (setup q)) :
    ∀ r ∈ compile q,r.length ≤ 2 := by
  intro r seen
  let w := setup q
  let s := close w
  change r ∈ current (w.1,s) ++ (pending (q.2,s)).flatMap (fun p => packet p.1) at seen
  rcases List.mem_append.mp seen with already | packetRow
  · rcases List.mem_append.mp already with base | emitted
    · rcases List.mem_append.mp base with outer | ties
      · exact outside _ outer
      · obtain ⟨_,_,hr⟩ := List.mem_flatMap.mp ties
        exact tie_width hr
    · exact facts_width emitted
  · obtain ⟨p,remains,_⟩ := List.mem_flatMap.mp packetRow
    obtain ⟨was,missing⟩ := pending_mem.mp remains
    exact (missing (covered p was)).elim

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (compile_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decidePrepared_exact hit).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure
