import ResidualPhaseRelativeBorderPortChainRowChoices

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open BinaryInterface (FeasiblePrepared)
open ProjectedPins (Binary)

theorem execute_when_finished {p : Framed}
    (done : ChoicePair.emptyDomain (ChoicePair.sweep (compile p))=true ∨
      (ChoicePair.sweep (compile p)).1=[]) : ∃ b, execute p=some b := by
  by_cases yes : TwoSAT.solve p.1=true
  · rcases done with empty | nil
    · exact ⟨false,by simp [execute,yes,ChoicePair.decideResidual,empty]⟩
    · have nonempty : ChoicePair.emptyDomain (ChoicePair.sweep (compile p))=false := by
        simp [ChoicePair.emptyDomain,nil]
      exact ⟨true,by simp [execute,yes,ChoicePair.decideResidual,nonempty,nil]⟩
  · exact ⟨false,by simp [execute,yes]⟩

private theorem advance_length (s : ChoicePair.State) :
    (ChoicePair.advance s).1.length≤s.1.length := by
  by_cases empty : ChoicePair.emptyDomain s=true
  · simp [ChoicePair.advance,empty]
  cases h : ChoicePair.pick s with
  | none => simp [ChoicePair.advance,empty,h]
  | some r =>
    simpa only [ChoicePair.advance,ite_eq_right empty,h,Option.elim_some] using
      (ChoicePair.contract_length (List.mem_of_find?_eq_some h)).le

private theorem sweep_length (s : ChoicePair.State) :
    (ChoicePair.sweep s).1.length≤s.1.length := by
  have steps (n : Nat) : (ChoicePair.advance^[n] s).1.length≤s.1.length := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_length _).trans ih
  exact steps _

theorem execute_small {p : Framed} (small : p.2.length≤3) : ∃ b, execute p=some b := by
  let s := ChoicePair.sweep (compile p)
  have cap : s.1.length≤3 := (sweep_length _).trans ((compile_domains p).le.trans small)
  apply execute_when_finished
  rcases ChoicePair.sweep_terminal (compile p) with empty | stop
  · exact Or.inl empty
  · right
    by_contra nonempty
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have smaller : (ChoicePair.others s.1 r).length<s.1.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨r,used,by simp⟩
    have notMore : (ChoicePair.neighbors s.2 r (ChoicePair.others s.1 r)).length≤
        (ChoicePair.others s.1 r).length := List.length_filter_le _ _
    have pass : ChoicePair.eligible s r=true := decide_eq_true (by omega)
    exact (List.find?_eq_none.mp stop) r used pass

theorem prepare_live (f : Tables) : liveRows (BinaryInterface.prepare f) := by
  intro c hc w hw
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  exact (List.mem_filter.mp hw).2

theorem prepare_shaped {f : Tables} (shape : shaped f) : shaped (BinaryInterface.prepare f).2 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨formed,arity⟩ := shape d (List.mem_filter.mp hd).1
  refine ⟨Table.wellFormed_eq_true.mpr ?_,arity⟩
  intro w hw
  exact Table.wellFormed_eq_true.mp formed w (List.mem_filter.mp hw).1

def inspect (p : Framed) : Option Bool := (BinaryInterface.screen p).elim (execute p) some

theorem inspect_sound {p : Framed} (binary : Binary p.1) (width : ∀ c∈p.2, c.scope.length≤3)
    (shape : shaped p.2) (live : liveRows p) {b : Bool} (answer : inspect p=some b) :
    b=true ↔ FeasiblePrepared p := by
  cases base : BinaryInterface.screen p with
  | none => exact execute_sound binary shape live (by simpa [inspect,base] using answer)
  | some x =>
    have h : BinaryInterface.screen p=some b := base.trans (by simpa [inspect,base] using answer)
    exact BinaryInterface.screen_sound binary width h

def onMiss (f : Tables) : Option Bool :=
  (inspect (BinaryInterface.prepare f)).elim (BinaryExact.fallback f) some

def decideTables (f : Tables) : Option Bool := (BinaryExact.direct f).elim (onMiss f) some

def solve (net : Network) : Option Bool :=
  if narrow net then decideTables (BinaryExact.unlifted net) else none

private theorem unlifted_shapes {net : Network} (thin : narrow net=true) :
    ∀ c∈BinaryExact.unlifted net, c.scope.length≤3 ∧
      c.rel.wellFormed=true ∧ c.rel.arity=c.scope.length := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨gs,used,rfl⟩ := List.mem_map.mp hd
  have width := (narrow_iff net).mp thin gs used
  exact ⟨(Support.reduce_scope _).length_le.trans width,Support.reduce_formed width,rfl⟩

theorem solve_sound {net : Network} {b : Bool} (answer : solve net=some b) : b=true ↔ Feasible net := by
  unfold solve at answer
  split at answer
  · rename_i thin
    let f := BinaryExact.unlifted net
    have width : ∀ c∈f, c.scope.length≤3 := fun c hc => (unlifted_shapes thin c hc).1
    have shape : shaped f := fun c hc => (unlifted_shapes thin c hc).2
    cases prior : BinaryExact.direct f with
    | some v =>
      have h : BinaryExact.direct f=some b := prior.trans (by simpa [decideTables,prior,f] using answer)
      exact (BinaryExact.direct_sound width h).trans (BinaryExact.unlifted_exact thin)
    | none =>
      cases mid : inspect (BinaryInterface.prepare f) with
      | some v =>
        have h : inspect (BinaryInterface.prepare f)=some b :=
          mid.trans (by simpa [decideTables,onMiss,prior,mid,f] using answer)
        exact (inspect_sound (BinaryInterface.prepare_binary f) (BinaryInterface.prepare_width width)
          (prepare_shaped shape) (prepare_live f) h).trans
          ((BinaryInterface.prepare_exact width (fun c hc => (shape c hc).1)).trans (BinaryExact.unlifted_exact thin))
      | none =>
        apply ProjectedPins.solve_sound
        rw [← BinaryExact.fallback_unlifted thin]
        simpa [decideTables,onMiss,prior,mid,f] using answer
  · simp at answer

theorem solve_complete_small {net : Network} (thin : narrow net=true)
    (small : (BinaryInterface.hard (BinaryExact.unlifted net)).length≤3) : ∃ b, solve net=some b := by
  let f := BinaryExact.unlifted net
  have cap : (BinaryInterface.prepare f).2.length≤3 :=
    by simpa [BinaryInterface.prepare,BinaryInterface.trim,f] using small
  cases prior : BinaryExact.direct f with
  | some b => exact ⟨b,by simp [solve,thin,decideTables,prior,f]⟩
  | none =>
    cases base : BinaryInterface.screen (BinaryInterface.prepare f) with
    | some b => exact ⟨b,by simp [solve,thin,decideTables,onMiss,inspect,prior,base,f]⟩
    | none =>
      obtain ⟨b,hit⟩ := execute_small cap
      exact ⟨b,by simp [solve,thin,decideTables,onMiss,inspect,prior,base,hit,f]⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair
