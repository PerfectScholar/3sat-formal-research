import ResidualBorrowedFramePathTransport

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow)

set_option maxRecDepth 17000
set_option maxHeartbeats 1200000

def literals (r : Key) : Lit × Lit := (r.headD (positive 0),r.tail.headD (positive 0))

def isEntrance (r : Key) : Bool :=
  (r.length == 2) && (literals r).1.2 != (literals r).2.2

def isNegative (r : Key) : Bool :=
  (r.length == 2) && !(literals r).1.2 && !(literals r).2.2

def ingress (r : Key) : Arc :=
  let names := literals r
  if names.1.2 then (names.2.1,names.1.1) else (names.1.1,names.2.1)

def endpoints (r : Key) : Arc := ((literals r).1.1,(literals r).2.1)

def entrances (f : CNF Nat) : List Arc := (f.filter isEntrance).map ingress

def internal (es : List Arc) (h : Nat) : Bool := (es.map Prod.snd).contains h

def VisibleIn (f : CNF Nat) (h : Nat) : Prop := internal (entrances f) h = false

def parent (es : List Arc) (h : Nat) : Option Nat :=
  (es.find? (fun e => e.2 == h)).map Prod.fst

def rowAllowed (es : List Arc) (r : Key) : Bool :=
  if isEntrance r then
    let e := ingress r
    !internal es e.1 && (parent es e.2 == some e.1)
  else
    let e := endpoints r
    isNegative r && !(internal es e.1 && internal es e.2)

def checked (f ms : CNF Nat) : Bool :=
  let es := entrances f
  (!internal es 3 && ms.all (fun r => r.all (fun l => !internal es l.1))) &&
    f.all (rowAllowed es)

def contract (all kept : List Arc) (e : Arc) : Option Arc :=
  if internal all e.1 then (parent kept e.1).map (fun a => (a,e.2))
  else if internal all e.2 then (parent kept e.2).map (fun a => (e.1,a))
  else some e

def negativeEdges (f : CNF Nat) : List Arc := (f.filter isNegative).map endpoints

def normalizedNegative (e : Arc) : Key :=
  negativeRow (if e.1 ≤ e.2 then e else (e.2,e.1))

/-- Reconstruct one public edge per usable retained negative row and merge identical results. -/
def compress (f : CNF Nat) (omitted : List Key) : CNF Nat :=
  let frame := retained omitted f
  (((negativeEdges frame).filterMap (contract (entrances f) (entrances frame))).map normalizedNegative).dedup

/-- Keep the original retained frame when the recognized compression does not apply. -/
def reduce (f ms : CNF Nat) (omitted : List Key) : CNF Nat :=
  if checked f ms then compress f omitted else retained omitted f

theorem entrances_mem {f : CNF Nat} {e : Arc} :
    e ∈ entrances f ↔ ∃ r ∈ f, isEntrance r = true ∧ ingress r = e := by
  simp only [entrances,List.mem_map,List.mem_filter,and_assoc]

theorem negatives_mem {f : CNF Nat} {e : Arc} :
    e ∈ negativeEdges f ↔ ∃ r ∈ f, isNegative r = true ∧ endpoints r = e := by
  simp only [negativeEdges,List.mem_map,List.mem_filter,and_assoc]

theorem internal_exact (es : List Arc) (h : Nat) :
    internal es h = true ↔ ∃ e ∈ es, e.2 = h := by
  simp [internal,List.mem_map]

theorem parent_is_entrance {es : List Arc} {a h : Nat} (seen : parent es h = some a) :
    (a,h) ∈ es := by
  unfold parent at seen
  cases found : es.find? (fun e => e.2 == h) with
  | none => simp [found] at seen
  | some e =>
    have tail : e.2 = h := beq_iff_eq.mp (List.find?_some (p := fun edge : Arc => edge.2 == h) found)
    have head : e.1 = a := by simpa [found] using seen
    have yes := List.mem_of_find?_eq_some found
    have eq : e = (a,h) := Prod.ext head tail
    exact eq ▸ yes

theorem parent_exists {es : List Arc} {a h : Nat} (seen : (a,h) ∈ es) :
    ∃ x, parent es h = some x := by
  unfold parent
  cases found : es.find? (fun e => e.2 == h) with
  | none =>
    have absent := List.find?_eq_none.mp found (a,h) seen
    simp at absent
  | some e => exact ⟨e.1,rfl⟩

theorem entrance_eval {r : Key} (valid : isEntrance r = true) (a : Nat → Bool) :
    r.eval a = true ↔ a (ingress r).1 = false ∨ a (ingress r).2 = true := by
  rcases r with _ | ⟨⟨x,s⟩,rest⟩
  · simp [isEntrance] at valid
  rcases rest with _ | ⟨⟨y,t⟩,rest⟩
  · simp [isEntrance] at valid
  cases rest with
  | nil =>
    cases s <;> cases t <;>
      simp_all [isEntrance,ingress,literals,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true,or_comm]
  | cons z tail => simp [isEntrance] at valid

theorem negative_eval {r : Key} (valid : isNegative r = true) (a : Nat → Bool) :
    r.eval a = true ↔ a (endpoints r).1 = false ∨ a (endpoints r).2 = false := by
  rcases r with _ | ⟨⟨x,s⟩,rest⟩
  · simp [isNegative] at valid
  rcases rest with _ | ⟨⟨y,t⟩,rest⟩
  · simp [isNegative] at valid
  cases rest with
  | nil =>
    cases s <;> cases t <;>
      simp_all [isNegative,endpoints,literals,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]
  | cons z tail => simp [isNegative] at valid

theorem edge_eval (e : Arc) (a : Nat → Bool) :
    (normalizedNegative e).eval a = true ↔ a e.1 = false ∨ a e.2 = false := by
  by_cases order : e.1 ≤ e.2 <;>
    simp [normalizedNegative,order,negativeRow,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true,or_comm]

theorem false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem checked_pin {f ms : CNF Nat} (ok : checked f ms = true) :
    VisibleIn f (positive 3).1 := by
  exact false_of_not_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)

theorem checked_scope {f ms : CNF Nat} (ok : checked f ms = true) :
    FormulaOver (VisibleIn f) ms := by
  have names := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  intro r hr l hl
  exact false_of_not_true (List.all_eq_true.mp (List.all_eq_true.mp names r hr) l hl)

private theorem checked_rows {f ms : CNF Nat} (ok : checked f ms = true) {r : Key} (used : r ∈ f) :
    rowAllowed (entrances f) r = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r used

private theorem checked_entrance {f ms : CNF Nat} (ok : checked f ms = true)
    {r : Key} (used : r ∈ f) (read : isEntrance r = true) :
    VisibleIn f (ingress r).1 ∧ parent (entrances f) (ingress r).2 = some (ingress r).1 := by
  have law := checked_rows ok used
  simp only [rowAllowed,read,ite_true,Bool.and_eq_true_iff,beq_iff_eq] at law
  exact ⟨false_of_not_true law.1,law.2⟩

private theorem checked_negative {f ms : CNF Nat} (ok : checked f ms = true)
    {r : Key} (used : r ∈ f) (read : isEntrance r = false) :
    isNegative r = true ∧
      (VisibleIn f (endpoints r).1 ∨ VisibleIn f (endpoints r).2) := by
  have good := checked_rows ok used
  simp only [rowAllowed,read,Bool.false_eq_true,ite_false,Bool.and_eq_true_iff] at good
  have condition := good.2
  by_cases first : internal (entrances f) (endpoints r).1 = true
  · rw [first,Bool.true_and] at condition
    exact ⟨good.1,Or.inr (false_of_not_true condition)⟩
  · exact ⟨good.1,Or.inl (Bool.eq_false_iff.mpr first)⟩

private theorem verified_binary {f ms : CNF Nat} (ok : checked f ms = true) : Binary f := by
  intro r hr
  cases read : isEntrance r
  · have two := ((checked_negative ok hr read).1)
    have size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp two).1).1
    exact (beq_iff_eq.mp size).le
  · exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp read).1).le

private theorem entrances_of_retained {f : CNF Nat} {omitted : List Key} {e : Arc}
    (seen : e ∈ entrances (retained omitted f)) : e ∈ entrances f := by
  obtain ⟨r,used,read,equal⟩ := entrances_mem.mp seen
  exact entrances_mem.mpr ⟨r,(retained_mem.mp used).1,read,equal⟩

private theorem original_parent {f ms : CNF Nat} (ok : checked f ms = true) {a h : Nat}
    (seen : (a,h) ∈ entrances f) : parent (entrances f) h = some a := by
  obtain ⟨r,used,read,equal⟩ := entrances_mem.mp seen
  have law := (checked_entrance ok used read).2
  rwa [equal] at law

private theorem lookup_retained {f ms : CNF Nat} (ok : checked f ms = true) {omitted : List Key} {a h : Nat}
    (seen : (a,h) ∈ entrances (retained omitted f)) :
    parent (entrances (retained omitted f)) h = some a := by
  obtain ⟨b,hb⟩ := parent_exists seen
  have matchA := original_parent ok (entrances_of_retained seen)
  have matchB := original_parent ok (entrances_of_retained (parent_is_entrance hb))
  have same := Option.some.inj (matchB.symm.trans matchA)
  rwa [same] at hb

def install (all kept : List Arc) (a : Nat → Bool) (h : Nat) : Bool :=
  if internal all h then ((parent kept h).map a).getD false else a h

private theorem install_visible {f : CNF Nat} {kept : List Arc} {a : Nat → Bool} {x : Nat}
    (hx : VisibleIn f x) : install (entrances f) kept a x = a x := by
  unfold VisibleIn at hx
  simp [install,hx]

private theorem install_hidden {f : CNF Nat} {kept : List Arc} {a : Nat → Bool} {x : Nat}
    (hx : internal (entrances f) x = true) :
    install (entrances f) kept a x = ((parent kept x).map a).getD false := by
  simp [install,hx]


private theorem edge_of_parent {f : CNF Nat} {a : Nat → Bool} {h x : Nat}
    (model : f.eval a = true) (lookup : parent (entrances f) h = some x) :
    a x = false ∨ a h = true := by
  obtain ⟨r,hr,read,equal⟩ := entrances_mem.mp (parent_is_entrance lookup)
  have rule := (entrance_eval read a).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  rwa [equal] at rule

private theorem compose_edges {a : Nat → Bool} {x h y : Nat}
    (entrance : a x = false ∨ a h = true) (outgoing : a h = false ∨ a y = false) :
    a x = false ∨ a y = false := by
  rcases entrance with off | on
  · exact Or.inl off
  · exact Or.inr (outgoing.resolve_left (by rw [on]; decide))

private theorem kept_negative_clause {f : CNF Nat} {a : Nat → Bool} {e : Arc}
    (satisfied : f.eval a = true) (seen : e ∈ negativeEdges f) :
    a e.1 = false ∨ a e.2 = false := by
  obtain ⟨r,hr,read,equal⟩ := negatives_mem.mp seen
  have rule := (negative_eval read a).mp ((CNF.eval_eq_true_iff ..).mp satisfied r hr)
  rwa [equal] at rule

private theorem emits {f : CNF Nat} {omitted : List Key} {e destination : Arc}
    (seen : e ∈ negativeEdges (retained omitted f))
    (computed : contract (entrances f) (entrances (retained omitted f)) e = some destination) :
    normalizedNegative destination ∈ compress f omitted := by
  exact List.mem_dedup.mpr
    (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨e,seen,computed⟩))

theorem projection_forward {f : CNF Nat} {omitted : List Key} {a : Nat → Bool}
    (model : (retained omitted f).eval a = true) : (compress f omitted).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have emitted := List.mem_dedup.mp used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp emitted
  obtain ⟨e,seen,step⟩ := List.mem_filterMap.mp hd
  have old := kept_negative_clause model seen
  apply (edge_eval d a).mpr
  cases l : internal (entrances f) e.1
  · cases r : internal (entrances f) e.2
    · have same : d = e := by simpa [contract,l,r] using step.symm
      exact same.symm ▸ old
    · cases lookup : parent (entrances (retained omitted f)) e.2 with
      | none => simp [contract,l,r,lookup] at step
      | some x =>
        have destination : (e.1,x) = d := by simpa [contract,l,r,lookup] using step
        have new := compose_edges (edge_of_parent model lookup) old.symm
        exact destination ▸ new.symm
  · cases lookup : parent (entrances (retained omitted f)) e.1 with
    | none => simp [contract,l,lookup] at step
    | some x =>
      have destination : (x,e.2) = d := by simpa [contract,l,lookup] using step
      exact destination ▸ compose_edges (edge_of_parent model lookup) old

private theorem projected_negative_clause {f : CNF Nat} {omitted : List Key} {a : Nat → Bool}
    {e d : Arc} (model : (compress f omitted).eval a = true)
    (seen : e ∈ negativeEdges (retained omitted f))
    (computed : contract (entrances f) (entrances (retained omitted f)) e = some d) :
    a d.1 = false ∨ a d.2 = false :=
  (edge_eval d a).mp ((CNF.eval_eq_true_iff ..).mp model _ (emits seen computed))

theorem projection_backward {f ms : CNF Nat} {omitted : List Key} {a : Nat → Bool} (ok : checked f ms = true)
    (model : (compress f omitted).eval a = true) :
    (retained omitted f).eval (install (entrances f) (entrances (retained omitted f)) a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have inOriginal := (retained_mem.mp used).1
  cases shape : isEntrance r
  · obtain ⟨negative,allows⟩ := checked_negative ok inOriginal shape
    let e := endpoints r
    have inNegative : e ∈ negativeEdges (retained omitted f) := negatives_mem.mpr ⟨r,used,negative,rfl⟩
    apply (negative_eval negative _).mpr
    change install (entrances f) (entrances (retained omitted f)) a e.1 = false ∨
      install (entrances f) (entrances (retained omitted f)) a e.2 = false
    cases left : internal (entrances f) e.1
    · rw [install_visible (show VisibleIn f e.1 from left)]
      cases right : internal (entrances f) e.2
      · rw [install_visible (show VisibleIn f e.2 from right)]
        exact projected_negative_clause model inNegative (by simp [contract,left,right])
      · rw [install_hidden right]
        cases lookup : parent (entrances (retained omitted f)) e.2 with
        | none => simp
        | some x =>
          have rule : a e.1 = false ∨ a x = false :=
            projected_negative_clause (d := (e.1,x)) model inNegative (by simp [contract,left,right,lookup])
          simpa using rule
    · have vis : VisibleIn f e.2 := allows.resolve_left (by unfold VisibleIn; rw [left]; decide)
      rw [install_hidden left,install_visible vis]
      cases lookup : parent (entrances (retained omitted f)) e.1 with
      | none => simp
      | some x =>
        have rule : a x = false ∨ a e.2 = false :=
          projected_negative_clause (d := (x,e.2)) model inNegative (by simp [contract,left,lookup])
        simpa using rule
  · have row := checked_entrance ok inOriginal shape
    have active : ingress r ∈ entrances (retained omitted f) :=
      entrances_mem.mpr ⟨r,used,shape,rfl⟩
    have hidden : internal (entrances f) (ingress r).2 = true :=
      (internal_exact ..).mpr ⟨ingress r,entrances_of_retained active,rfl⟩
    have lookup : parent (entrances (retained omitted f)) (ingress r).2 = some (ingress r).1 :=
      lookup_retained ok active
    apply (entrance_eval shape _).mpr
    rw [install_visible row.1,install_hidden hidden,lookup]
    simp

theorem recognized_frame_models {f ms : CNF Nat} (ok : checked f ms = true) (omitted : List Key) :
    ModelsOver (VisibleIn f) (retained omitted f) (compress f omitted) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    exact verified_binary ok r (retained_mem.mp hr).1
  · intro r hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    unfold normalizedNegative
    split <;> exact Nat.le_refl _
  · intro a ha
    exact ⟨a,projection_forward ha,fun _ _ => rfl⟩
  · intro a ha
    exact ⟨_,projection_backward ok ha,fun _ h => install_visible h⟩

theorem reduce_after_exact (f ms : CNF Nat) (omitted : List Key) :
    AfterBoth f ms omitted ↔ After (reduce f ms omitted) ms omitted := by
  cases ok : checked f ms
  · simp [AfterBoth,reduce,ok]
  · simp only [reduce,ok,ite_true,AfterBoth]
    exact after_agrees_on_boundary (recognized_frame_models ok omitted) (checked_pin ok) (checked_scope ok) omitted

theorem compressed_size (f : CNF Nat) (omitted : List Key) :
    (compress f omitted).length ≤ (retained omitted f).length := by
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map]
  apply (List.length_filterMap_le _ _).trans
  exact (List.length_map ..).le.trans (List.length_filter_le _ _)

theorem reduced_size (f ms : CNF Nat) (omitted : List Key) :
    (reduce f ms omitted).length ≤ (retained omitted f).length := by
  cases supported : checked f ms
  · simp [reduce,supported]
  · simpa only [reduce,supported,ite_true] using compressed_size f omitted

#print axioms projection_forward
#print axioms projection_backward
#print axioms recognized_frame_models
#print axioms reduce_after_exact
#print axioms compressed_size
#print axioms reduced_size

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized
