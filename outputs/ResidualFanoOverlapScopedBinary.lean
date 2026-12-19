import ResidualFanoOverlapOppositePairClosureNative
import ResidualTernaryControlBoundaryWideNative
import BinaryCoreBarrier

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
open Projection (packet inside triangles equations)
open Feedback (Base good_frame)
open SemanticJointPivot (Binary)

set_option maxHeartbeats 1750000

def scope (p : Located) : List Nat := p.2 :: inside p.1

def branch (p : Located × Bool) : CNF Nat := [(p.1.2,p.2)] :: binaryBody (p.1.1,p.2)

def block (p : Located) : Block := (branch (p,false),branch (p,true))

def query (q : CNF Nat × Located) : Boundary.Query := ((q.1,block q.2),scope q.2)

def inspect (q : CNF Nat × Located) : Option (CNF Nat) := Boundary.Wide.inspect (query q)

def fragment (q : CNF Nat × Located) : CNF Nat := (inspect q).getD (packet q.2.1)

def fragments (q : CNF Nat × List Located) : CNF Nat := q.2.flatMap fun p => fragment (q.1,p)

def compile (q : Base) : CNF Nat :=
  let f := frame q
  f ++ fragments (HornHull.binaryPart f,q.2)

def prepare (f : CNF Nat) : CNF Nat :=
  let sites := catalog f
  compile (exterior (f,sites),locate sites)

def decidePrepared (f : CNF Nat) : Option Bool :=
  if ClauseMinimum.narrow f then some (TwoSAT.solve f) else OppositePair.Closure.solve f

def solve (f : CNF Nat) : Option Bool := decidePrepared (prepare f)

theorem scope_length (p : Located) : (scope p).length = 5 := rfl

theorem branch_binary (p : Located) (b : Bool) : Binary (branch (p,b)) := by
  intro r seen
  rcases List.mem_cons.mp seen with rfl | rows
  · exact Nat.le_succ 1
  · exact binaryBody_width rows

theorem branch_eval (p : Located) (b : Bool) (a : Nat → Bool) :
    (branch (p,b)).eval a = true ↔ a p.2 = b ∧ (binaryBody (p.1,b)).eval a = true := by
  simp only [branch,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Literal.eval_eq_true_iff]

theorem model_exact (p : Located) (a : Nat → Bool) :
    Model (block p) a ↔ (binaryBody (p.1,a p.2)).eval a = true := by
  cases b : a p.2 <;> simp [Model,block,branch_eval,b]

theorem model_packet {p : Located} {a : Nat → Bool} (agree : a p.2 = a (anchor p.1))
    (ports : (equations p.1).eval a = true) :
    Model (block p) a ↔ (packet p.1).eval a = true := by
  rw [model_exact,agree,binaryBody_exact,packet_pairs,ports]
  simp

private theorem triangle_inside {s : Site} {t : Triple} (h : t ∈ triangles s) :
    t.2.1 ∈ inside s ∧ t.2.2 ∈ inside s := by
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inside]

private theorem branch_scope {p : Located} {b : Bool} {v : Nat} (h : v ∈ (branch (p,b)).vars) :
    v ∈ scope p := by
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp h
  rcases List.mem_cons.mp hr with rfl | other
  · have same := (Prod.mk.inj (List.mem_singleton.mp hl)).1
    simp [scope,same]
  · obtain ⟨t,used,rfl⟩ := List.mem_map.mp other
    have name := triangle_inside used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with first | last
    · exact List.mem_cons_of_mem _ ((Prod.mk.inj first).1 ▸ name.1)
    · exact List.mem_cons_of_mem _ ((Prod.mk.inj last).1 ▸ name.2)

theorem model_agrees {p : Located} {a b : Nat → Bool}
    (same : ∀ v ∈ scope p, a v = b v) : Model (block p) a ↔ Model (block p) b := by
  have eq (phase : Bool) : (branch (p,phase)).eval a = (branch (p,phase)).eval b :=
    CNF.eval_congr (fun _ h => same _ (branch_scope h))
  change (branch (p,false)).eval a = true ∨ (branch (p,true)).eval a = true ↔
    (branch (p,false)).eval b = true ∨ (branch (p,true)).eval b = true
  rw [eq false,eq true]

theorem projection_on_frame {q : Base} {p : Located} (seen : p ∈ q.2) {a : Nat → Bool}
    (base : (frame q).eval a = true) :
    Boundary.Wide.Projection (query (HornHull.binaryPart (frame q),p)) a ↔ (packet p.1).eval a = true := by
  obtain ⟨agree,ports⟩ := frame_has_tie base seen
  constructor
  · rintro ⟨t,_,yes,same⟩
    exact (model_packet agree ports).mp ((model_agrees (p := p) same).mp yes)
  · intro yes
    have bin : (HornHull.binaryPart (frame q)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mp hr).1)
    exact ⟨a,bin,(model_packet agree ports).mpr yes,fun _ _ => rfl⟩

theorem inspect_output {q : CNF Nat × Located} {g : CNF Nat} (ok : inspect q = some g) :
    ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ scope q.2 := by
  have shape : g = Boundary.message (query q) := Boundary.Wide.inspect_message ok
  rw [shape]
  exact fun r hr => Boundary.message_spec hr

theorem inspect_row_bound {q : CNF Nat × Located} {g : CNF Nat} (ok : inspect q = some g) :
    g.length ≤ 111 := by
  rw [Boundary.Wide.inspect_message (q := query q) ok]
  have sub : (Boundary.message (query q)).Sublist (BinaryCoreSummary.catalog (scope q.2)) :=
    List.filter_sublist
  have h := sub.length_le
  rw [BinaryCoreSummary.catalog_length,scope_length] at h
  exact h

theorem inspect_iff_binary {q : CNF Nat × Located} (width : Binary q.1) :
    (inspect q).isSome = true ↔ ∃ g : CNF Nat, Binary g ∧
      ∀ a, g.eval a = true ↔ Boundary.Wide.Projection (query q) a :=
  Boundary.Wide.inspect_iff_binary width (branch_binary q.2 false) (branch_binary q.2 true)

theorem fragment_exact {q : Base} {p : Located} (seen : p ∈ q.2) {a : Nat → Bool}
    (kept : (frame q).eval a = true) :
    (fragment (HornHull.binaryPart (frame q),p)).eval a = true ↔ (packet p.1).eval a = true := by
  unfold fragment
  cases h : inspect (HornHull.binaryPart (frame q),p) with
  | none => rfl
  | some g =>
    have linked : g.eval a = true ↔ Boundary.Wide.Projection (query (HornHull.binaryPart (frame q),p)) a :=
      Boundary.Wide.inspect_exact (Obstruction.binary_width (frame q))
        (branch_binary p false) (branch_binary p true) h a
    exact linked.trans (projection_on_frame seen kept)

theorem compile_exact (outer : CNF Nat) (sites : List Site) (a : Nat → Bool) :
    (compile (outer,locate sites)).eval a = true ↔
      outer.eval a = true ∧ ∀ s ∈ sites,(packet s).eval a = true := by
  simp only [compile,CNF.eval_append,Bool.and_eq_true,fragments,CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨base,found⟩
    have exterior := base
    change (outer ++ (locate sites).flatMap tie).eval a = true at exterior
    rw [CNF.eval_append,Bool.and_eq_true] at exterior
    refine ⟨exterior.1,?_⟩
    intro s hs
    let p : Located := (s,Batch.representative (network sites) (anchor s))
    have used : p ∈ locate sites := located_iff.mpr ⟨hs,rfl⟩
    exact (fragment_exact used base).mp (found p used)
  · rintro ⟨exterior,models⟩
    have kept := good_frame exterior models
    exact ⟨kept,fun p hp => (fragment_exact hp kept).mpr (models _ (located_iff.mp hp).1)⟩

theorem compile_binary {q : Base} (outside : Binary q.1)
    (covered : ∀ p ∈ q.2,(inspect (HornHull.binaryPart (frame q),p)).isSome = true) :
    Binary (compile q) := by
  intro r found
  rcases List.mem_append.mp found with base | new
  · rcases List.mem_append.mp base with ext | ties
    · exact outside _ ext
    · obtain ⟨_,_,hr⟩ := List.mem_flatMap.mp ties
      exact tie_width hr
  · obtain ⟨p,used,hr⟩ := List.mem_flatMap.mp new
    have isSome := covered p used
    change r ∈ fragment (HornHull.binaryPart (frame q),p) at hr
    cases h : inspect (HornHull.binaryPart (frame q),p) with
    | none => simp [h] at isSome
    | some g => exact (inspect_output h r (by simpa only [fragment,h,Option.getD_some] using hr)).1

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (compile_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem decidePrepared_exact {f : CNF Nat} {b : Bool} (hit : decidePrepared f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases narrow : ClauseMinimum.narrow f = true
  · have exactDecision : SignedPacket.decideNarrow f = some b := by
      simpa [decidePrepared,SignedPacket.decideNarrow,narrow] using hit
    exact SignedPacket.decideNarrow_exact exactDecision
  · exact OppositePair.Closure.solve_exact (by simpa [decidePrepared,narrow] using hit)

theorem decidePrepared_binary {f : CNF Nat} (short : Binary f) :
    decidePrepared f = some (TwoSAT.solve f) := by
  simp [decidePrepared,(ClauseMinimum.narrow_exact _).mpr short]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decidePrepared_exact hit).trans (prepare_sat f)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.ScopedBinary
