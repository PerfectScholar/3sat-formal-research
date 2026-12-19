import ResidualColourNeighbourhoodBoundaryNAEFanoBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources)
open ParityReach (Edge)
open SignedPropagationSubstitution (signedValue rewrite)

local notation "restore" => SignedPropagationSubstitution.restore
local notation "rename" => SignedPropagationSubstitution.rename

set_option maxRecDepth 19500
set_option maxHeartbeats 4200000

def edge (r : Row) : Option Edge :=
  match r with
  | [u,v] => some (u.1,v.1,u.2 == v.2)
  | _ => none

def binaryEdges (f : Formula) : List Edge := f.filterMap edge
def edges (f : Formula) : List Edge := binaryEdges f ++ Quotient.edges f

theorem binary_exact (a : Nat → Bool) (u v : Lit) :
    Mix a [u,v] ↔ (a u.1 ^^ a v.1) = (u.2 == v.2) := by
  rcases u with ⟨x,p⟩
  rcases v with ⟨y,q⟩
  cases p <;> cases q <;> cases ax : a x <;> cases ay : a y <;>
    simp [Mix,Literal.eval,Clause.eval_cons,ax,ay]

theorem binary_edge {f : Formula} {u v : Lit} (hit : [u,v] ∈ f) :
    (u.1,v.1,u.2 == v.2) ∈ edges f :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)

theorem binary_witness {f : Formula} {e : Edge} (hit : e ∈ binaryEdges f) :
    ∃ u v : Lit, [u,v] ∈ f ∧ e = (u.1,v.1,u.2 == v.2) := by
  obtain ⟨r,found,record⟩ := List.mem_filterMap.mp hit
  rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩
  all_goals try contradiction
  exact ⟨u,v,found,(Option.some.inj record).symm⟩

theorem edges_sound {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) :
    ∀ e ∈ edges f, (a e.1 ^^ a e.2.1) = e.2.2 := by
  intro e hit
  rcases List.mem_append.mp hit with binary | paired
  · obtain ⟨u,v,found,rfl⟩ := binary_witness binary
    exact (binary_exact a u v).mp ((models_iff ..).mp model _ found)
  · exact Quotient.edges_sound model e paired

theorem edges_live {f : Formula} {e : Edge} (hit : e ∈ edges f) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars := by
  rcases List.mem_append.mp hit with binary | paired
  · obtain ⟨u,v,found,rfl⟩ := binary_witness binary
    exact ⟨CNF.mem_vars.mpr ⟨_,found,u.2,by simp⟩,CNF.mem_vars.mpr ⟨_,found,v.2,by simp⟩⟩
  · exact ⟨(Quotient.edges_live paired).1,(Quotient.edges_live paired).2.1⟩

def consistent (f : Formula) : Bool := XORSAT.solve (Quotient.paritySystem (edges f))
def assignment (f : Formula) : Nat → Nat × Bool := HornPair.assignmentAt f (edges f)
def compact (f : Formula) : Formula := normalize (HornPair.quotientWith f (edges f))
def prepareWith (f : Formula) (es : List Edge) : Formula :=
  if XORSAT.solve (Quotient.paritySystem es) then normalize (HornPair.quotientWith f es) else [[]]
def prepare (f : Formula) : Formula := prepareWith f (edges f)

theorem prepare_eq (f : Formula) : prepare f = (if consistent f then compact f else [[]]) := rfl

theorem consistent_of_model {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) :
    consistent f = true :=
  (XORSAT.solve_eq_true_iff _).mpr ⟨a,(Quotient.parity_exact ..).mpr (edges_sound model)⟩

theorem restore_edges {f : Formula} (ok : consistent f = true) (a : Nat → Bool) :
    ∀ e ∈ edges f, (restore (assignment f) a e.1 ^^ restore (assignment f) a e.2.1) = e.2.2 :=
  Quotient.restore_edges_with ok (fun _ hit => edges_live hit) a

theorem compact_projects (f : Formula) (a : Nat → Bool) :
    (compact f).evalNAE a = true ↔ f.evalNAE (restore (assignment f) a) = true :=
  Quotient.compact_projects_with f (edges f) a

theorem prepare_projects (f : Formula) (a : Nat → Bool) :
    (prepare f).evalNAE a = true ↔ f.evalNAE (restore (assignment f) a) = true := by
  cases ok : consistent f
  · have no : f.evalNAE (restore (assignment f) a) ≠ true := fun yes => by
      have pass := consistent_of_model yes
      rw [ok] at pass
      contradiction
    exact iff_of_false (by simp [prepare_eq,ok,CNF.evalNAE,CNF.eval_cons,Clause.eval_nil]) no
  · simpa [prepare_eq,ok] using compact_projects f a

theorem prepare_sat (f : Formula) : (prepare f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(prepare_projects f a).mp model⟩
  · rintro ⟨a,model⟩
    have lifted := CNF.evalNAE_congr (φ := f)
      (fun _ used => HornPair.assignmentAt_forced used (edges_sound model))
    exact ⟨a,(prepare_projects f a).mpr (lifted.trans model)⟩

private theorem flip_signs : ∀ f g a b : Bool,
    (signedValue false f ^^ signedValue false g) = (a == b) →
      signedValue b g = !(signedValue a f) := by decide

theorem binary_erased {f : Formula} {u v : Lit} (ok : consistent f = true) (row : [u,v] ∈ f) :
    SignedPropagationSubstitution.tautology ([u,v].map (rename (assignment f))) = true := by
  have used := binary_edge row
  have same := HornPair.same_representative used (edges_live used).1
  have offsets := restore_edges ok (fun _ => false) _ used
  have opposite : rename (assignment f) v = PropagationRepair.opposite (rename (assignment f) u) := by
    apply Prod.ext
    · exact same.symm
    · exact flip_signs _ _ u.2 v.2 offsets
  apply List.any_eq_true.mpr
  refine ⟨rename (assignment f) u,by simp,List.contains_iff_mem.mpr ?_⟩
  rw [← opposite]
  simp

private theorem quotient_resources (f : Formula) (es : List Edge) :
    Resources f (HornPair.quotientWith f es) := by
  have same : (CNF.vars (f.map (fun r : Row => r.map (rename (HornPair.assignmentAt f es))))).length =
      f.vars.length := by
    simp only [CNF.length_vars,List.map_map,Function.comp_def,List.length_map]
  refine ⟨SignedPropagationSubstitution.rewrite_length _ _,?_,HornPair.quotientWith_names f es⟩
  unfold HornPair.quotientWith rewrite
  exact ((List.filter_sublist.flatten.map Prod.fst).length_le).trans same.le

theorem prepare_resources (f : Formula) : Resources f (prepare f) := by
  rw [prepare_eq]
  split
  · have old := quotient_resources f (edges f)
    have new := Quotient.Closure.normalize_resources (HornPair.quotientWith f (edges f))
    exact ⟨new.rows.trans old.rows,new.literals.trans old.literals,fun _ used => old.names (new.names used)⟩
  · rename_i no
    have nonempty : f ≠ [] := by
      rintro rfl
      exact no (consistent_of_model (a := fun _ => false) rfl)
    exact ⟨List.length_pos_iff.mpr nonempty,Nat.zero_le _,fun _ used => by simp [vars_cons,vars_nil] at used⟩

theorem binary_strict_rows {f : Formula} {u v : Lit} (ok : consistent f = true) (row : [u,v] ∈ f) :
    (prepare f).length < f.length := by
  let mapped := f.map (fun r => r.map (rename (assignment f)))
  have hit : [u,v].map (rename (assignment f)) ∈ mapped := List.mem_map_of_mem row
  have smaller : (mapped.filter (fun r => !(SignedPropagationSubstitution.tautology r))).length < mapped.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,hit,by rw [binary_erased ok row]; decide⟩
  rw [prepare_eq,ite_eq_left ok]
  refine (Quotient.Closure.normalize_resources _).rows.trans_lt ?_
  change (mapped.filter (fun r => !(SignedPropagationSubstitution.tautology r))).length < f.length
  simpa only [mapped,List.length_map] using smaller

theorem prepare_strict_names {f : Formula} {u v : Nat} {b : Bool}
    (hit : (u,v,b) ∈ edges f) (apart : u ≠ v) :
    (prepare f).numVars < f.numVars := by
  obtain ⟨left,right⟩ := edges_live hit
  have dropped := HornPair.quotientWith_strict hit left right apart
  rw [prepare_eq]
  split
  · apply Nat.lt_of_le_of_lt _ dropped
    exact Finset.card_le_card (fun _ used => List.mem_toFinset.mpr
      ((Quotient.Closure.normalize_resources _).names (List.mem_toFinset.mp used)))
  · simpa [CNF.numVars,vars_cons,vars_nil] using Nat.zero_lt_of_lt dropped

def measure (f : Formula) : Nat := f.length + f.numVars

theorem names_not_growing {f g : Formula} (charged : Resources f g) : g.numVars ≤ f.numVars :=
  Finset.card_le_card (fun _ used => List.mem_toFinset.mpr (charged.names (List.mem_toFinset.mp used)))

theorem prepare_strict {f : Formula} (found : edges f ≠ []) :
    measure (prepare f) < measure f := by
  obtain ⟨⟨u,v,b⟩,hit⟩ := List.exists_mem_of_ne_nil _ found
  have charge := prepare_resources f
  by_cases apart : u = v
  · cases ok : consistent f
    · have live := (edges_live hit).1
      have pos : 0 < f.numVars := Finset.card_pos.mpr ⟨u,List.mem_toFinset.mpr live⟩
      have emptyNames : (prepare f).numVars = 0 := by simp [prepare_eq,ok,CNF.numVars,vars_cons,vars_nil]
      have rows := charge.rows
      unfold measure
      omega
    · rcases List.mem_append.mp hit with binary | paired
      · obtain ⟨a,c,row,_⟩ := binary_witness binary
        have less := binary_strict_rows ok row
        have noMore := names_not_growing charge
        unfold measure
        omega
      · exact ((Quotient.edges_live paired).2.2 apart).elim
  · have less := prepare_strict_names hit apart
    unfold measure
    have := charge.rows
    omega

#print axioms binary_exact
#print axioms edges_sound
#print axioms restore_edges
#print axioms prepare_projects
#print axioms prepare_sat
#print axioms binary_erased
#print axioms prepare_resources
#print axioms prepare_strict

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ParityClosure
