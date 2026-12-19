import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyCoverage

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows)
open RetainedBoundary (merge Boundary)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def Supported (f : Formula) (h : List Nat) (a : Nat → Bool) : Prop :=
  ∀ r ∈ localRows f h, Mix a (RetainedBoundary.interior h r)

def HasAutarky (f : Formula) : Prop :=
  ∃ h : List Nat, ∃ a : Nat → Bool, (∃ x ∈ f.vars, x ∈ h) ∧ Supported f h a

theorem mixed_pair_iff (h : List Nat) (a : Nat → Bool) (r : Row) :
    Mix a (RetainedBoundary.interior h r) ↔
      (∃ l ∈ r, l.1 ∈ h ∧ l.eval a = true) ∧ (∃ l ∈ r, l.1 ∈ h ∧ l.eval a = false) := by
  simp only [Mix,Clause.eval_eq_true_iff,RetainedBoundary.interior,List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨p,⟨hp,inside⟩,good⟩,⟨n,⟨hn,inScope⟩,negative⟩⟩
    have positive : p.eval a = true := by simpa [Literal.eval] using good
    have negated : n.eval (fun x => !(a x)) = true := by simpa [Literal.eval] using negative
    rw [Literal.eval_complement] at negated
    exact ⟨⟨p,hp,inside,positive⟩,⟨n,hn,inScope,by simpa using negated⟩⟩
  · rintro ⟨⟨p,hp,inside,good⟩,⟨n,hn,inScope,negative⟩⟩
    have negated : n.eval (fun x => !(a x)) = true := by simp [negative]
    exact ⟨⟨p,⟨hp,inside⟩,by simpa [Literal.eval] using good⟩,
      ⟨n,⟨hn,inScope⟩,by simpa [Literal.eval] using negated⟩⟩

theorem subset_supported {f g : Formula} {h : List Nat} {a : Nat → Bool}
    (included : g ⊆ f) (valid : Supported f h a) : Supported g h a := by
  intro r used
  obtain ⟨listed,hit⟩ := List.mem_filter.mp used
  exact valid r (List.mem_filter.mpr ⟨included listed,hit⟩)

theorem supported_neutral {f : Formula} {h : List Nat} {a : Nat → Bool}
    (valid : Supported f h a) : PrefixAutarky.Neutral f h := by
  refine ⟨a,fun outer => (models_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨⟨p,hp,inside,good⟩,⟨n,hn,inScope,bad⟩⟩ := (mixed_pair_iff ..).mp (valid r used)
  have pos : p.eval (merge h outer a) = true := by simpa [Literal.eval,merge,inside] using good
  have neg : n.eval (merge h outer a) = false := by simpa [Literal.eval,merge,inScope] using bad
  have flipped : n.eval (fun x => !(merge h outer a x)) = true := by simp [neg]
  exact ⟨(Clause.eval_eq_true_iff ..).mpr ⟨p,hp,by simpa [Literal.eval] using pos⟩,
    (Clause.eval_eq_true_iff ..).mpr ⟨n,hn,by simpa [Literal.eval] using flipped⟩⟩

theorem supported_projects {f : Formula} {h : List Nat} {a : Nat → Bool}
    (valid : Supported f h a) (outer : Nat → Bool) :
    (TwoTerminal.outsideRows f h).evalNAE outer = true ↔ Boundary f h outer :=
  PrefixAutarky.erase_projects (supported_neutral valid) outer

def wire (u v z : Nat) : Formula := [[(u,true),(v,false),(z,true)],[(u,true),(v,false),(z,false)]]

theorem wire_exact (u v z : Nat) (a : Nat → Bool) : (wire u v z).evalNAE a = true ↔ a u = a v := by
  cases first : a u <;> cases second : a v <;> cases auxiliary : a z <;>
    simp [wire,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,first,second,auxiliary]

theorem wire_shape {u v z : Nat} (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    (wire u v z).IsExactThreeDistinct := by
  intro r used
  simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at used
  have distinct : [u,v,z].Nodup := by simp [uv,uz,vz]
  rcases used with rfl | rfl <;> exact ⟨rfl,distinct⟩

theorem wire_forces {u v z : Nat} {h : List Nat} {a : Nat → Bool}
    (valid : Supported (wire u v z) h a) (hit : u ∈ h ∨ v ∈ h ∨ z ∈ h) :
    u ∈ h ∧ v ∈ h ∧ a u = a v := by
  have each (s : Bool) : Mix a (RetainedBoundary.interior h [(u,true),(v,false),(z,s)]) := by
    apply valid
    apply TwoTerminal.mem_local.mpr
    constructor
    · cases s <;> simp [wire]
    · rcases hit with left | right | third
      · exact ⟨(u,true),by simp,left⟩
      · exact ⟨(v,false),by simp,right⟩
      · exact ⟨(z,s),by simp,third⟩
  have positive := each true
  have negative := each false
  by_cases hu : u ∈ h <;> by_cases hv : v ∈ h <;> by_cases hz : z ∈ h <;>
    cases pu : a u <;> cases pv : a v <;> cases pz : a z <;>
    simp [Mix,RetainedBoundary.interior,hu,hv,hz,Clause.eval_cons,Literal.eval,pu,pv,pz] at positive negative ⊢

#print axioms mixed_pair_iff
#print axioms supported_projects
#print axioms wire_exact
#print axioms wire_forces

end CanonicalResidual.NAE.LowOccurrence.NeutralWires
