import ResidualSignedIncidenceProjection
import ResidualPrivatePairComponent

/-! Connect the signed-owner matching criterion used by the projection to the
component edge-budget theorem. The two signs of a name must both have owners. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.ComponentCount

open Cslib.Logic.PL
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched)

set_option maxRecDepth 8100
set_option maxHeartbeats 5400000

def BothOwners (f : CNF Nat) (ns : Names) : Prop :=
  ∀ x ∈ ns,∀ bit : Bool,∃ r ∈ f,(x,bit) ∈ r

private theorem crosses {V : Type} {arc : V → V → Prop} {v w : V}
    (route : Relation.ReflTransGen arc v w) (inside : V → Prop) (first : inside v) (last : ¬ inside w) :
    ∃ x y,inside x ∧ ¬ inside y ∧ arc x y := by
  classical
  induction route with
  | refl => exact (last first).elim
  | @tail u w _ step ih =>
    by_cases here : inside u
    · exact ⟨u,w,here,last,step⟩
    · exact ih here

theorem matched_iff_count {f : CNF Nat} {ns : Names} (owners : ConsistentOwners f ns)
    (both : BothOwners f ns) (connected : Component.Connected f ns) :
    matched (board f ns) = true ↔ f.dedup.length ≤ ns.dedup.length := by
  classical
  let V := ↥f.toFinset
  let E := ↥ns.toFinset
  let vertex (r : Row) (used : r ∈ f) : V := ⟨r,List.mem_toFinset.mpr used⟩
  let edge (x : Nat) (used : x ∈ ns) : E := ⟨x,List.mem_toFinset.mpr used⟩
  have hits (e : E) (bit : Bool) : ∃ r ∈ f,(e.val,bit) ∈ r := both e.val (List.mem_toFinset.mp e.property) bit
  let endpoint (e : E) (bit : Bool) : V := vertex (Classical.choose (hits e bit)) (Classical.choose_spec (hits e bit)).1
  let pos := fun e : E => endpoint e true
  let neg := fun e : E => endpoint e false
  have valid (e : E) (bit : Bool) (r : V) : endpoint e bit = r ↔ (e.val,bit) ∈ r.val := by
    have onOwner : (e.val,bit) ∈ (endpoint e bit).val := (Classical.choose_spec (hits e bit)).2
    constructor
    · exact fun eq => eq ▸ onOwner
    · intro found
      exact Subtype.ext (owners (e.val,bit) (List.mem_toFinset.mp e.property) _
        (List.mem_toFinset.mp (endpoint e bit).property) _ (List.mem_toFinset.mp r.property) onOwner found)
  let arc (r s : V) : Prop := ∃ e : E,(pos e = r ∧ neg e = s) ∨ (neg e = r ∧ pos e = s)
  have liftRoute {r s : Row} (route : Relation.ReflTransGen (Component.link f ns) r s)
      (hr : r ∈ f) (hs : s ∈ f) : Relation.ReflTransGen arc (vertex r hr) (vertex s hs) := by
    induction route with
    | refl => exact .refl
    | @tail t s _ step ih =>
      obtain ⟨ht,hs',⟨x,bit⟩,onS,inScope,onT⟩ := step
      apply (ih ht).tail
      let e := edge x inScope
      refine ⟨e,?_⟩
      cases bit
      · exact .inl ⟨(valid e true _).mpr onT,(valid e false _).mpr onS⟩
      · exact .inr ⟨(valid e false _).mpr onT,(valid e true _).mpr onS⟩
  have conn : PrivatePairComponent.Connected pos neg := by
    intro s nonempty proper
    obtain ⟨r,on⟩ := nonempty
    have outside : ∃ t : V,t ∉ s := by
      by_contra no
      apply proper
      exact Finset.eq_univ_of_forall fun t => by_contra fun miss => no ⟨t,miss⟩
    obtain ⟨t,out⟩ := outside
    have route : Relation.ReflTransGen arc r t := liftRoute
      (connected r.val (List.mem_toFinset.mp r.property) t.val (List.mem_toFinset.mp t.property))
      (List.mem_toFinset.mp r.property) (List.mem_toFinset.mp t.property)
    obtain ⟨x,y,here,away,⟨e,dir⟩⟩ := crosses route (· ∈ s) on out
    exact ⟨e,dir.elim (fun h => .inl ⟨h.1.symm ▸ here,h.2.symm ▸ away⟩)
      (fun h => .inr ⟨h.1.symm ▸ here,h.2.symm ▸ away⟩)⟩
  have match_cover : matched (board f ns) = true ↔ PrivatePairComponent.Covered pos neg (fun _ => false) := by
    constructor
    · intro yes
      obtain ⟨a,_,supplies⟩ := matching_lift yes (fun _ => false)
      refine ⟨fun e => a e.val,fun r => .inr ?_⟩
      obtain ⟨⟨x,b⟩,on,hidden,satisfied⟩ := supplies r.val (List.mem_toFinset.mp r.property)
      let e := edge x hidden
      have here : endpoint e b = r := (valid e b r).mpr on
      exact ⟨e,by change (if a x then pos e else neg e) = r; rw [satisfied]; cases b <;> exact here⟩
    · rintro ⟨choice,knows⟩
      let a (x : Nat) := if h : x ∈ ns then choice (edge x h) else false
      apply matching_of_internal_model (b := a) owners
      intro r used
      obtain ⟨e,placed⟩ := (knows (vertex r used)).resolve_left Bool.false_ne_true
      have inside := List.mem_toFinset.mp e.property
      have outcome : a e.val = choice e := by simp [a,inside,edge]
      have onRow : endpoint e (choice e) = vertex r used := by
        cases picked : choice e <;> simpa [picked,pos,neg] using placed
      exact ⟨(e.val,choice e),(valid _ _ _).mp onRow,inside,outcome⟩
  have rows : Fintype.card V = f.dedup.length := by
    rw [Fintype.card_coe,← List.toFinset_card_of_nodup (List.nodup_dedup f)]
    have same : f.toFinset = f.dedup.toFinset := by ext r; simp
    rw [same]
  have names : Fintype.card E = ns.dedup.length := by
    rw [Fintype.card_coe,← List.toFinset_card_of_nodup (List.nodup_dedup ns)]
    have same : ns.toFinset = ns.dedup.toFinset := by ext x; simp
    rw [same]
  rw [match_cover,PrivatePairComponent.covered_iff conn (fun _ => false),rows,names]
  simp

def project (f : CNF Nat) (ns : Names) : CNF Nat :=
  if f.dedup.length ≤ ns.dedup.length then [] else [Component.exteriorClause f ns]

theorem project_eq {f : CNF Nat} {ns : Names} (owners : ConsistentOwners f ns)
    (both : BothOwners f ns) (connected : Component.Connected f ns) : project f ns = Component.project f ns := by
  simp only [project,Component.project,matched_iff_count owners both connected]

theorem project_exact {f : CNF Nat} {ns : Names} (owners : ConsistentOwners f ns)
    (both : BothOwners f ns) (connected : Component.Connected f ns) (a : Nat → Bool) :
    (project f ns).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧ f.eval b = true := by
  rw [project_eq owners both connected]
  exact Component.project_exact owners connected a

end CanonicalResidual.TwoTerminal.SignedIncidence.ComponentCount
