import ResidualChainResourceTicketQuotient

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)
open LiveDemand
open Hardness (ticket)

set_option maxHeartbeats 720000

attribute [local irreducible] HornPair.assignmentAt BinaryQuotient.edges

def substitution (f : CNF Nat) : SignedPropagationSubstitution.Substitution Nat :=
  HornPair.assignmentAt (image f) (BinaryQuotient.edges (image f))

def sourceMap (f : CNF Nat) : SignedPropagationSubstitution.Substitution Nat :=
  fun v => substitution f (ticket (Split.hub v,true))

private theorem live_in_image {f : CNF Nat} {u : Nat} (hu : u ∈ (core f).vars) : u ∈ (image f).vars := by
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hu
  exact CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp hc).1,b,hl⟩

theorem core_restores {f : CNF Nat} {u : Nat} (hu : u ∈ (core f).vars) {a : Nat → Bool}
    (model : (core f).eval a = true) : SignedPropagationSubstitution.restore (substitution f) a u = a u :=
  HornPair.assignmentAt_forced (live_in_image hu) (fun _ he => BinaryQuotient.edge_core_sound a model he)

private theorem related_bits (x d e k b : Bool)
    (same : signedValue x d = signedValue (signedValue x e) k) :
    signedValue b d = signedValue (signedValue b k) e := by
  cases x <;> cases d <;> cases e <;> cases k <;> cases b <;> simp_all [signedValue]

theorem rename_related {f : CNF Nat} (shape : f.IsExactThreeDistinct) {u v : Nat} {k : Bool}
    (hu : u ∈ (core f).vars) (hv : v ∈ (core f).vars)
    (forced : ∀ a, (core f).eval a = true → a u = signedValue (a v) k) (b : Bool) :
    SignedPropagationSubstitution.rename (substitution f) (u,b) = SignedPropagationSubstitution.rename (substitution f) (v,signedValue b k) := by
  let s := substitution f
  have sameRep : (s u).1 = (s v).1 := BinaryQuotient.shared_representative hu hv forced
  let a := lifted (fun _ => false)
  have model : (core f).eval a = true := core_model shape _
  have signed := forced a model
  rw [← core_restores hu model,← core_restores hv model] at signed
  change signedValue (a (s u).1) (s u).2 = signedValue (signedValue (a (s v).1) (s v).2) k at signed
  rw [sameRep] at signed
  apply Prod.ext
  · exact sameRep
  · exact related_bits _ _ _ _ _ signed

theorem rename_hub {f : CNF Nat} (shape : f.IsExactThreeDistinct) {v : Nat} (used : v ∈ f.vars)
    (b p : Bool) : SignedPropagationSubstitution.rename (substitution f) (ticket (Split.hub v,b),p) =
      SignedPropagationSubstitution.rename (sourceMap f) (v,signedValue p (!b)) := by
  cases b
  · obtain ⟨i,site⟩ := source_site used
    have names := (site_live site).1
    exact rename_related (k := true) shape (core_ticket names false) (core_ticket names true)
      (fun a model => (core_site_values site model).1) p
  · rfl

theorem rename_copy {f : CNF Nat} (shape : f.IsExactThreeDistinct) {i v : Nat} (site : (i,v) ∈ Split.sites f)
    (b p : Bool) : SignedPropagationSubstitution.rename (substitution f) (ticket (Split.copy i v,b),p) =
      SignedPropagationSubstitution.rename (sourceMap f) (v,signedValue p (!b)) := by
  have names := site_live site
  cases b
  · exact rename_related (k := true) shape (core_ticket names.2 false) (core_ticket names.1 true)
      (fun a model => (core_site_values site model).2.2) p
  · exact rename_related (k := false) shape (core_ticket names.2 true) (core_ticket names.1 true)
      (fun a model => (core_site_values site model).2.1) p

def sourceName (t : Nat) : Nat :=
  let v := (t/2).unpair.1
  if v % 2 == 0 then v/2 else (v/2).unpair.2

def flipped (t : Nat) : Bool := !((t/2).unpair.2 == 1)

private theorem lifted_eval (a : Nat → Bool) (t : Nat) : lifted a t = signedValue (a (sourceName t)) (flipped t) := by
  let v := (t/2).unpair.1
  have evalName : Split.lift a v = a (sourceName t) := by
    change (if v % 2 == 0 then a (v/2) else a ((v/2).unpair.2)) =
      a (if v % 2 == 0 then v/2 else (v/2).unpair.2)
    by_cases same : (v % 2 == 0) = true <;> simp [same]
  change (Split.lift a v == ((t/2).unpair.2 == 1)) = signedValue (a (sourceName t)) (!((t/2).unpair.2 == 1))
  rw [evalName]
  have eq (x b : Bool) : (x == b) = signedValue x (!b) := by cases x <;> cases b <;> rfl
  exact eq _ _

private theorem offsets_equal (x y : Bool) (h : signedValue (signedValue false x) y = false) : x = y := by
  cases x <;> cases y <;> simp_all [signedValue]

private theorem twice (x s : Bool) : signedValue (signedValue x s) s = x := by cases x <;> cases s <;> rfl

theorem source_rep_owner {f : CNF Nat} (shape : f.IsExactThreeDistinct) {v : Nat} (used : v ∈ f.vars) :
    sourceName (sourceMap f v).1 = v := by
  obtain ⟨i,site⟩ := source_site used
  have live := core_ticket (site_live site).1 true
  have agrees (a : Nat → Bool) : signedValue (signedValue (a (sourceName (sourceMap f v).1))
      (flipped (sourceMap f v).1)) (sourceMap f v).2 = a v := by
    have s := core_restores live (core_model shape a)
    change signedValue (lifted a (sourceMap f v).1) (sourceMap f v).2 = lifted a (ticket (Split.hub v,true)) at s
    rw [lifted_eval a (sourceMap f v).1] at s
    simpa [lifted,ticket_eval,Literal.eval,Split.lift_hub] using s
  have signs : flipped (sourceMap f v).1 = (sourceMap f v).2 := offsets_equal _ _ (agrees fun _ => false)
  have probe := agrees (fun x => decide (x = v))
  rw [signs] at probe
  simpa [twice] using probe

theorem source_rep_injective {f : CNF Nat} (shape : f.IsExactThreeDistinct) {u v : Nat}
    (hu : u ∈ f.vars) (hv : v ∈ f.vars) (same : (sourceMap f u).1 = (sourceMap f v).1) : u = v := by
  simpa only [source_rep_owner shape hu,source_rep_owner shape hv] using congrArg sourceName same

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient
