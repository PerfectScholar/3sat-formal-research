import ResidualCommonBoundaryRelativeUnits
import ResidualCommonBoundaryUnitRouting

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeRouting

open Cslib.Logic.PL
open UnitRouting (Job rest tails surface admitted admitted_spec fit result mem_surface)

set_option maxHeartbeats 1300000

def binaryRest (p : Job) : CNF Nat := (rest p).filter fun r => decide (r.length ≤ 2)

def background (p : Job) : CNF Nat :=
  [p.2.1.negate] :: [p.2.2.negate] :: binaryRest p

def query (p : Job) : RelativeUnits.Query := ((background p,tails p),surface p)

def plan (p : Job) : Option (CNF Nat) :=
  if admitted p then (RelativeUnits.run (query p)).bind (fit p) else none

def repeated (p : Job) : Bool := decide (2 ≤ (group p.1 p.2).length)

def repeatedPlan (visitRepeated : Bool) (p : Job) : Option (CNF Nat) :=
  if repeated p == visitRepeated then plan p else none

def sharedScan (f : CNF Nat) : Option (CNF Nat) :=
  (keys f).findSome? (fun key => repeatedPlan true (f,key))

def scan (f : CNF Nat) : Option (CNF Nat) :=
  (sharedScan f).orElse (fun _ => (keys f).findSome? (fun key => repeatedPlan false (f,key)))

def offer (f : CNF Nat) : Option (CNF Nat) := scan (snapshot f).2

private theorem thin_background (p : Job) : RelativeUnits.Binary (background p) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | more
  · exact (by decide : 1 ≤ 2)
  · rcases List.mem_cons.mp more with rfl | used
    · exact (by decide : 1 ≤ 2)
    · exact of_decide_eq_true (List.mem_filter.mp used).2

private theorem negated_value (a : Nat → Bool) (l : Lit) (off : a l.1 ≠ l.2) :
    Literal.eval a l.negate = true := by
  rcases l with ⟨v,s⟩
  cases s <;> cases h : a v <;> simp_all [Literal.eval,Std.Sat.Literal.negate]

private theorem background_model {p : Job} {a : Nat → Bool} (outside : (rest p).eval a = true)
    (disabled : (pairRow p.2).eval a ≠ true) : (background p).eval a = true := by
  have off (l : Lit) (used : l ∈ pairRow p.2) : a l.1 ≠ l.2 := fun h =>
    disabled ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,h⟩)
  have one := negated_value a p.2.1 (off _ (by simp [pairRow]))
  have two := negated_value a p.2.2 (off _ (by simp [pairRow]))
  have short : (binaryRest p).eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
    (CNF.eval_eq_true_iff ..).mp outside r (List.mem_filter.mp hr).1)
  simp [background,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,one,two,short]

private theorem covers_context {p : Job} (ok : admitted p = true) :
    RelativeUnits.Interface (background p) (tails p) (surface p) := by
  have ⟨_,_,_,noL,noR⟩ := admitted_spec ok
  intro v fromB fromT
  obtain ⟨r,hr,sg,hl⟩ := CNF.mem_vars.mp fromB
  rcases List.mem_cons.mp hr with rfl | others
  · have eq : v = p.2.1.1 := congrArg Prod.fst (List.mem_singleton.mp hl)
    exact (noL (eq ▸ fromT)).elim
  · rcases List.mem_cons.mp others with rfl | retained
    · have eq : v = p.2.2.1 := congrArg Prod.fst (List.mem_singleton.mp hl)
      exact (noR (eq ▸ fromT)).elim
    · exact mem_surface.mpr ⟨fromT,CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp retained).1,sg,hl⟩⟩

theorem plan_exact {p : Job} {g : CNF Nat} (hit : plan p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool, p.1.eval b = true ∧
      ∀ v ∈ (rest p).vars ++ (pairRow p.2).map Prod.fst,b v = a v := by
  unfold plan at hit
  split at hit
  · rename_i ok
    obtain ⟨u,seen,chosen⟩ := Option.bind_eq_some_iff.mp hit
    unfold fit at chosen
    split at chosen
    · obtain rfl := Option.some.inj chosen
      obtain ⟨_,_,thin,_,_⟩ := admitted_spec ok
      have ruled := RelativeUnits.run_exact (thin_background p) thin (covers_context ok) seen
      exact UnitRouting.result_extends_relative ok (fun a outside disabled =>
        ruled.2 a (background_model outside disabled)) a
    · contradiction
  · contradiction

theorem plan_sat {p : Job} {g : CNF Nat} (hit : plan p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,model,_⟩ := (plan_exact hit a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(plan_exact hit a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

theorem plan_width {p : Job} {g : CNF Nat} (hit : plan p = some g)
    (width : ∀ r ∈ rest p,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  unfold plan at hit
  split at hit
  · rename_i ok
    obtain ⟨u,seen,chosen⟩ := Option.bind_eq_some_iff.mp hit
    unfold fit at chosen
    split at chosen
    · obtain rfl := Option.some.inj chosen
      obtain ⟨_,_,thin,_,_⟩ := admitted_spec ok
      have units := (RelativeUnits.run_exact (thin_background p) thin (covers_context ok) seen).1
      intro r hr
      exact (List.mem_append.mp hr).elim (width r) (WidthCriterion.attach_width (fun s used => (units s used).1) r)
    · contradiction
  · contradiction

theorem offer_sat {f g : CNF Nat} (hit : offer f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  have scanSat {p g : CNF Nat} {mode : Bool}
      (found : (keys p).findSome? (fun key => repeatedPlan mode (p,key)) = some g) :
      g.Satisfiable ↔ p.Satisfiable := by
    obtain ⟨_,k,_,_,selected,_⟩ := List.findSome?_eq_some_iff.mp found
    unfold repeatedPlan at selected
    split at selected
    · exact plan_sat selected
    · contradiction
  let p := (snapshot f).2
  have exact : g.Satisfiable ↔ p.Satisfiable := by
    cases shared : sharedScan p with
    | none =>
      have got : (keys p).findSome? (fun key => repeatedPlan false (p,key)) = some g := by
        have h : scan p = some g := hit
        simpa [scan,shared] using h
      exact scanSat got
    | some q =>
      have h : scan p = some g := hit
      have got : (keys p).findSome? (fun key => repeatedPlan true (p,key)) = some g := by
        have h0 : q = g := by simpa [scan,shared] using h
        exact h0 ▸ shared
      exact scanSat got
  exact exact.trans (UnitRouting.snapshot_sat f)

#print axioms plan_exact
#print axioms plan_sat
#print axioms plan_width
#print axioms offer_sat

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeRouting
