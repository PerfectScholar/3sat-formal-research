import ResidualScopeQuadraticConditioning
import ResidualScopePairLiftNative
import ResidualNAESharedSelectorsNative

/-! Prepare the common moment equations and pair incidences once for every candidate row. -/
namespace CanonicalResidual.NAE.QuadraticMoments.PinCheck

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word)
open SharedSelectors (Lit)

abbrev PairNames := List (Nat × Nat)
abbrev Pins := List Lit
abbrev Prepared := XORSAT.System × PairNames

def rowPairs (r : Clause Nat) : PairNames :=
  let x := (r.getD 0 SharedSelectors.placeholder).1
  let y := (r.getD 1 SharedSelectors.placeholder).1
  let z := (r.getD 2 SharedSelectors.placeholder).1
  [(x,y),(x,z),(y,z)]

def prepare (f : CNF Nat) : Prepared := (equations f,(f.flatMap rowPairs).dedup)

def pin (v : Lit) : AffineEquation Nat := ⟨[atom v.1],v.2⟩

def product (v : Lit) (x : Nat) : AffineEquation Nat :=
  ⟨pair v.1 x :: (if v.2 then [atom x] else []),false⟩

def productIf (v : Lit) (x y : Nat) : XORSAT.System :=
  if x = v.1 then [product v y] else []

def demands (ps : PairNames) (v : Lit) : XORSAT.System :=
  pin v :: ps.flatMap (fun k => productIf v k.1 k.2 ++ productIf v k.2 k.1)

def conditioned (plan : Prepared) (xs : Pins) : XORSAT.System :=
  plan.1 ++ xs.flatMap (demands plan.2)

theorem product_exact (v : Lit) (x : Nat) (m : Nat → Bool) :
    (product v x).Holds m ↔ m (pair v.1 x) = (v.2 && m (atom x)) := by
  obtain ⟨v,b⟩ := v
  unfold product AffineEquation.Holds
  cases b <;> cases p : m (pair v x) <;> cases s : m (atom x) <;>
    simp [p,s] <;> decide

theorem conditioned_exact (plan : Prepared) (xs : Pins) (m : Nat → Bool) :
    (conditioned plan xs).Holds m ↔ plan.1.Holds m ∧
      ∀ v ∈ xs, m (atom v.1) = v.2 ∧
        (∀ k ∈ plan.2, (k.1 = v.1 → m (pair v.1 k.2) = (v.2 && m (atom k.2))) ∧
          (k.2 = v.1 → m (pair v.1 k.1) = (v.2 && m (atom k.1)))) := by
  simp only [conditioned,demands,AffineSystem.Holds,List.forall_mem_append,
    List.forall_mem_flatMap,List.forall_mem_cons]
  have unary (v : Lit) : (pin v).Holds m ↔ m (atom v.1) = v.2 := by
    simp [AffineEquation.Holds,pin]
  have when (v : Lit) (x y : Nat) :
      (∀ e ∈ productIf v x y, e.Holds m) ↔
        (x = v.1 → m (pair v.1 y) = (v.2 && m (atom y))) := by
    by_cases eq : x = v.1 <;> simp [productIf,eq,product_exact]
  simp only [unary,when]

def accepts (plan : Prepared) (xs : Pins) : Bool := XORSAT.solve (conditioned plan xs)

theorem accepts_anchored {plan : Prepared} {xs : Pins} {s : Finset Nat} {a m : Nat → Bool}
    (model : plan.1.Holds m) (anchored : Anchored s a m)
    (offered : ∀ v ∈ xs, v.1 ∈ s ∧ v.2 = a v.1) :
    accepts plan xs = true := by
  have compatible : (conditioned plan xs).Holds m := (conditioned_exact ..).mpr
    ⟨model,fun v hv => by
      obtain ⟨inScope,bit⟩ := offered v hv
      exact ⟨(anchored.1 _ inScope).trans bit.symm,fun k _ =>
        ⟨fun _ => by rw [bit]; exact anchored.2 _ inScope _,
          fun _ => by rw [bit]; exact anchored.2 _ inScope _⟩⟩⟩
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨m,compatible⟩

def tagPins (ns : List Nat) (w : Word) : Pins :=
  ns.map fun v => (2*v,value ns w v)

def dead (plan : Prepared) (ts : Tables) : Bool :=
  ts.any fun t => t.2.all fun w => !(accepts plan (tagPins t.1 w))

theorem dead_sound {f : CNF Nat} (width : SharedSelectors.widthCheck f = true)
    {ts : Tables} {a : Nat → Bool} (model : f.eval a = true) (readable : ScopeConsistency.Models ts a) :
    dead (prepare (SharedSelectors.compile f)) ts = false := by
  let b := SharedSelectors.extend a (SharedSelectors.keys f)
  have compiled : (SharedSelectors.compile f).evalNAE b = true := by
    rw [SharedSelectors.compile,ite_eq_left width]
    exact SharedSelectors.source_to_raw width model
  have eq : (prepare (SharedSelectors.compile f)).1.Holds (interpret b) :=
    (equations_exact (SharedSelectors.compile_width f) b).mpr compiled
  apply Bool.eq_false_iff.mpr
  intro reject
  obtain ⟨t,ht,all⟩ := List.any_eq_true.mp reject
  obtain ⟨w,hw,agree⟩ := readable t ht
  have accepted : accepts (prepare (SharedSelectors.compile f)) (tagPins t.1 w) = true := by
    refine accepts_anchored (s := (t.1.map (2* ·)).toFinset) eq
      (anchored_interpret (a := b) (fun _ _ => rfl)) ?_
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hu),
      (agree u hu).trans (SharedSelectors.extend_original a (SharedSelectors.keys f) u).symm⟩
  have impossible := List.all_eq_true.mp all w hw
  simp [accepted] at impossible

def tryPrepared (plan : Prepared) (f : CNF Nat) : Option Bool :=
  if XORSAT.solve plan.1 then
    if dead plan (ScopePairLift.lift (ScopeConsistency.tables f)) then some false else none
  else some false

def attempt (f : CNF Nat) : Option Bool :=
  if SharedSelectors.widthCheck f then tryPrepared (prepare (SharedSelectors.compile f)) f else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i width
    have shape : ∀ r ∈ f, r.length ≤ 3 := by simpa [SharedSelectors.widthCheck,List.all_eq_true] using width
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,model⟩
      have scopes := (ScopePairLift.lift_models _ a).mpr ((ScopeConsistency.tables_exact shape a).mpr model)
      have deadNo := dead_sound width model scopes
      have possible := (SharedSelectors.compile_exact f).mpr ⟨shape,a,model⟩
      have solved : XORSAT.solve (prepare (SharedSelectors.compile f)).1 = true := by
        obtain ⟨b,good⟩ := possible
        exact (XORSAT.solve_eq_true_iff _).mpr ⟨interpret b,
          (equations_exact (SharedSelectors.compile_width f) b).mpr good⟩
      simp only [tryPrepared,solved,ite_true,deadNo,Bool.false_eq_true,ite_false] at hit
      contradiction
    have negative : b = false := by
      unfold tryPrepared at hit
      split at hit <;> (try split at hit) <;> simp_all
    simp [negative,no]
  · contradiction

end CanonicalResidual.NAE.QuadraticMoments.PinCheck
