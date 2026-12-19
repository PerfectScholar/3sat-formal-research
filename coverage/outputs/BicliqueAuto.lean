
import BicliqueBatch
import BicliqueCoverageCap

namespace CanonicalResidual.Coverage.BicliqueAuto

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit SemanticSupport
open BicliqueBatch

abbrev Edge := Nat × Nat

def key (u v : Nat) : Edge := if u ≤ v then (u,v) else (v,u)

def read (r : Clause Nat) : Option Edge :=
  match r with
  | [(u,false),(v,false)] => some (key u v)
  | _ => none

def saved (f : CNF Nat) : CNF Nat := f.filter (fun r => !(read r).isSome)
def keys (f : CNF Nat) : List Edge := f.filterMap read

def allowed (a : Nat → Bool) (e : Edge) : Prop := ¬ (a e.1 = true ∧ a e.2 = true)

private theorem key_allowed (a : Nat → Bool) (u v : Nat) :
    allowed a (key u v) ↔ a u = true → a v = false := by
  unfold key
  split <;> simp only [allowed,Bool.eq_false_iff] <;> tauto

theorem read_eval {r : Clause Nat} {e : Edge} (h : read r = some e) (a : Nat → Bool) :
    r.eval a = true ↔ allowed a e := by
  rcases r with _ | ⟨⟨u,b⟩,_ | ⟨⟨v,c⟩,_ | ⟨x,xs⟩⟩⟩
  · contradiction
  · cases b <;> contradiction
  · cases b <;> cases c <;> simp only [read,Option.some.injEq] at h
    all_goals first | contradiction | subst e
    rw [key_allowed]
    simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,beq_iff_eq,
      Bool.or_false,Bool.or_eq_true,Bool.eq_false_iff]
    tauto
  · cases b <;> cases c <;> contradiction

theorem source_eval (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (saved f).eval a = true ∧ ∀ e ∈ keys f, allowed a e := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun r hr => h r (List.mem_filter.mp hr).1,fun e he => ?_⟩
    obtain ⟨r,hr,paired⟩ := List.mem_filterMap.mp he
    exact (read_eval paired a).mp (h r hr)
  · rintro ⟨h,k⟩ r hr
    cases eq : read r with
    | none => exact h r (List.mem_filter.mpr ⟨hr,by simp [eq]⟩)
    | some e => exact (read_eval eq a).mpr (k e (List.mem_filterMap.mpr ⟨r,hr,eq⟩))

def edgeKeys (b : Lane) : List Edge :=
  b.1.flatMap fun l => b.2.map fun r => key l r

def allKeys (bs : List Lane) : List Edge := bs.flatMap edgeKeys

theorem model_keys (a : Nat → Bool) (bs : List Lane) :
    (∀ e ∈ allKeys bs, allowed a e) ↔ Safe a bs := by
  simp only [allKeys,edgeKeys,List.forall_mem_flatMap,List.forall_mem_map,key_allowed,Safe, BicliqueRelay.Separated]

def sameKeys (x y : List Edge) : Bool := x.all y.contains && y.all x.contains

private theorem sameKeys_exact {x y : List Edge} (check : sameKeys x y = true) :
    ∀ e, e ∈ x ↔ e ∈ y := by
  simp only [sameKeys,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at check
  exact fun e => ⟨check.1 e,check.2 e⟩

def endpoints (es : List Edge) : List Nat := (es.flatMap (fun e => [e.1,e.2])).dedup

def near (es : List Edge) (v : Nat) : List Nat :=
  (endpoints es).filter (fun w => es.contains (key v w))

def orient (u v : List Nat) : Lane :=
  if u.headD 0 ≤ v.headD 0 then (u,v) else (v,u)

/-- For an edge between parts A and B of a complete bipartite component,
the two neighborhoods recover exactly A and B. Canonical orientation and
dedup keep one proposal per recovered component. The audit below is mandatory. -/
def propose (es : List Edge) : List Lane :=
  (es.map (fun (u,v) => orient (near es v) (near es u))).dedup

def baseOf (f : CNF Nat) : Nat := f.vars.foldr max 0 + 1

def oldCheck (base : Nat) (bs : List Lane) : Bool :=
  bs.all (fun b => (ports b).all (fun v => decide (v < base)))

def boundCheck (g : CNF Nat) : Bool :=
  g.all (fun r => decide (r.length ≤ 3)) && g.vars.all (fun v => decide (g.vars.count v ≤ 3))

def audit (f : CNF Nat) (base : Nat) (bs : List Lane) (g : CNF Nat) : Bool :=
  sameKeys (keys f) (allKeys bs) &&
    f.vars.all (fun v => decide (v < base)) &&
    oldCheck base bs && boundCheck g

def make (f : CNF Nat) : Option (CNF Nat) :=
  let base := baseOf f
  let bs := propose (keys f)
  let g := saved f ++ routed base bs
  if audit f base bs g then some g else none

theorem audit_projection {f : CNF Nat} {base : Nat} {bs : List Lane}
    (ok : audit f base bs (saved f ++ routed base bs) = true) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool, (∀ v < base, b v = a v) ∧
      (saved f ++ routed base bs : CNF Nat).eval b = true := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,oldCheck] at ok
  obtain ⟨⟨⟨same,names⟩,old⟩,_⟩ := ok
  have scope : ∀ v ∈ (saved f).vars, v < base := by
    intro v hv
    obtain ⟨r,hr,p,hl⟩ := CNF.mem_vars.mp hv
    exact names v (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,p,hl⟩)
  rw [source_eval,← projection (saved f) base bs scope old,← model_keys]
  apply and_congr_right
  intro _
  exact ⟨fun h e he => h e ((sameKeys_exact same e).mpr he),
    fun h e he => h e ((sameKeys_exact same e).mp he)⟩

theorem checked_shape {g : CNF Nat} (ok : boundCheck g = true) : Shape (labeled g) := by
  simp only [boundCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  apply labeled_shape g ok.1
  intro v
  by_cases seen : v ∈ g.vars
  · exact ok.2 v seen
  · simp [List.count_eq_zero.mpr seen]

theorem make_correct {f g : CNF Nat} (hit : make f = some g) :
    Shape (labeled g) ∧
      ∀ a, f.eval a = true ↔ ∃ b : Nat → Bool, (∀ v < baseOf f, b v = a v) ∧ g.eval b = true := by
  let bs := propose (keys f)
  let out := saved f ++ routed (baseOf f) bs
  have eq : (if audit f (baseOf f) bs out then some out else none) = some g := hit
  by_cases h : audit f (baseOf f) bs out = true
  · have rewrite : out = g := by simpa [h] using eq
    subst g
    exact ⟨checked_shape (Bool.and_eq_true_iff.mp h).2,audit_projection h⟩
  · simp [h] at eq

theorem make_sat {f g : CNF Nat} (hit : make f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  have eq := (make_correct hit).2
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(eq b).mpr ⟨b,fun _ _ => rfl,hb⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,model⟩ := (eq a).mp ha
    exact ⟨b,model⟩

def solve (cap : Nat) (f : CNF Nat) : Option Bool :=
  (make f).bind (fun g => HallProbe.Induced.solveTrim cap (labeled g))

def normalizedSolve (cap : Nat) (f : CNF Nat) : Option Bool :=
  solve cap (ChoiceLearning.prepareThree 1 f)

theorem sound {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solve cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases e : make f with
  | none => simp [solve,e] at hit
  | some g =>
    have shape := (make_correct e).1
    have ans : HallProbe.Induced.solveTrim cap (labeled g) = some b := by simpa [solve,e] using hit
    rw [HallProbe.Induced.solveTrim_same shape,← HallProbe.solve_same shape] at ans
    exact ((HallProbe.solve_exact shape ans).trans (encode_exact g)).trans (make_sat e)

theorem normalized_sound {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : normalizedSolve cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (sound hit).trans (ChoiceLearning.prepareThree_exact 1 f)

theorem returns_iff (cap : Nat) (f : CNF Nat) :
    (∃ b, solve cap f = some b) ↔
      ∃ g, make f = some g ∧ within (labeled g) cap = true := by
  cases e : make f with
  | none => simp [solve,e]
  | some g =>
    have shape := (make_correct e).1
    simp only [solve,e,Option.bind_some,Option.some.injEq]
    rw [BicliqueRelay.core_returns_iff _ shape _]
    exact ⟨fun h => ⟨g,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩

end CanonicalResidual.Coverage.BicliqueAuto

#print axioms CanonicalResidual.Coverage.BicliqueAuto.normalized_sound
#print axioms CanonicalResidual.Coverage.BicliqueAuto.make_correct


