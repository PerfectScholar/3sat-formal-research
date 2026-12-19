import ResidualNAEQuadraticCliquePairBoundary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary

open Cslib.Logic.PL
open Iteration (Feasible evalInteger_exact)
open ComponentMinimum (IsMinimum Supported sumAnswers)

set_option maxHeartbeats 3300000

def localCost (clauses : Nat) (p : Key) (b : Bool) (xs : List Coupling) : Option Int :=
  let c := conditioned p b xs
  (Articulation.minimum clauses c.2).map (· - c.1)

theorem local_cost_exact {clauses : Nat} {p : Key} (apart : p.1 ≠ p.2) {b : Bool} {xs : List Coupling}
    {v : Int} (hit : localCost clauses p b xs = some v) : IsConditionalMinimum p b xs v := by
  let c := conditioned p b xs
  change (Articulation.minimum clauses c.2).map (· - c.1) = some v at hit
  cases found : Articulation.minimum clauses c.2 with
  | none => simp [found] at hit
  | some m =>
    have eq : m - c.1 = v := by simpa only [found,Option.map_some,Option.some.injEq] using hit
    have canon : Fixed.Canonical c.2 := Fixed.transport_canonical ..
    exact eq ▸ conditioned_minimum apart (Articulation.minimum_exact canon found)

def arm (clauses : Nat) (p : Key) (bs : Articulation.Blocks) (b : Bool) : Option Int :=
  sumAnswers (bs.map (localCost clauses p b))

theorem arm_exact {clauses : Nat} {p : Key} (apart : p.1 ≠ p.2) {xs : List Coupling} {b : Bool} {m : Int}
    (reply : arm clauses p (pieces p xs) b = some m) : IsConditionalMinimum p b xs m := by
  let bs := pieces p xs
  let answers := bs.map (localCost clauses p b)
  change sumAnswers answers = some m at reply
  have known : answers.all Option.isSome = true := by
    cases ok : answers.all Option.isSome
    · simp [sumAnswers,ok] at reply
    · rfl
  let cost (ys : List Coupling) := (localCost clauses p b ys).getD 0
  have each (ys : List Coupling) (used : ys ∈ bs) : IsConditionalMinimum p b ys (cost ys) := by
    have present := List.all_eq_true.mp known (localCost clauses p b ys) (List.mem_map_of_mem used)
    cases h : localCost clauses p b ys with
    | none => simp [h] at present
    | some v => simpa [cost,h] using local_cost_exact apart h
  have sum : (bs.map cost).sum = m := by
    have read := Option.some.inj (by simpa [sumAnswers,known] using reply)
    simpa only [answers,cost,List.map_map,Function.comp_def] using read
  exact sum ▸ conditional_sum apart each

def minimumOf (a b : Option Int) : Option Int := a.bind (fun u => b.map (min u))

def touchesInterior (p : Key) (ys : List Coupling) : Bool :=
  ys.any (fun r => internal p r.1.1 || internal p r.1.2)

def properSplit (p : Key) (bs : Articulation.Blocks) : Bool :=
  decide (1 < (bs.filter (touchesInterior p)).length)

def attempt (clauses : Nat) (xs : List Coupling) (p : Key) : Option Int :=
  let bs := pieces p xs
  if properSplit p bs then minimumOf (arm clauses p bs false) (arm clauses p bs true) else none

theorem attempt_exact {clauses : Nat} {p : Key} (apart : p.1 ≠ p.2) {xs : List Coupling} {m : Int}
    (got : attempt clauses xs p = some m) : IsMinimum xs m := by
  let bs := pieces p xs
  by_cases split : properSplit p bs = true
  · change (if properSplit p bs then minimumOf (arm clauses p bs false) (arm clauses p bs true) else none) = _ at got
    rw [ite_eq_left split] at got
    cases e₀ : arm clauses p bs false with
    | none => simp [minimumOf,e₀] at got
    | some u =>
      cases e₁ : arm clauses p bs true with
      | none => simp [minimumOf,e₀,e₁] at got
      | some v =>
        have eq : min u v = m := by simpa [minimumOf,e₀,e₁] using got
        exact eq ▸ minimum_of_two (arm_exact apart e₀) (arm_exact apart e₁)
  · simp [attempt,bs,split] at got

def candidates (xs : List Coupling) : List Key :=
  let names := liveNames xs
  names.flatMap (fun x => (names.filter (fun y => decide (x < y))).map (fun y => (x,y)))

theorem candidate_spec {xs : List Coupling} {p : Key} :
    p ∈ candidates xs ↔ p.1 ∈ liveNames xs ∧ p.2 ∈ liveNames xs ∧ p.1 < p.2 := by
  constructor
  · intro hit
    obtain ⟨x,hx,seen⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp seen
    subst p
    exact ⟨hx,(List.mem_filter.mp hy).1,of_decide_eq_true (List.mem_filter.mp hy).2⟩
  · rintro ⟨hx,hy,before⟩
    exact List.mem_flatMap.mpr ⟨p.1,hx,List.mem_map.mpr ⟨p.2,List.mem_filter.mpr ⟨hy,decide_eq_true before⟩,rfl⟩⟩

def search (clauses : Nat) (xs : List Coupling) : Option Int :=
  (candidates xs).findSome? (attempt clauses xs)

theorem search_exact {clauses : Nat} {xs : List Coupling} {m : Int} (got : search clauses xs = some m) :
    IsMinimum xs m := by
  obtain ⟨_,p,_,partition,picked,_⟩ := List.findSome?_eq_some_iff.mp got
  have seen : p ∈ candidates xs := by rw [partition]; exact List.mem_append_right _ List.mem_cons_self
  exact attempt_exact (Nat.ne_of_lt (candidate_spec.mp seen).2.2) picked

def Ready (p : Key) (xs : List Coupling) : Prop :=
  ∀ b ys, ys ∈ pieces p xs → ∀ zs ∈ Articulation.splitAll (conditioned p b ys).2, Supported zs

theorem attempt_total {clauses : Nat} {p : Key} {xs : List Coupling}
    (mass : absoluteMass xs ≤ 3*clauses) (split : properSplit p (pieces p xs) = true) (ready : Ready p xs) :
    ∃ m, attempt clauses xs p = some m := by
  let bs := pieces p xs
  have every (b : Bool) : ∃ v, arm clauses p bs b = some v := by
    let answers := bs.map (localCost clauses p b)
    have all : answers.all Option.isSome = true := by
      apply List.all_eq_true.mpr
      rintro _ hit
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hit
      let c := conditioned p b ys
      have canon : Fixed.Canonical c.2 := Fixed.transport_canonical ..
      have subMass : absoluteMass ys ≤ absoluteMass xs :=
        List.Sublist.sum_le_sum ((piece_sublist hy).map _) (fun _ _ => Nat.zero_le _)
      have condMass : absoluteMass c.2 ≤ absoluteMass ys := Budget.transport_edge_mass ..
      obtain ⟨v,hv⟩ := Articulation.minimum_total canon (condMass.trans (subMass.trans mass)) (ready b ys hy)
      change ((Articulation.minimum clauses c.2).map (· - c.1)).isSome = true
      simp [hv]
    exact ⟨(answers.map (·.getD 0)).sum,by change sumAnswers answers = _; simp [sumAnswers,all]⟩
  obtain ⟨u,e₀⟩ := every false
  obtain ⟨v,e₁⟩ := every true
  exact ⟨min u v,by simp [attempt,split,minimumOf,show arm clauses p (pieces p xs) false = some u from e₀,
    show arm clauses p (pieces p xs) true = some v from e₁]⟩

theorem search_total {clauses : Nat} {p : Key} {xs : List Coupling} (candidate : p ∈ candidates xs)
    (mass : absoluteMass xs ≤ 3*clauses) (split : properSplit p (pieces p xs) = true) (ready : Ready p xs) :
    ∃ m, search clauses xs = some m := by
  obtain ⟨v,hv⟩ := attempt_total mass split ready
  cases found : search clauses xs with
  | some m => exact ⟨m,rfl⟩
  | none =>
    have noneFound : attempt clauses xs p = none := List.findSome?_eq_none_iff.mp found p candidate
    simp [hv] at noneFound

def fast (clauses : Nat) (e : Energy) : Option Bool :=
  let c := Articulation.reduced e
  (search clauses c.2).map (fun v => decide (v ≤ c.1))

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (Articulation.fast clauses e).orElse (fun _ => (fast clauses e).orElse (fun _ => Bridge.run clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem fast_exact {clauses : Nat} {e : Energy} {ans : Bool} (reply : fast clauses e = some ans) :
    ans = true ↔ Feasible e := by
  let c := Articulation.reduced e
  change (search clauses c.2).map (fun v => decide (v ≤ c.1)) = some ans at reply
  cases hit : search clauses c.2 with
  | none => simp [hit] at reply
  | some m =>
    have verdict : decide (m ≤ c.1) = ans := Option.some.inj (by simpa only [hit,Option.map_some] using reply)
    obtain ⟨⟨a,minimum⟩,bound⟩ := search_exact hit
    have reducedExact : Feasible c ↔ Feasible e :=
      (Bridge.strip_exact (Fixed.normalize_canonical e)).trans (Budget.normalize_feasible e)
    rw [← verdict,decide_eq_true_eq,← reducedExact]
    constructor
    · intro le
      refine ⟨a,?_⟩
      rw [← evalInteger_exact,minimum]
      exact_mod_cast le
    · rintro ⟨b,ok⟩
      change energyCost b c.2 ≤ (c.1 : ℚ) at ok
      rw [← evalInteger_exact] at ok
      exact (bound b).trans (by exact_mod_cast ok)

theorem solve_exact {f : CNF Nat} {ans : Bool} (reply : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at reply
  | some e =>
    have accepted : run f.length e = some ans := by simpa [solve,source] using reply
    have decision : ans = true ↔ Feasible e := by
      cases first : Articulation.fast f.length e with
      | some out => exact Articulation.fast_exact (show Articulation.fast f.length e = some ans by simpa [run,first] using accepted)
      | none =>
        cases second : fast f.length e with
        | some out => exact fast_exact (show fast f.length e = some ans by simpa [run,first,second] using accepted)
        | none => exact Bridge.run_exact (by simpa [run,first,second] using accepted)
    exact decision.trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

theorem compiled_total {f : CNF Nat} {e : Energy} (source : compile f = some e) {p : Key}
    (candidate : p ∈ candidates (Articulation.reduced e).2)
    (split : properSplit p (pieces p (Articulation.reduced e).2) = true) (ready : Ready p (Articulation.reduced e).2) :
    ∃ b, fast f.length e = some b := by
  let c := Articulation.reduced e
  have share : absoluteMass c.2 ≤ absoluteMass (Budget.normalize e).2 :=
    List.Sublist.sum_le_sum ((Bridge.remaining_sublist _).map _) (fun _ _ => Nat.zero_le _)
  obtain ⟨m,found⟩ := search_total candidate (share.trans (Scaled.compiled_edge_mass source)) split ready
  refine ⟨decide (m ≤ c.1),?_⟩
  change (search f.length c.2).map (fun v => decide (v ≤ c.1)) = _
  rw [show search f.length c.2 = some m from found]
  rfl

#print axioms arm_exact
#print axioms attempt_exact
#print axioms search_exact
#print axioms compiled_total
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary
