import ResidualAffineDenialOrbitPairClosureSplit

/-! Keep refuted two-bit conditions as binary clauses. Across candidate
cuts they are accumulated in one 2-CNF, even when a cut is inconclusive. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseLearning (pin)
open AffineClauseVolume (cons_holds)
open PeriodQuotient (Good)

set_option maxHeartbeats 4300000
set_option maxRecDepth 22500

abbrev Scope := Nat × Nat
abbrev State := Bool × CNF Nat

def choices : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def clause (s : Scope) (bits : Bool × Bool) : Clause Nat := [(s.1,!bits.1),(s.2,!bits.2)]

def probe (p : Feedback.Input) (s : Scope) (bits : Bool × Bool) : Bool :=
  refutes (pinPair p s.1 s.2 bits.1 bits.2)

def emit (p : Feedback.Input) (s : Scope) (bits : Bool × Bool) : Option (Clause Nat) :=
  if probe p s bits then some (clause s bits) else none

def batch (p : Feedback.Input) (s : Scope) : CNF Nat := choices.filterMap (emit p s)

def orderedPairs (ns : List Nat) : List Scope :=
  ns.flatMap fun x => (ns.filter fun y => x < y).map fun y => (x,y)

theorem mem_orderedPairs {ns : List Nat} {x y : Nat} :
    (x,y) ∈ orderedPairs ns ↔ x ∈ ns ∧ y ∈ ns ∧ x < y := by
  constructor
  · intro h
    obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp rest
    have xv : v = x := congrArg Prod.fst eq
    have yw : w = y := congrArg Prod.snd eq
    subst v
    subst w
    exact ⟨hv,(List.mem_filter.mp hw).1,of_decide_eq_true (List.mem_filter.mp hw).2⟩
  · rintro ⟨hx,hy,lt⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true lt⟩,rfl⟩⟩

def scopes (p : Feedback.Input) : List Scope := orderedPairs (Feedback.names p)

def learned (p : Feedback.Input) : CNF Nat := (scopes p).flatMap (batch p)

theorem clause_false (s : Scope) (bits : Bool × Bool) (a : Assignment) :
    (clause s bits).eval a = false ↔ a s.1 = bits.1 ∧ a s.2 = bits.2 := by
  rcases s with ⟨x,y⟩
  rcases bits with ⟨b,c⟩
  cases xbit : a x <;> cases ybit : a y <;> cases b <;> cases c <;>
    simp [clause,Clause.eval_cons,Clause.eval_nil,Literal.eval,xbit,ybit]

theorem emitted {p : Feedback.Input} {s : Scope} {bits : Bool × Bool}
    (bad : probe p s bits = true) : clause s bits ∈ batch p s := by
  apply List.mem_filterMap.mpr
  refine ⟨bits,?_,by simp [emit,bad]⟩
  rcases bits with ⟨b,c⟩
  cases b <;> cases c <;> decide

attribute [local irreducible] probe in
private theorem emitted_from {p : Feedback.Input} {s : Scope} {c : Clause Nat}
    (used : c ∈ batch p s) : ∃ bits, probe p s bits = true ∧ c = clause s bits := by
  obtain ⟨bits,_,hit⟩ := List.mem_filterMap.mp used
  by_cases bad : probe p s bits = true
  · have someRow : some (clause s bits) = some c := by simpa only [emit,bad,ite_true] using hit
    exact ⟨bits,bad,(Option.some.inj someRow).symm⟩
  · have no : probe p s bits = false := Bool.eq_false_iff.mpr bad
    have empty : (none : Option (Clause Nat)) = some c := by
      simpa only [emit,no,Bool.false_eq_true,ite_false] using hit
    cases empty

theorem batch_width (p : Feedback.Input) (s : Scope) : ∀ c ∈ batch p s, c.length ≤ 2 := by
  intro c hc
  obtain ⟨bits,_,rfl⟩ := emitted_from hc
  exact le_rfl

theorem batch_sound {p : Feedback.Input} (shape : ∀ t ∈ p.2, Good t) (s : Scope)
    {a : Assignment} (model : Feedback.Models (Feedback.origin p) a) : (batch p s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨bits,failed,rfl⟩ := emitted_from used
  by_contra no
  obtain ⟨one,two⟩ := (clause_false s bits a).mp (Bool.eq_false_iff.mpr no)
  have pins : (CollectiveCover.conditioned (pinPair p s.1 s.2 bits.1 bits.2).1).Holds a := by
    change (CollectiveCover.conditioned
      (Feedback.bare (pin (s.1,bits.1) :: pin (s.2,bits.2) :: (Feedback.origin p).1))).Holds a
    rw [PairHull.bare_conditioned]
    exact (cons_holds ..).mpr ⟨one,(cons_holds ..).mpr ⟨two,model.1⟩⟩
  obtain ⟨t,ht,excluded⟩ := refutes_sound (p := pinPair p s.1 s.2 bits.1 bits.2) shape failed pins
  exact model.2 t ht excluded

theorem learned_width (p : Feedback.Input) : ∀ c ∈ learned p, c.length ≤ 2 := by
  intro c hc
  obtain ⟨s,_,fromS⟩ := List.mem_flatMap.mp hc
  exact batch_width p s c fromS

theorem learned_sound {p : Feedback.Input} (shape : ∀ t ∈ p.2, Good t)
    {a : Assignment} (model : Feedback.Models (Feedback.origin p) a) : (learned p).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨s,_,fromS⟩ := List.mem_flatMap.mp hc
  exact (CNF.eval_eq_true_iff ..).mp (batch_sound shape s model) c fromS

def dead (f : CNF Nat) : Bool := !TwoSAT.solve f

theorem dead_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 2) :
    dead f = true ↔ ¬ f.Satisfiable := by
  rw [← (TwoSAT.solve_eq_true_iff _).trans (and_iff_right width)]
  cases verdict : TwoSAT.solve f <;> simp [dead,verdict]

def tick (p : Feedback.Input) (state : State) (s : Scope) : State :=
  if state.1 then state else
    let new := batch p s
    if new.isEmpty then state else
      let joined := state.2 ++ new
      (dead joined,joined)

def scan (p : Feedback.Input) : State := (scopes p).foldl (tick p) (false,[])

def rejects (p : Feedback.Input) : Bool := (scan p).1

private theorem width_join {f g : CNF Nat} (wf : ∀ c ∈ f,c.length ≤ 2) (wg : ∀ c ∈ g,c.length ≤ 2) :
    ∀ c ∈ f ++ g,c.length ≤ 2 := by
  intro c h
  exact (List.mem_append.mp h).elim (wf c) (wg c)

private theorem pool_width (p : Feedback.Input) (todo : List Scope) :
    ∀ c ∈ todo.flatMap (batch p),c.length ≤ 2 := by
  intro c h
  obtain ⟨s,_,fromS⟩ := List.mem_flatMap.mp h
  exact batch_width p s c fromS

private theorem tick_active (p : Feedback.Input) {state : State} {s : Scope}
    (openState : state.1 = false) (consistent : state.1 = dead state.2) :
    tick p state s = (dead (state.2 ++ batch p s),state.2 ++ batch p s) := by
  unfold tick
  simp only [openState,Bool.false_eq_true,ite_false]
  split
  · rename_i empty
    have no := List.isEmpty_iff.mp empty
    rw [no,List.append_nil]
    exact Prod.ext consistent rfl
  · rfl

private theorem frozen (p : Feedback.Input) {state : State} (stop : state.1 = true) (todo : List Scope) :
    todo.foldl (tick p) state = state := by
  induction todo with
  | nil => rfl
  | cons s todo ih => simpa only [List.foldl_cons,tick,stop,ite_true] using ih

theorem fold_exact (p : Feedback.Input) (todo : List Scope) (state : State)
    (short : ∀ c ∈ state.2,c.length ≤ 2) (consistent : state.1 = dead state.2) :
    (todo.foldl (tick p) state).1 = dead (state.2 ++ todo.flatMap (batch p)) := by
  induction todo generalizing state with
  | nil => simpa using consistent
  | cons s todo ih =>
    cases flag : state.1 with
    | true =>
      rw [frozen p flag,flag]
      symm
      apply (dead_exact (width_join short (pool_width p _))).mpr
      have impossible : ¬ state.2.Satisfiable := (dead_exact short).mp (consistent.symm.trans flag)
      rintro ⟨a,ha⟩
      exact impossible ⟨a,(Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using ha)).1⟩
    | false =>
      rw [List.foldl_cons,tick_active p flag consistent,
        ih _ (width_join short (batch_width p s)) rfl,List.flatMap_cons,List.append_assoc]

theorem rejects_exact (p : Feedback.Input) : rejects p = true ↔ ¬ (learned p).Satisfiable := by
  have base : (false : Bool) = dead ([] : CNF Nat) := by decide +kernel
  change ((scopes p).foldl (tick p) (false,[])).1 = true ↔ _
  rw [fold_exact (state := (false,[])) _ _ (by simp) base]
  exact dead_exact (learned_width p)

theorem rejects_sound {p : Feedback.Input} (shape : ∀ t ∈ p.2, Good t) (hit : rejects p = true) :
    ¬ Survives p := by
  rintro ⟨a,fit,clear⟩
  exact (rejects_exact p).mp hit ⟨a,learned_sound shape ⟨fit,clear⟩⟩

theorem retains_split {p : Feedback.Input} (prior : findSplit p = true) : rejects p = true := by
  apply (rejects_exact p).mpr
  rintro ⟨a,model⟩
  obtain ⟨x,hx,seen⟩ := List.any_eq_true.mp prior
  obtain ⟨y,hy,both⟩ := List.any_eq_true.mp seen
  obtain ⟨less,failed⟩ := Bool.and_eq_true_iff.mp both
  have inScope : (x,y) ∈ scopes p := mem_orderedPairs.mpr ⟨hx,hy,of_decide_eq_true less⟩
  have failedCase : probe p (x,y) (a x,a y) = true := refutesPair_at failed _ _
  have inPool : clause (x,y) (a x,a y) ∈ learned p := List.mem_flatMap.mpr ⟨(x,y),inScope,emitted failedCase⟩
  have yes := (CNF.eval_eq_true_iff ..).mp model _ inPool
  have no := (clause_false (x,y) (a x,a y) a).mpr ⟨rfl,rfl⟩
  exact Bool.false_ne_true (no.symm.trans yes)

private theorem fold_rows_open (p : Feedback.Input) (todo : List Scope) (s : State)
    (consistent : s.1 = dead s.2) (quiet : (todo.foldl (tick p) s).1 = false) :
    (todo.foldl (tick p) s).2 = s.2 ++ todo.flatMap (batch p) := by
  induction todo generalizing s with
  | nil => simp
  | cons next rest ih =>
    cases flag : s.1 with
    | true =>
      rw [frozen p flag,flag] at quiet
      contradiction
    | false =>
      rw [List.foldl_cons,tick_active p flag consistent] at quiet ⊢
      rw [ih _ rfl quiet,List.flatMap_cons,List.append_assoc]

theorem scan_open_rows {p : Feedback.Input} (quiet : (scan p).1 = false) : (scan p).2 = learned p := by
  have consistent : (false : Bool) = dead ([] : CNF Nat) := by decide +kernel
  simpa only [scan,learned,List.nil_append] using fold_rows_open p (scopes p) (false,[]) consistent quiet

#print axioms scan_open_rows
#print axioms batch_sound
#print axioms fold_exact
#print axioms rejects_exact
#print axioms rejects_sound
#print axioms retains_split

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection
