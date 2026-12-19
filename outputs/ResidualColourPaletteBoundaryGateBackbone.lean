import ResidualColourPaletteBoundaryGateTwoPorts
import ResidualBinaryFrameSharedProjectionNative
import ResidualHornPairNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open Interface (Names)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Bank := TwoPorts.Bank
abbrev Oracle := GuardImplicationTable.Oracle
abbrev Datum := Option Bool × Literal Nat
abbrev Table := List (Nat × Datum)
abbrev Scope := Oracle × Names
abbrev View := Option Bool × Literal Nat

def related (o : Oracle) (x : Nat) (r : Literal Nat) : Bool :=
  GuardImplicationTable.precedes o (x,true) r && GuardImplicationTable.precedes o r (x,true)

def equivalent (o : Oracle) (x y : Nat) : Bool :=
  related o x (y,true) || related o x (y,false)

def representative (q : Scope × Nat) : Literal Nat :=
  ((q.1.2.find? fun y => equivalent q.1.1 q.2 y).map
    (fun y => (y,related q.1.1 q.2 (y,true)))).getD (q.2,true)

def choose (q : Scope × Nat) : Datum :=
  if clauseCheck q.1.1 [(q.2,true)] then (some true,(q.2,true))
  else if clauseCheck q.1.1 [(q.2,false)] then (some false,(q.2,true))
  else (none,representative q)

def entries (q : Scope) : Table := q.2.map fun x => (x,choose (q,x))

def lookup (q : Table × Nat) : Datum :=
  ((q.1.find? fun e => e.1 == q.2).map Prod.snd).getD (none,(q.2,true))

def restore (t : Table) (a : Nat → Bool) (x : Nat) : Bool :=
  let d := lookup (t,x)
  d.1.getD (d.2.eval a)

def view (q : Table × Literal Nat) : View :=
  let d := lookup (q.1,q.2.1)
  (d.1.map (· == q.2.2),if q.2.2 then d.2 else flip d.2)

def residual (ls : List View) : Option (Clause Nat) :=
  if ls.any (fun v => v.1 == some true) then none
  else some ((ls.filter fun v => !v.1.isSome).map Prod.snd).dedup

def row (q : Table × Clause Nat) : Option (Clause Nat) :=
  residual (q.2.map fun l => view (q.1,l))

def rewrite (q : Table × CNF Nat) : CNF Nat :=
  (q.2.filterMap fun c => row (q.1,c)).filter
    (fun c => !SignedPropagationSubstitution.tautology c)

def short (c : Clause Nat) : Bool := decide (c.length ≤ 2)

def binary (b : Bank) : CNF Nat := b.flatten.filter short

def splitRows (b : Bank) : Bank := binary b :: b.map (fun f => f.filter (fun c => !short c))

def scope (b : Bank) : Scope :=
  (GuardImplicationTable.build (binary b),CNF.distinctVars b.flatten)

def contractWith (b : Bank × Scope) : Bank :=
  splitRows (b.1.map fun f => rewrite (entries b.2,f))

def contract (b : Bank) : Bank := contractWith (b,scope b)

def runBank (b : Bank) : Option Bool :=
  let core := scope b
  if core.1.1 then some false else TwoPorts.solveBank (contractWith (b,core))

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem related_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (x : Nat) (r : Literal Nat) :
    related (GuardImplicationTable.build f) x r = true ↔
      ∀ a,f.eval a = true → a x = r.eval a := by
  simp only [related,Bool.and_eq_true,GuardImplicationTable.precedes_exact thin,GuardAnchorOrder.Precedes]
  constructor
  · rintro ⟨forward,back⟩ a ha
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact forward a ha ((Literal.eval_eq_true_iff ..).mpr h)
    · intro h
      exact (Literal.eval_eq_true_iff ..).mp (back a ha h)
  · intro all
    exact ⟨fun a ha hit => (all a ha).symm.trans ((Literal.eval_eq_true_iff ..).mp hit),
      fun a ha hit => (Literal.eval_eq_true_iff ..).mpr ((all a ha).trans hit)⟩

theorem equivalent_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (x y : Nat) :
    equivalent (GuardImplicationTable.build f) x y = true ↔
      (∀ a,f.eval a = true → a x = a y) ∨
      (∀ a,f.eval a = true → a x = !a y) := by
  have on (a : Nat → Bool) : Literal.eval a (y,true) = a y := by
    cases h : a y <;> simp [Literal.eval,h]
  have off (a : Nat → Bool) : Literal.eval a (y,false) = !a y := by
    cases h : a y <;> simp [Literal.eval,h]
  simp only [equivalent,Bool.or_eq_true,related_exact thin,on,off]

private theorem alias_sound {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (ns : Names) (x : Nat)
    {a : Nat → Bool} (model : f.eval a = true) :
    a x = (representative ((GuardImplicationTable.build f,ns),x)).eval a := by
  unfold representative
  dsimp only
  cases hit : ns.find? (fun y => equivalent (GuardImplicationTable.build f) x y) with
  | none => simp [Literal.eval]
  | some y =>
    have compatible := List.find?_some hit
    change equivalent (GuardImplicationTable.build f) x y = true at compatible
    by_cases positive : related (GuardImplicationTable.build f) x (y,true) = true
    · simpa [positive] using (related_exact thin x (y,true)).mp positive a model
    · have negative : related (GuardImplicationTable.build f) x (y,false) = true :=
        (Bool.or_eq_true_iff.mp compatible).resolve_left positive
      simpa [Bool.eq_false_iff.mpr positive] using (related_exact thin x (y,false)).mp negative a model

theorem choose_fixed_exact {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (consistent : f.Satisfiable)
    (ns : Names) (x : Nat) (s : Bool) :
    (choose ((GuardImplicationTable.build f,ns),x)).1 = some s ↔
      ∀ a,f.eval a = true → a x = s := by
  have check (b : Bool) : clauseCheck (GuardImplicationTable.build f) [(x,b)] = true ↔
      ∀ a,f.eval a = true → a x = b := by
    rw [clauseCheck_exact thin [(x,b)] (Nat.le_succ 1)]
    simp [Clause.eval_cons,Literal.eval]
  rcases consistent with ⟨w,model⟩
  unfold choose
  split
  · rename_i high
    have forced := (check true).mp high
    cases s
    · exact ⟨(fun no => by cases no),fun wrong => Bool.noConfusion ((forced w model).symm.trans (wrong w model))⟩
    · exact ⟨fun _ => forced,fun _ => rfl⟩
  · rename_i notHigh
    split
    · rename_i low
      have forced := (check false).mp low
      cases s
      · exact ⟨fun _ => forced,fun _ => rfl⟩
      · exact ⟨(fun no => by cases no),fun yes => (notHigh ((check true).mpr yes)).elim⟩
    · rename_i notLow
      constructor
      · intro nope
        cases nope
      · cases s
        · exact fun yes => (notLow ((check false).mpr yes)).elim
        · exact fun yes => (notHigh ((check true).mpr yes)).elim

private theorem choose_sound {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (ns : Names) (x : Nat)
    {a : Nat → Bool} (model : f.eval a = true) :
    let d := choose ((GuardImplicationTable.build f,ns),x)
    a x = d.1.getD (d.2.eval a) := by
  unfold choose
  split
  · rename_i high
    have yes := (clauseCheck_exact thin [(x,true)] (Nat.le_succ 1)).mp high a model
    simpa [Clause.eval_cons,Literal.eval] using yes
  · split
    · rename_i low
      have yes := (clauseCheck_exact thin [(x,false)] (Nat.le_succ 1)).mp low a model
      simpa [Clause.eval_cons,Literal.eval] using yes
    · exact alias_sound thin ns x model

theorem restore_model {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (ns : Names) {a : Nat → Bool}
    (model : f.eval a = true) : restore (entries (GuardImplicationTable.build f,ns)) a = a := by
  funext x
  let t := entries (GuardImplicationTable.build f,ns)
  change restore t a x = a x
  unfold restore lookup
  cases found : t.find? (fun e => e.1 == x) with
  | none => simp [Literal.eval]
  | some e =>
    have used := List.mem_of_find?_eq_some found
    have check : (e.1 == x) = true := List.find?_some (p := fun e : Nat × Datum => e.1 == x) found
    have name := beq_iff_eq.mp check
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp used
    change y = x at name
    subst y
    exact (choose_sound thin ns x model).symm

private theorem view_exact (t : Table) (a : Nat → Bool) (l : Literal Nat) :
    let v := view (t,l)
    v.1.getD (v.2.eval a) = l.eval (restore t a) := by
  rcases l with ⟨x,s⟩
  unfold view restore
  rcases hit : lookup (t,x) with ⟨c,⟨y,b⟩⟩
  cases c <;> cases s <;> cases h : a y <;> cases b <;> simp [Literal.eval,flip,h,hit]

private theorem residual_exact (items : List View) (a : Nat → Bool) :
    ((residual items).elim true (Clause.eval a)) = (items.any fun v => v.1.getD (v.2.eval a)) := by
  unfold residual
  split
  · rename_i yes
    obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp yes
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun _ => List.any_eq_true.mpr ⟨v,hv,?_⟩,fun _ => rfl⟩
    simp [beq_iff_eq.mp hit]
  · rename_i no
    rw [Option.elim_some, Bool.eq_iff_iff, Clause.eval_eq_true_iff,List.any_eq_true]
    constructor
    · rintro ⟨l,hl,test⟩
      obtain ⟨v,both,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
      obtain ⟨seen,undetermined⟩ := List.mem_filter.mp both
      refine ⟨v,seen,?_⟩
      cases vv : v.1
      · exact (Literal.eval_eq_true_iff ..).mpr test
      · simp [vv] at undetermined
    · rintro ⟨v,seen,test⟩
      have empty : v.1 = none := by
        cases h : v.1 with
        | none => rfl
        | some b =>
          cases b
          · simp [h] at test
          · exact (no (List.any_eq_true.mpr ⟨v,seen,by simp [h]⟩)).elim
      exact ⟨v.2,List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,by simp [empty]⟩)),
        (Literal.eval_eq_true_iff ..).mp (by simpa only [empty,Option.getD_none] using test)⟩

private theorem row_exact (t : Table) (c : Clause Nat) (a : Nat → Bool) :
    ((row (t,c)).elim true (Clause.eval a)) = c.eval (restore t a) := by
  rw [row,residual_exact]
  simp only [List.any_map,Function.comp_def,view_exact,Clause.eval]

theorem rewrite_exact (t : Table) (f : CNF Nat) (a : Nat → Bool) :
    (rewrite (t,f)).eval a = f.eval (restore t a) := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro observed c hc
    have eq := row_exact t c a
    cases mark : row (t,c) with
    | none => simpa only [mark,Option.elim_none] using eq.symm
    | some r =>
      have keep : r ∈ f.filterMap (fun c => row (t,c)) := List.mem_filterMap.mpr ⟨c,hc,mark⟩
      have h : r.eval a = true := by
        by_cases taut : SignedPropagationSubstitution.tautology r = true
        · exact SignedPropagationSubstitution.tautology_true r a taut
        · exact observed r (List.mem_filter.mpr ⟨keep,by simp [Bool.eq_false_iff.mpr taut]⟩)
      exact eq.symm.trans (by simpa only [mark,Option.elim_some] using h)
  · intro observed c hc
    obtain ⟨raw,seen,same⟩ := List.mem_filterMap.mp (List.mem_filter.mp hc).1
    simpa only [same,Option.elim_some] using (row_exact t raw a).trans (observed raw seen)

private theorem split_exact (b : Bank) (a : Nat → Bool) :
    CNF.eval a (splitRows b).flatten = CNF.eval a b.flatten := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro checks c hc
    by_cases small : short c = true
    · have first : c ∈ binary b := List.mem_filter.mpr ⟨hc,small⟩
      exact checks c (List.mem_flatten.mpr ⟨binary b,List.mem_cons_self,first⟩)
    · obtain ⟨f,hf,used⟩ := List.mem_flatten.mp hc
      have passes : c ∈ f.filter (fun c => !short c) := List.mem_filter.mpr ⟨used,by simp [Bool.eq_false_iff.mpr small]⟩
      exact checks c (List.mem_flatten.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hf),passes⟩)
  · intro checks c hc
    obtain ⟨f,hf,used⟩ := List.mem_flatten.mp hc
    rcases List.mem_cons.mp hf with rfl | tail
    · exact checks c (List.mem_filter.mp used).1
    · obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp tail
      exact checks c (List.mem_flatten.mpr ⟨raw,hr,(List.mem_filter.mp used).1⟩)

theorem contract_exact (b : Bank) (a : Nat → Bool) :
    CNF.eval a (contract b).flatten = CNF.eval (restore (entries (scope b)) a) b.flatten := by
  unfold contract contractWith
  rw [split_exact,List.flatten_eq_flatMap]
  simp only [List.flatMap_map]
  rw [Bool.eq_iff_iff,CNF.eval_flatMap_eq_true_iff]
  rw [show b.flatten = b.flatMap id from List.flatten_eq_flatMap]
  simp only [CNF.eval_flatMap_eq_true_iff,id_eq,rewrite_exact]

private theorem binary_thin (b : Bank) : ∀ c ∈ binary b,c.length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem contract_sat (b : Bank) : CNF.Satisfiable (contract b).flatten ↔ CNF.Satisfiable b.flatten := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(contract_exact b a).symm.trans model⟩
  · rintro ⟨a,model⟩
    have core : (binary b).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1)
    refine ⟨a,?_⟩
    rw [contract_exact,show restore (entries (scope b)) a = a from restore_model (binary_thin b) _ core]
    exact model

theorem run_bank_exact {b : Bank} {r : Bool} (found : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  unfold runBank at found
  dsimp only at found
  split at found
  · rename_i contradiction
    cases found
    have unsat : ¬ (binary b).Satisfiable :=
      (GuardImplicationTable.conflict_exact (binary_thin b)).mp contradiction
    refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨a,model⟩
    exact (unsat ⟨a,(CNF.eval_eq_true_iff ..).mpr
      (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1)⟩).elim
  · exact (TwoPorts.solve_bank_exact found).trans (contract_sat b)

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,built,decided⟩ := Option.bind_eq_some_iff.mp found
  exact (run_bank_exact decided).trans (Leaves.compile_exact built)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone
