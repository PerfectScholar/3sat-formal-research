import ResidualFourChoiceRecodingElimination
import ResidualScopeGuardImplicationTableNative

/-! Apply a common compatible recoding to all tables and solve the joined
    binary clauses on the shared two-bit names. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM BoundaryStates
open PinSummary.ExteriorScope

private theorem summary_exact {V : Type} (names : List V) (completeNames : ∀ v, v ∈ names)
    (table : List (V → Bool)) (R : (V → Bool) → Prop)
    (models : ∀ a, a ∈ table ↔ R a) (closed : MajorityClosed R) (a : V → Bool) :
    (BinaryCoreSummary.summary table names).eval a = true ↔ R a := by
  constructor
  · intro yes
    let wanted := names.map fun v => (v,a v)
    have tests : PairTests R wanted := by
      intro few small sub
      classical
      by_contra missing
      let denied : Clause V := few.map fun l => (l.1,!l.2)
      have rejects (b : V → Bool) : denied.eval b = false ↔ Fits b few := by
        simp [denied,Clause.eval,List.any_map,Function.comp_def,Literal.eval,List.any_eq_false,Fits]
      have inCat : denied ∈ BinaryCoreSummary.catalog names :=
        (BinaryCoreSummary.catalog_spec ..).mpr ⟨by simpa [denied] using small,fun l _ => completeNames l.1⟩
      have learned : table.all (fun b => denied.eval b) = true := List.all_eq_true.mpr (by
        intro b used
        exact Bool.eq_true_of_not_eq_false (fun off => missing ⟨b,(models b).mp used,(rejects b).mp off⟩))
      have active := (CNF.eval_eq_true_iff ..).mp yes denied (List.mem_filter.mpr ⟨inCat,learned⟩)
      have fits : Fits a few := by
        intro l used
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp (sub l used)
        rfl
      exact Bool.false_ne_true (((rejects a).mpr fits).symm.trans active)
    obtain ⟨b,valid,agreement⟩ := extendFromPairTests R closed wanted tests
    have same : b = a := funext fun v => agreement (v,a v) (List.mem_map.mpr ⟨v,completeNames v,rfl⟩)
    exact same ▸ valid
  · intro model
    exact (CNF.eval_eq_true_iff ..).mpr (fun row used =>
      List.all_eq_true.mp (List.mem_filter.mp used).2 a ((models a).mpr model))

abbrev Port := Bool ⊕ Bool

def ports : List Port := [.inl false,.inl true,.inr false,.inr true]

private theorem mem_ports (v : Port) : v ∈ ports := by
  rcases v with (b | b) <;> cases b <;> simp [ports]

def bit (p : Choice) (j : Bool) : Bool := if j then p.2 else p.1

def pack (a b : Choice) : Port → Bool := Sum.elim (bit a) (bit b)
def left (a : Port → Bool) : Choice := (a (.inl false),a (.inl true))
def right (a : Port → Bool) : Choice := (a (.inr false),a (.inr true))

@[simp] theorem left_pack (a b : Choice) : left (pack a b) = a := rfl
@[simp] theorem right_pack (a b : Choice) : right (pack a b) = b := rfl

theorem pack_reads (a : Port → Bool) : pack (left a) (right a) = a := by
  funext i
  rcases i with (b | b) <;> cases b <;> rfl

private def localModel (R : Choice → Choice → Bool) (p q : Mode) (a : Port → Bool) : Prop :=
  R (decode p (left a)) (decode q (right a)) = true

private def localTable (R : Choice → Choice → Bool) (p q : Mode) : List (Port → Bool) :=
  choices.flatMap fun a => (choices.filter (fun b => R (decode p a) (decode q b))).map (pack a)

private theorem table_exact (R : Choice → Choice → Bool) (p q : Mode) (a : Port → Bool) :
    a ∈ localTable R p q ↔ localModel R p q a := by
  constructor
  · intro seen
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp seen
    obtain ⟨y,used,rfl⟩ := List.mem_map.mp hx
    simpa [localModel] using (List.mem_filter.mp used).2
  · intro yes
    exact List.mem_flatMap.mpr ⟨left a,mem_choices _,List.mem_map.mpr
      ⟨right a,List.mem_filter.mpr ⟨mem_choices _,yes⟩,pack_reads a⟩⟩

private theorem table_closed {R : Choice → Choice → Bool} {p q : Mode}
    (works : Compatible (fun a b => R a b = true) p q) : MajorityClosed (localModel R p q) := by
  intro a b c aOK bOK cOK
  exact (compatibility_recoded (fun a b => R a b = true) p q).mp works
    (left a) (left b) (left c) (right a) (right b) (right c) aOK bOK cOK

def localCNF (R : Choice → Choice → Bool) (p q : Mode) : CNF Port :=
  BinaryCoreSummary.summary (localTable R p q) ports

theorem localCNF_exact {R : Choice → Choice → Bool} {p q : Mode}
    (works : Compatible (fun a b => R a b = true) p q) (a : Port → Bool) :
    (localCNF R p q).eval a = true ↔ R (decode p (left a)) (decode q (right a)) = true :=
  summary_exact ports mem_ports _ _ (table_exact R p q) (table_closed works) a

theorem localCNF_width (R : Choice → Choice → Bool) (p q : Mode) :
    ∀ r ∈ localCNF R p q, r.length ≤ 2 := BinaryCoreSummary.summary_width _ _

theorem localCNF_count (R : Choice → Choice → Bool) (p q : Mode) :
    (localCNF R p q).length ≤ 73 := BinaryCoreSummary.summary_length _ _

def portName {n : Nat} (i j : Fin n) : Port → Fin n × Bool :=
  Sum.elim (fun b => (i,b)) (fun b => (j,b))

def combined {n : Nat} (edges : Edges n) (w : Fin n → Mode) : CNF (Fin n × Bool) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (localCNF (edges i j) (w i) (w j)).relabel (portName i j)

def original {n : Nat} (edges : Edges n) (a : Fin n → Choice) : Prop :=
  ∀ i j, edges i j (a i) (a j) = true

def recoding {n : Nat} (edges : Edges n) (w : Fin n → Mode) : Prop :=
  ∀ i j, Compatible (fun a b => edges i j a b = true) (w i) (w j)

def readSquare {n : Nat} (a : Fin n × Bool → Bool) (i : Fin n) : Choice :=
  (a (i,false),a (i,true))

private theorem eval_combined {n : Nat} {edges : Edges n} {w : Fin n → Mode}
    (works : recoding edges w) (a : Fin n × Bool → Bool) :
    (combined edges w).eval a = true ↔ original edges (fun i => decode (w i) (readSquare a i)) := by
  have endpoint (i j : Fin n) :
      ((localCNF (edges i j) (w i) (w j)).relabel (portName i j)).eval a = true ↔
        edges i j (decode (w i) (readSquare a i)) (decode (w j) (readSquare a j)) = true := by
    rw [CNF.eval_relabel,localCNF_exact (works i j)]
    rfl
  constructor
  · intro model i j
    apply (endpoint i j).mp
    exact (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨j,List.mem_finRange j,used⟩⟩))
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,_,more⟩ := List.mem_flatMap.mp used
    obtain ⟨j,_,seen⟩ := List.mem_flatMap.mp more
    exact (CNF.eval_eq_true_iff ..).mp ((endpoint i j).mpr (model i j)) r seen

theorem combined_exact {n : Nat} {edges : Edges n} {w : Fin n → Mode}
    (works : recoding edges w) :
    (combined edges w).Satisfiable ↔ ∃ a, original edges a := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(eval_combined works a).mp model⟩
  · rintro ⟨a,model⟩
    let assign (v : Fin n × Bool) := bit (encode (w v.1) (a v.1)) v.2
    refine ⟨assign,(eval_combined works assign).mpr ?_⟩
    have read_eq (i : Fin n) : readSquare assign i = encode (w i) (a i) := rfl
    simpa only [read_eq,decode_encode] using model

theorem combined_width {n : Nat} (edges : Edges n) (w : Fin n → Mode) :
    ∀ r ∈ combined edges w, r.length ≤ 2 := by
  intro r used
  obtain ⟨i,_,more⟩ := List.mem_flatMap.mp used
  obtain ⟨j,_,seen⟩ := List.mem_flatMap.mp more
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
  simpa [Clause.relabel] using localCNF_width _ _ _ s hs

private theorem flattenBound {A B : Type} (xs : List A) (f : A → List B) (cap : Nat)
    (fits : ∀ x ∈ xs, (f x).length ≤ cap) : (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add (fits x (by simp)) (ih (fun y h => fits y (by simp [h])))).trans_eq (Nat.add_comm ..)

theorem combined_count {n : Nat} (edges : Edges n) (w : Fin n → Mode) :
    (combined edges w).length ≤ n*(n*73) := by
  unfold combined
  have perRow (i : Fin n) : ((List.finRange n).flatMap fun j =>
      (localCNF (edges i j) (w i) (w j)).relabel (portName i j)).length ≤ n*73 := by
    simpa only [List.length_finRange] using flattenBound (List.finRange n) _ 73 (fun j _ => by
      simpa [CNF.relabel] using localCNF_count (edges i j) (w i) (w j))
  simpa only [List.length_finRange] using flattenBound (List.finRange n) _ (n*73) (fun i _ => perRow i)

def bitName {n : Nat} (v : Fin n × Bool) : Nat := 2*v.1.val + v.2.toNat

theorem bitName_injective (n : Nat) : Function.Injective (bitName (n := n)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  cases a <;> cases b <;> simp [bitName] at eq ⊢ <;>
    first | exact Fin.ext (by omega) | omega

def solveNumberedBinary (f : CNF Nat) : Bool := !(GuardImplicationTable.build f).1

theorem solveNumberedBinary_exact {f : CNF Nat} (binary : ∀ r ∈ f, r.length ≤ 2) :
    solveNumberedBinary f = true ↔ f.Satisfiable := by
  classical
  change (!GuardImplicationTable.conflict f (GuardImplicationTable.collect (GuardImplicationTable.graph f))) = true ↔ f.Satisfiable
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (GuardImplicationTable.conflict_exact binary)).trans not_not

theorem solveNumberedBinary_poly : ComputableInPolyTime solveNumberedBinary encCNF encBool :=
  ComputableInPolyTime.bool_not.comp GuardImplicationTable.build_poly.fst'

theorem recoding_recovered {n : Nat} {edges : Edges n} {w : Fin n → Mode}
    (found : recoverModes n (recodingNetwork edges) = some w) : recoding edges w := by
  have validModes := recoverModes_sound (recodingNetwork_closed edges) found
  intro i j
  simpa only [recodingNetwork,read_tabulate,compatibilityCheck_exact] using validModes.2 i j

def solveRecoded {n : Nat} (edges : Edges n) : Option Bool :=
  (recoverModes n (recodingNetwork edges)).map fun w =>
    solveNumberedBinary ((combined edges w).relabel bitName)

theorem solveRecoded_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveRecoded edges = some b) : b = true ↔ ∃ a, original edges a := by
  cases found : recoverModes n (recodingNetwork edges) with
  | none => simp [solveRecoded,found] at answer
  | some w =>
      have same : solveNumberedBinary ((combined edges w).relabel bitName) = b := by
        simpa [solveRecoded,found] using answer
      have width : ∀ r ∈ (combined edges w).relabel bitName, r.length ≤ 2 := by
        intro row used
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
        simpa [Clause.relabel] using combined_width edges w r hr
      rw [← same,solveNumberedBinary_exact width,CNF.satisfiable_relabel (bitName_injective n)]
      exact combined_exact (recoding_recovered found)

theorem solveRecoded_defined {n : Nat} (edges : Edges n) :
    (solveRecoded edges).isSome = true ↔ ∃ w, recoding edges w := by
  constructor
  · intro yes
    cases found : recoverModes n (recodingNetwork edges) with
    | none => simp [solveRecoded,found] at yes
    | some w => exact ⟨w,recoding_recovered found⟩
  · rintro ⟨w,works⟩
    have base : (recodingNetwork edges).permitsEmpty = true := rfl
    have validModes : valid (recodingNetwork edges) w :=
      ⟨base,fun i j => by simpa only [recodingNetwork,read_tabulate,compatibilityCheck_exact] using works i j⟩
    obtain ⟨u,found⟩ := recoverModes_complete (recodingNetwork_closed edges) w validModes
    simp [solveRecoded,found]

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

