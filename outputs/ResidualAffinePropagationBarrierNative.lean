import ResidualAffinePropagationGuardBarrier
import ResidualAffineScopeNative
import ResidualAffineUnitPropagationNative
import PvsNPNativeBridge
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Eqn encSystem encEqn)
open AffineDenialFusion (Query encQuery)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIndexed := encPair encRow encUnary

theorem original_poly : ComputableInPolyTime original encNat encNat :=
  binary_add' (binary_mul' (const 4) id') (const 4)

theorem selector_poly (k : Nat) :
    ComputableInPolyTime (fun p : Clause Nat × Nat => selector p.2 k) encIndexed encNat :=
  binary_add' (binary_add' (binary_mul' (const 4) (unary_to_binary.comp (snd encRow encUnary))) (const k)) (const 1)

theorem pickLiteral_poly (k : Nat) :
    ComputableInPolyTime (fun c : Clause Nat => pickLiteral c k) encRow encLit := by
  let defLit : Literal Nat := (0,true)
  have inRange := unary_lt' (const k) (length_list encLit)
  have atIndex := listGetDWithInput (id' (encIn := encRow)) (const k) defLit
  have atHead := headD (encA := encLit) (encL := encRow) defLit
  refine (inRange.ite atIndex atHead).of_enc_eq fun c => ?_
  by_cases h : k < c.length
  · simp [pickLiteral,h]
  · simp [pickLiteral,h,defLit]

private theorem row_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => row p.2) encIndexed encEqn := by
  have vars := cons' (selector_poly 0) (cons' (selector_poly 1) (cons' (selector_poly 2) (const ([] : List Nat))))
  exact encAffineEquation_mk_polyTime encNat vars (const true)

theorem link_poly (k : Nat) : ComputableInPolyTime (fun p => link p k) encIndexed encRow := by
  have l := (pickLiteral_poly k).comp (fst encRow encUnary)
  have renamed := ((original_poly.comp (fst encNat encBool)).prod (snd encNat encBool)).comp l
  exact cons' ((selector_poly k).prod (const false)) (cons' renamed (const ([] : Clause Nat)))

theorem encode_poly : ComputableInPolyTime encode encCNF encQuery := by
  have indexed := zipIdx encRow
  have list := cons' (link_poly 0) (cons' (link_poly 1) (cons' (link_poly 2) (const ([] : CNF Nat))))
  exact ((map row_poly).comp indexed).prod (flatMapWithInput (f := fun (_ : CNF Nat) p => links p) indexed
    (list.comp (snd encCNF encIndexed)))

def admissible (f : CNF Nat) : Bool := f.all fun c => decide (0 < c.length ∧ c.length ≤ 3)

theorem admissible_iff (f : CNF Nat) : admissible f = true ↔ ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3 := by
  simp [admissible,List.all_eq_true]

theorem admissible_poly : ComputableInPolyTime admissible encCNF encBool := by
  let size := length_list encLit
  have test : ComputableInPolyTime (fun c : Clause Nat => decide (0 < c.length ∧ c.length ≤ 3)) encRow encBool :=
    (bool_and' (unary_lt' (const 0) size) (unary_le' size (const 3))).of_enc_eq
      (fun c => by simp)
  exact allWithInput (test := fun (_ : CNF Nat) c => decide (0 < c.length ∧ c.length ≤ 3))
    id' (test.comp (snd encCNF encRow))

def prepare (f : CNF Nat) : Query := if admissible f then encode f else bad

theorem prepare_poly : ComputableInPolyTime prepare encCNF encQuery := admissible_poly.ite encode_poly (const bad)

theorem prepare_exact (f : CNF Nat) : AffineClauseVolume.Satisfiable (prepare f) ↔ f ∈ ThreeSAT := by
  by_cases h : admissible f = true
  · have bounds := (admissible_iff f).mp h
    have width : ∀ c ∈ f, c.length ≤ 3 := fun c hc => (bounds c hc).2
    change AffineClauseVolume.Satisfiable (prepare f) ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
    rw [prepare,ite_eq_left h,sat_iff f bounds]
    exact (and_iff_right width).symm
  · have no : f ∉ ThreeSAT := by
      rintro ⟨short,⟨a,sat⟩⟩
      apply h
      exact (admissible_iff f).mpr fun c hc => ⟨by
        cases c with
        | nil => have wrong := (CNF.eval_eq_true_iff ..).mp sat [] hc; simp at wrong
        | cons => simp,short c hc⟩
    simp [prepare,h,bad_unsat,no]

structure FixedFeatures (q : Query) : Prop where
  rows : ∀ e ∈ q.1, e.vars.length = 3
  disjoint : q.1.Pairwise (fun e d => ∀ v ∈ e.vars, v ∉ d.vars)
  binary : ∀ c ∈ q.2, c.length = 2
  stopped : AffineUnitPropagation.step q = q
  fresh : Fresh q
  board : XORSAT.Satisfiable q.1

abbrev FixedInput := {q : Query // FixedFeatures q}

def encFixed : FixedInput ↪ List Bool := (Function.Embedding.subtype _).trans encQuery

theorem encode_disjoint (f : CNF Nat) : (encode f).1.Pairwise (fun e d => ∀ v ∈ e.vars, v ∉ d.vars) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj order
  simp only [encode,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  exact rows_disjoint (Nat.ne_of_lt order)

theorem prepare_fixed (f : CNF Nat) : FixedFeatures (prepare f) := by
  by_cases h : admissible f = true
  · rw [prepare,ite_eq_left h]
    exact ⟨(widths_and_live f).1,encode_disjoint f,fun c hc => ((widths_and_live f).2 c hc).1,
      encode_fixed f,encode_fresh f,board_satisfiable f⟩
  · rw [prepare,ite_eq_right h]
    refine ⟨?_,List.Pairwise.nil,?_,bad_fixed,bad_fresh,?_⟩
    · simp [bad]
    · simp [bad]
    · exact ⟨fun _ => false,by simp [bad,AffineSystem.Holds]⟩

def toFixed (f : CNF Nat) : FixedInput := ⟨prepare f,prepare_fixed f⟩

theorem toFixed_poly : ComputableInPolyTime toFixed encCNF encFixed :=
  prepare_poly.of_enc_eq (fun _ => rfl)

def FixedSAT : Set FixedInput := {q | AffineClauseVolume.Satisfiable q.1}

theorem fixed_reduction : PolyTimeReducible encCNF encFixed ThreeSAT FixedSAT :=
  ⟨toFixed,toFixed_poly,fun f => (prepare_exact f).symm⟩

def asCNF (q : Query) : CNF Nat := (q.1.flatMap fun e => AffineScopes.boundedClauses 3 e.vars e.rhs) ++ q.2

theorem asCNF_poly : ComputableInPolyTime asCNF encQuery encCNF := by
  let F := fst encSystem encCNF
  let C := snd encSystem encCNF
  let emit (_ : Query) (e : Eqn) : CNF Nat := AffineScopes.boundedClauses 3 e.vars e.rhs
  have each : ComputableInPolyTime (fun p => emit p.1 p.2) (encPair encQuery encEqn) encCNF :=
    AffineScopes.encodedClauses_poly.comp (snd encQuery encEqn)
  have rows := flatMapWithInput (encB := encRow) (f := emit) F each
  exact listAppend' rows C

theorem asCNF_exact (q : Query) (width : ∀ e ∈ q.1, e.vars.length ≤ 3) (a : Assignment) :
    (asCNF q).eval a = true ↔ AffineUnitPropagation.Holds q a := by
  have board : CNF.eval a (q.1.flatMap fun e => AffineScopes.boundedClauses 3 e.vars e.rhs) = true ↔ q.1.Holds a := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro all e he
      apply (AffineScopes.clauses_eval e.vars e.rhs a).mp
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      have eq := AffineScopes.boundedClauses_eq 3 e.vars e.rhs
      rw [List.take_of_length_le (width e he)] at eq
      exact all c (List.mem_flatMap.mpr ⟨e,he,eq.symm ▸ hc⟩)
    · intro board c hc
      obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp hc
      rw [AffineScopes.boundedClauses_eq,List.take_of_length_le (width e he)] at hit
      exact (CNF.eval_eq_true_iff ..).mp ((AffineScopes.clauses_eval e.vars e.rhs a).mpr (board e he)) c hit
  simp only [asCNF,CNF.eval_append,Bool.and_eq_true,board,AffineUnitPropagation.Holds]

theorem asCNF_width (q : Query) (rows : ∀ e ∈ q.1, e.vars.length ≤ 3) (ordinary : ∀ c ∈ q.2, c.length ≤ 3) :
    ∀ c ∈ asCNF q, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with inAffine | source
  · obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp inAffine
    rw [AffineScopes.boundedClauses_eq,List.take_of_length_le (rows e he)] at hit
    have eq := congrArg List.length (AffineScopes.scopes_of_clause hit)
    rw [List.length_map] at eq
    rw [eq]
    exact rows e he
  · exact ordinary c source

theorem fixed_complete : NPComplete encFixed FixedSAT := by
  have project : ComputableInPolyTime (fun q : FixedInput => q.1) encFixed encQuery := by
    obtain ⟨d,e,code⟩ := (id' : ComputableInPolyTime id encQuery encQuery).exists_degree
    exact (code.restrict _).computableInPolyTime
  have reduceBack : PolyTimeReducible encFixed encCNF FixedSAT ThreeSAT := by
    refine ⟨fun q => asCNF q.1,asCNF_poly.comp project,fun q => ?_⟩
    have rows : ∀ e ∈ q.1.1, e.vars.length ≤ 3 := fun e he => (q.2.rows e he).le
    have clauses : ∀ c ∈ q.1.2, c.length ≤ 3 := fun c hc => (q.2.binary c hc).le.trans (by decide)
    change AffineClauseVolume.Satisfiable q.1 ↔ (∀ c ∈ asCNF q.1, c.length ≤ 3) ∧ (asCNF q.1).Satisfiable
    exact ⟨fun h => ⟨asCNF_width q.1 rows clauses,exists_congr (asCNF_exact q.1 rows) |>.mpr h⟩,
      fun h => (exists_congr (asCNF_exact q.1 rows)).mp h.2⟩
  exact ⟨reduceBack.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans fixed_reduction⟩

theorem P_eq_NP_of_fixed_solver (ask : FixedInput → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ q, ask q = true ↔ AffineClauseVolume.Satisfiable q.1)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ toFixed)
    (native.comp toFixed_poly) (fun f => (correct _).trans (prepare_exact f)) enc

theorem guarded_poly : ComputableInPolyTime guarded encQuery encQuery := by
  have prepend := (cons' (const (0,true)) (id' (encIn := encRow)))
  exact (fst encSystem encCNF).prod ((map prepend).comp (snd encSystem encCNF))

def GuardRecognition : Set Query := {q | ExactGuard q}

theorem guarded_hardness : coNPHard encQuery GuardRecognition := by
  apply ThreeSAT_npHard.compl.trans
  refine ⟨guarded ∘ prepare,guarded_poly.comp prepare_poly,fun f => ?_⟩
  exact (not_congr (prepare_exact f)).symm.trans (exact_guard_iff (prepare_fixed f).fresh).symm

theorem guarded_outputs_satisfiable (f : CNF Nat) : AffineClauseVolume.Satisfiable (guarded (prepare f)) :=
  guarded_satisfiable (prepare_fixed f).fresh (prepare_fixed f).board

theorem guarded_output_width (f : CNF Nat) : ∀ c ∈ (guarded (prepare f)).2,
    c.length = 3 ∧ (0,true) ∈ c := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact ⟨congrArg (· + 1) ((prepare_fixed f).binary d hd),List.mem_cons_self⟩

theorem P_eq_NP_of_exact_guard_checker (ask : Query → Bool)
    (native : ComputableInPolyTime ask encQuery encBool)
    (correct : ∀ q, AffineClauseVolume.Satisfiable q → (ask q = true ↔ ExactGuard q))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !ask (guarded (prepare f)))
  · exact bool_not.comp (native.comp (guarded_poly.comp prepare_poly))
  · intro f
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    have exactCheck := (correct _ (guarded_outputs_satisfiable f)).trans (exact_guard_iff (prepare_fixed f).fresh)
    exact (not_congr exactCheck).trans (not_not.trans (prepare_exact f))

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.fixed_complete
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.P_eq_NP_of_fixed_solver
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.guarded_hardness
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.P_eq_NP_of_exact_guard_checker
