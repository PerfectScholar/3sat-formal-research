import ResidualRetainedMatchingFrontier

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Matching

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 5400
set_option maxHeartbeats 1050000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem board_row_count (f : CNF Nat) :
    (board f).length = f.length + f.distinctVars.length := by
  simp [board,choices,conflicts]

def readChoice (l : Literal Nat) : Literal Nat := (l.1 / 2,l.1 % 2 == 1)

theorem read_choice (l : Literal Nat) : readChoice (choice l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [readChoice,choice,tag_div,tag_mod]

theorem choices_roundtrip (f : CNF Nat) :
    (choices f).map (fun r => r.map readChoice) = f := by
  simp [choices,List.map_map,Function.comp_def,read_choice]

theorem oriented_keep_all (f : CNF Nat) : oriented (f.vars,f) = f := by
  unfold oriented PolarityChange.formula
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r hr
  unfold PolarityChange.row
  conv_rhs => rw [← List.map_id r]
  apply List.map_congr_left
  intro l hl
  have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩
  simp [PolarityChange.lit,mask,SignedPropagationSubstitution.signedValue,used]

theorem fixed_phase_undecided {f : CNF Nat} (shape : Shape f) : solve (f.vars,f) = none := by
  rw [solve,oriented_keep_all]
  exact fixed_point_undecided shape

attribute [local irreducible] ComputableInPolyTime

theorem tag_poly : ComputableInPolyTime (fun p : Literal Nat => tag p.1 p.2) L N := by
  let double := binary_mul' (const 2) (fst N B)
  let last := ite' (snd N B) (const (encOut := N) 1) (const 0)
  exact binary_add' double last

attribute [local irreducible] tag in
theorem choice_poly : ComputableInPolyTime choice L L := tag_poly.prod (const (encOut := B) true)

attribute [local irreducible] choice in
theorem choices_poly : ComputableInPolyTime choices C C := by
  let rows := mapWithInput (f := fun (_ : CNF Nat) (r : Clause Nat) => r.map choice)
    (id' (encIn := C)) ((mapWithInput (f := fun (_ : Clause Nat) l => choice l)
      (id' (encIn := R)) (choice_poly.comp (snd R L))).comp (snd C R))
  exact rows

attribute [local irreducible] tag in
theorem conflict_poly : ComputableInPolyTime conflict N R := by
  let low := (tag_poly.comp (id'.prod (const (encOut := B) false))).prod (const (encOut := B) false)
  let high := (tag_poly.comp (id'.prod (const (encOut := B) true))).prod (const (encOut := B) false)
  exact cons' low (cons' high (const (encOut := R) []))

attribute [local irreducible] conflict in
theorem conflicts_poly : ComputableInPolyTime conflicts (encList N) C :=
  mapWithInput (f := fun (_ : List Nat) v => conflict v) id' (conflict_poly.comp (snd (encList N) N))

attribute [local irreducible] choices conflicts in
theorem board_poly : ComputableInPolyTime board C C :=
  listAppend' choices_poly (conflicts_poly.comp (CNF.computableInPolyTime_distinctVars N))

def yesSource : CNF Nat := [[(0,true),(1,true),(2,true)]]

def noSource : CNF Nat :=
  ([false,true] : List Bool).flatMap (fun a =>
    ([false,true] : List Bool).flatMap (fun b =>
      ([false,true] : List Bool).map (fun c => [(0,a),(1,b),(2,c)])))

private theorem yesSource_syntax : yesSource.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem noSource_syntax : noSource.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

theorem yesSource_sat : yesSource.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

theorem noSource_unsat : ¬ noSource.Satisfiable := by
  rintro ⟨a,model⟩
  let r : Clause Nat := [(0,!a 0),(1,!a 1),(2,!a 2)]
  have used : r ∈ noSource := by
    refine List.mem_flatMap.mpr ⟨!a 0,?_,List.mem_flatMap.mpr ⟨!a 1,?_,List.mem_map.mpr ⟨!a 2,?_,rfl⟩⟩⟩
    all_goals simp
  have yes := (CNF.eval_eq_true_iff ..).mp model r used
  have no : r.eval a = false := by
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp [r,Clause.eval_cons,Literal.eval,h0,h1,h2]
  exact Bool.false_ne_true (no.symm.trans yes)

def reduce (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then
    if f.isEmpty then board yesSource else board f
  else board noSource

theorem reduce_shape (f : CNF Nat) : Shape (reduce f) := by
  cases valid : EUThreeSAT.syntaxCheck f with
  | false =>
    simpa only [reduce,valid,Bool.false_eq_true,ite_false] using
      (shape_board noSource_syntax (by decide +kernel))
  | true =>
    cases f with
    | nil => simpa only [reduce,valid,ite_true,List.isEmpty_nil] using
        (shape_board yesSource_syntax (by decide +kernel))
    | cons r t =>
      have wellFormed := (EUThreeSAT.syntaxCheck_iff _).mp valid
      simpa only [reduce,valid,ite_true,List.isEmpty_cons,Bool.false_eq_true,ite_false] using
        (shape_board wellFormed (List.cons_ne_nil r t))

theorem reduce_exact (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ EUThreeSAT := by
  cases valid : EUThreeSAT.syntaxCheck f with
  | false =>
    have bad : ¬ f.IsExactThreeDistinct := fun h =>
      Bool.false_ne_true (valid.symm.trans ((EUThreeSAT.syntaxCheck_iff _).mpr h))
    simp [reduce,valid,board_sat,noSource_unsat,EUThreeSAT,bad]
  | true =>
    have wellFormed := (EUThreeSAT.syntaxCheck_iff _).mp valid
    cases f with
    | nil => simp [reduce,valid,board_sat,EUThreeSAT,yesSource_sat,
        show CNF.Satisfiable ([] : CNF Nat) from ⟨fun _ => false,rfl⟩,wellFormed]
    | cons r t =>
      simp [reduce,valid,board_sat,EUThreeSAT,wellFormed]

attribute [local irreducible] board EUThreeSAT.syntaxCheck in
theorem reduce_poly : ComputableInPolyTime reduce C C := by
  have empty : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B :=
    (decide_eq' (length_list R) (const (encOut := encUnary) 0)).of_enc_eq
      (fun f => by cases f <;> rfl)
  exact ite' EUThreeSAT.computableInPolyTime_syntaxCheck
    (ite' empty (const (board yesSource)) board_poly) (const (board noSource))

theorem reduction_entirely_undecided (f : CNF Nat) : run (reduce f) = none :=
  fixed_point_undecided (reduce_shape f)

def MatchingSAT : Set (CNF Nat) := {f | Shape f ∧ f.Satisfiable}

theorem reduction : PolyTimeReducible C C EUThreeSAT MatchingSAT :=
  ⟨reduce,reduce_poly,fun f => by
    change f ∈ EUThreeSAT ↔ Shape (reduce f) ∧ (reduce f).Satisfiable
    exact (reduce_exact f).symm.trans (and_iff_right (reduce_shape f)).symm⟩

theorem matching_npHard : NPHard C MatchingSAT := EUThreeSAT_npHard.trans reduction

theorem P_eq_NP_of_shape_solver {d : CNF Nat → Bool} (time : ComputableInPolyTime d C B)
    (correct : ∀ f, Shape f → (d f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have eu : EUThreeSAT ∈ P C := mem_P.mpr
    ⟨d ∘ reduce,time.comp reduce_poly,fun f => (reduce_exact f).symm.trans (correct _ (reduce_shape f)).symm⟩
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P eu enc

theorem P_eq_NP_of_finishing_matching {d : CNF Nat → Option Bool}
    (time : ComputableInPolyTime d C (encOption B))
    (total : ∀ f, Shape f → ∃ b, d f = some b)
    (correct : ∀ f, Shape f → ∀ b, d f = some b → (b = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have cost : ComputableInPolyTime (fun f => (d f).getD false) C B :=
    optionGetDWithInput time (const false)
  apply P_eq_NP_of_shape_solver cost _ enc
  intro f shape
  obtain ⟨b,hit⟩ := total f shape
  simpa only [hit,Option.getD_some] using correct f shape b hit

theorem shape_solver_iff_P_eq_NP :
    (∃ d : CNF Nat → Bool, ComputableInPolyTime d C B ∧
      ∀ f, Shape f → (d f = true ↔ f.Satisfiable)) ↔ P C = NP C := by
  constructor
  · rintro ⟨_,time,correct⟩
    exact P_eq_NP_of_shape_solver time correct C
  · intro collapse
    have inP : SAT ∈ P C := collapse.symm ▸ SAT.mem_NP
    obtain ⟨d,time,correct⟩ := mem_P.mp inP
    exact ⟨d,time,fun f _ => (correct f).symm⟩

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Matching
