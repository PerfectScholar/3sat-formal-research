import ResidualTwoTerminalHardRegion
import SupportBlindNative
import PvsNPNativeBridge

/-! Binary-encoded hardness of one exact phase, even on supplied regions. -/
namespace CanonicalResidual.TwoTerminalHardPhase

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Query := CNF Nat × TwoTerminal.Names
abbrev encQuery : Query ↪ List Bool := encPair encCNF (encList encNat)

private theorem liftedName_poly : ComputableInPolyTime liftedName encNat encNat :=
  binary_add' (binary_mul' (const 4) id') (const 4)

private theorem selector_poly : ComputableInPolyTime selector BatchBinary.encLit encNat := by
  let var := fst encNat encBool
  let sign := snd encNat encBool
  exact binary_add' (binary_mul' (const 4) var) (sign.ite (const 6) (const 5))

private theorem moved_poly : ComputableInPolyTime moved BatchBinary.encLit BatchBinary.encLit :=
  (liftedName_poly.comp (fst encNat encBool)).prod (snd encNat encBool)

private theorem packet_poly : ComputableInPolyTime packet BatchBinary.encRow encCNF := by
  let head := listHeadDWithInput (id' (encIn := BatchBinary.encRow)) (const ((0,false) : Literal Nat))
  have select := selector_poly.comp head
  have literal := moved_poly.comp head
  have tail := (ComputableInPolyTime.map moved_poly).comp (listTail BatchBinary.encLit)
  have front := cons' (const (2,true)) (cons' literal (cons' (select.prod (const true)) (const [])))
  have back := cons' (select.prod (const false)) tail
  have nonempty := cons' front (cons' back (const []))
  have machine := (listIsEmpty' BatchBinary.encLit).ite (const ([[(2,true)]] : CNF Nat)) nonempty
  apply machine.of_enc_eq
  intro r
  cases r <;> rfl

theorem build_poly : ComputableInPolyTime build encCNF encCNF := by
  have each : ComputableInPolyTime (fun q : CNF Nat × Clause Nat => packet q.2)
      (encPair encCNF BatchBinary.encRow) (encList BatchBinary.encRow) :=
    packet_poly.comp (snd encCNF BatchBinary.encRow)
  have rest : ComputableInPolyTime (fun f : CNF Nat => f.flatMap packet) encCNF encCNF :=
    flatMapWithInput (f := fun (_ : CNF Nat) r => packet r) id' each
  exact cons' (const switchRow) rest

theorem interior_poly : ComputableInPolyTime interior encCNF (encList encNat) := by
  let candidate := snd encCNF encNat
  have test := bool_and' (bool_not.comp (beq candidate (const 0))) (bool_not.comp (beq candidate (const 1)))
  have machine := filterWithInput (test := fun (_ : CNF Nat) v => v != 0 && v != 1)
    ((CNF.computableInPolyTime_distinctVars encNat).comp build_poly) test
  apply machine.of_enc_eq
  intro f
  apply congrArg (encList encNat)
  change TwoTerminal.grow (build f) terminals (TwoTerminal.grow (build f) terminals [2]) = _
  unfold TwoTerminal.grow
  apply List.filter_congr
  intro v active
  apply Bool.eq_iff_iff.mpr
  have left : _ = true ↔ v ∈ interior f := ⟨fun yes => List.mem_filter.mpr ⟨active,yes⟩,
    fun yes => (List.mem_filter.mp yes).2⟩
  exact left.trans (by rw [interior_exact]; simp [active])

def query (f : CNF Nat) : Query :=
  let g := SupportBlindReduction.reduceThreeSAT f
  (build g,interior g)

def ZeroPhaseSAT : Set Query :=
  {p | (TwoTerminal.specification p.1 terminals p.2 false false).Satisfiable}

theorem query_poly : ComputableInPolyTime query encCNF encQuery :=
  (build_poly.prod interior_poly).comp SupportBlindReduction.reduceThreeSAT_poly

theorem normalized_sat (f : CNF Nat) : (SupportBlindReduction.reduceThreeSAT f).Satisfiable ↔ f ∈ ThreeSAT := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact ⟨fun sat => (SupportBlindReduction.reduceThreeSAT_correct f).mpr ⟨shape,sat⟩,
    fun member => ((SupportBlindReduction.reduceThreeSAT_correct f).mp member).2⟩

theorem query_width (f : CNF Nat) : ∀ r ∈ (query f).1, r.length ≤ 3 := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact built_width fun r hr => (shape.1 r hr).1.le

theorem query_allowed (f : CNF Nat) :
    TwoTerminal.Allowed (query f).1 (query f).2.length terminals (query f).2 :=
  allowed_interior _

theorem query_satisfiable (f : CNF Nat) : (query f).1.Satisfiable := built_satisfiable _

theorem query_correct (f : CNF Nat) : query f ∈ ZeroPhaseSAT ↔ f ∈ ThreeSAT := by
  change (TwoTerminal.specification (build (SupportBlindReduction.reduceThreeSAT f)) terminals
    (interior (SupportBlindReduction.reduceThreeSAT f)) false false).Satisfiable ↔ f ∈ ThreeSAT
  rw [specification_sat]
  simpa using normalized_sat f

theorem zeroPhase_npHard : NPHard encQuery ZeroPhaseSAT :=
  ThreeSAT_npHard.trans ⟨query,query_poly,fun f => (query_correct f).symm⟩

def forceZero (f : CNF Nat) : CNF Nat := [(0,false)] :: [(1,false)] :: build f

theorem forceZero_sat (f : CNF Nat) : (forceZero f).Satisfiable ↔ f.Satisfiable := by
  simpa only [forceZero,CNF.Satisfiable,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    Bool.or_false,Bool.and_eq_true,beq_iff_eq,Bool.false_eq_true,false_or] using
    (boundary_relation f false false)

theorem P_eq_NP_of_fast_phase (solve : Query → Bool)
    (poly : ComputableInPolyTime solve encQuery encBool)
    (correct : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) →
      (solve (build f,interior f) = true ↔ (build f,interior f) ∈ ZeroPhaseSAT)) :
    ∀ {Input : Type} (enc : Input ↪ List Bool), P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => solve (query f)) (poly.comp query_poly)
  intro f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact (correct _ (fun r hr => (shape.1 r hr).1.le)).trans (query_correct f)

private theorem evaluateZero_poly : ComputableInPolyTime (fun f : CNF Nat => f.eval (fun _ => false)) encCNF encBool := by
  have rowTest : ComputableInPolyTime (fun r : Clause Nat => r.any fun l => !l.2) BatchBinary.encRow encBool :=
    anyWithInput (test := fun (_ : Clause Nat) l => !l.2) (id' (encIn := BatchBinary.encRow))
      (bool_not.comp' ((snd BatchBinary.encRow BatchBinary.encLit).snd'))
  have all := allWithInput (test := fun (_ : CNF Nat) r => r.any fun l => !l.2) id'
    (rowTest.comp (snd encCNF BatchBinary.encRow))
  apply all.of_enc_eq
  intro f
  have lit : (fun l : Literal Nat => !l.2) = Literal.eval (fun _ : Nat => false) := by
    funext ⟨v,s⟩
    cases s <;> rfl
  have rowEval (r : Clause Nat) : r.eval (fun _ => false) = r.any (fun l => !l.2) := by
    induction r with
    | nil => rfl
    | cons l tail ih => simp only [Clause.eval_cons,List.any_cons,ih,← lit]
  simp only [CNF.eval,funext rowEval]

theorem P_eq_NP_of_fast_summary (summary : Query → CNF Nat)
    (poly : ComputableInPolyTime summary encQuery encCNF)
    (correct : ∀ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) → ∀ a : Nat → Bool,
      (summary (build f,interior f)).eval a = true ↔
        (TwoTerminal.specification (build f) terminals (interior f) (a 0) (a 1)).Satisfiable) :
    ∀ {Input : Type} (enc : Input ↪ List Bool), P enc = NP enc := by
  apply P_eq_NP_of_fast_phase (fun p => (summary p).eval (fun _ => false)) (evaluateZero_poly.comp poly)
  intro f shape
  exact correct f shape (fun _ => false)

end CanonicalResidual.TwoTerminalHardPhase

#print axioms CanonicalResidual.TwoTerminalHardPhase.query_poly
#print axioms CanonicalResidual.TwoTerminalHardPhase.zeroPhase_npHard
#print axioms CanonicalResidual.TwoTerminalHardPhase.forceZero_sat
#print axioms CanonicalResidual.TwoTerminalHardPhase.P_eq_NP_of_fast_phase
#print axioms CanonicalResidual.TwoTerminalHardPhase.P_eq_NP_of_fast_summary
