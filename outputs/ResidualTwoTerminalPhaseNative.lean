import ResidualTwoTerminalPhaseHardness
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! Encoded complexity of one exact boundary phase, and the restricted-call bridge. -/
namespace CanonicalResidual.TwoTerminal.PhaseHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames
private abbrev encPhase := encPair encBool encBool

private theorem guarded_poly : ComputableInPolyTime guarded encCNF encCNF := by
  have rename : ComputableInPolyTime Nat.succ encNat encNat := by
    change ComputableInPolyTime (fun n : Nat => n + 1) encNat encNat
    fun_prop
  have row : ComputableInPolyTime (fun r : Clause Nat => (0,false) :: r.relabel Nat.succ) encRow encRow :=
    cons' (const (encIn := encRow) (encOut := encLit) (0,false)) (Clause.computableInPolyTime_relabel rename)
  exact map row

private theorem body_poly : ComputableInPolyTime body encCNF encCNF := by
  have rename : ComputableInPolyTime reserve encNat encNat := by
    unfold reserve
    fun_prop
  exact (CNF.computableInPolyTime_relabel rename).comp (computableInPolyTime_toThreeSAT.comp guarded_poly)

private theorem link_poly : ComputableInPolyTime link encNat encRow :=
  cons' (const (hub,true)) (cons' (id'.prod (const true)) (const []))

theorem compile_poly : ComputableInPolyTime compile encCNF encCNF := by
  have names := (CNF.computableInPolyTime_distinctVars encNat).comp body_poly
  have links := (map link_poly).comp names
  exact listAppend' (listAppend' (const front) body_poly) links

private theorem interior_poly : ComputableInPolyTime interior encCNF encNames := by
  have off (v : Nat) : ComputableInPolyTime (fun w => w != v) encNat encBool :=
    bool_not.comp (beq id' (const v))
  exact (filter (bool_and' (off 0) (off 1))).comp (CNF.computableInPolyTime_distinctVars encNat)

def onePhase : Set (CNF Nat) := {f | PhasePossible f ports (interior f) false true}

theorem reduceSAT_to_onePhase : PolyTimeReducible encCNF encCNF SAT onePhase := by
  refine ⟨compile,compile_poly,fun f => ?_⟩
  change f.Satisfiable ↔ PhasePossible (compile f) ports (interior (compile f)) false true
  rw [phase_on_interior]
  simp

theorem onePhaseFormula_poly :
    ComputableInPolyTime (fun f => specification f ports (interior f) false true) encCNF encCNF := by
  have region := (const (encIn := encCNF) (encOut := encEnds) ports).prod interior_poly
  have query : ComputableInPolyTime (fun f => ((f,(ports,interior f)),(false,true)))
      encCNF (encPair (encPair encCNF encRegion) encPhase) :=
    (id'.prod region).prod (const (false,true))
  exact specification_poly.comp' query

theorem onePhase_npComplete : NPComplete encCNF onePhase := by
  have back : PolyTimeReducible encCNF encCNF onePhase SAT := by
    refine ⟨_,onePhaseFormula_poly,fun f => ?_⟩
    have distinct : ports.1 ≠ ports.2 := by decide
    exact (specification_with_ports (q := (ports,interior f)) distinct false true).symm
  exact ⟨back.mem_NP CookLevin.SAT_npComplete.1,CookLevin.SAT_npComplete.2.trans reduceSAT_to_onePhase⟩

def Promise (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length ≤ 3) ∧ Allowed f (interior f).length ports (interior f) ∧
    ports.1 ∈ f.distinctVars ∧ ports.2 ∈ f.distinctVars ∧
    flood 1 f ports hub = interior f ∧
    PhasePossible f ports (interior f) false false ∧ PhasePossible f ports (interior f) true true

theorem compile_promised (f : CNF Nat) : Promise (compile f) := by
  obtain ⟨ok,left,right⟩ := compile_layout f
  exact ⟨compile_width f,ok,left,right,flood_from_hub f,
    (phase_on_interior f _ _).mpr (.inl rfl),(phase_on_interior f _ _).mpr (.inl rfl)⟩

private theorem P_eq_NP_if_compiled_decider (d : CNF Nat → Bool)
    (poly : ComputableInPolyTime d encCNF encBool)
    (correct : ∀ f, d (compile f) = true ↔ f.Satisfiable) {I : Type} (enc : I ↪ List Bool) :
    P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨d ∘ compile,poly.comp compile_poly,fun f => (correct f).symm⟩) enc

theorem P_eq_NP_if_onePhase_decider (d : CNF Nat → Bool)
    (poly : ComputableInPolyTime d encCNF encBool)
    (correct : ∀ f, Promise f → (d f = true ↔ f ∈ onePhase)) {I : Type} (enc : I ↪ List Bool) :
    P enc = NP enc := by
  apply P_eq_NP_if_compiled_decider d poly _ enc
  intro f
  refine (correct (compile f) (compile_promised f)).trans ?_
  change PhasePossible (compile f) ports (interior (compile f)) false true ↔ f.Satisfiable
  rw [phase_on_interior]
  simp

theorem P_eq_NP_if_equality_decider (d : CNF Nat → Bool)
    (poly : ComputableInPolyTime d encCNF encBool)
    (correct : ∀ f, Promise f → (d f = true ↔ ExactEquality f (ports,interior f)))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_if_compiled_decider (fun f => !d f) (bool_not.comp poly) _ enc
  intro f
  have meaning := (correct (compile f) (compile_promised f)).trans (exactEquality_iff_unsat f)
  cases h : d (compile f) <;> simp_all

private def equalityFromSAT (d : CNF Nat → Bool) (f : CNF Nat) : Bool :=
  summarizeWith (fun g => !d g) f ports (interior f) == equalityRows ports

private theorem equalityFromSAT_poly {d : CNF Nat → Bool} (poly : ComputableInPolyTime d encCNF encBool) :
    ComputableInPolyTime (equalityFromSAT d) encCNF encBool := by
  have packet : ComputableInPolyTime (fun f => (f,(ports,interior f))) encCNF (encPair encCNF encRegion) :=
    id'.prod ((const (encOut := encEnds) ports).prod interior_poly)
  have form := (summarizeWith_poly (bool_not.comp poly)).comp' packet
  exact beq form (const (equalityRows ports))

private theorem equalityFromSAT_correct {d : CNF Nat → Bool}
    (correct : ∀ g, d g = true ↔ g.Satisfiable) {f : CNF Nat}
    (ok : Allowed f (interior f).length ports (interior f)) :
    equalityFromSAT d f = true ↔ ExactEquality f (ports,interior f) := by
  let k := (interior f).length
  have phase (a b : Bool) : (!d (specification f ports (interior f) a b)) =
      Probe.scan k (specification f ports (interior f) a b) := by
    let g := specification f ports (interior f) a b
    have test : Probe.scan k g = false ↔ d g = true :=
      (scan_false_iff_sat (specification_small ok a b)).trans (correct g).symm
    change (!d g) = Probe.scan k g
    cases hd : d g <;> cases hs : Probe.scan k g <;> simp_all
  have eq : summarizeWith (fun g => !d g) f ports (interior f) = summary k f ports (interior f) := by
    simp only [summarizeWith,summary,phase]
  simpa only [equalityFromSAT,beq_iff_eq,eq] using
    (summary_eq_equalityRows (q := (ports,interior f)) ok)

theorem P_eq_NP_iff_promised_equality_decider : P encCNF = NP encCNF ↔
    ∃ d : CNF Nat → Bool, ComputableInPolyTime d encCNF encBool ∧
      ∀ f, Promise f → (d f = true ↔ ExactEquality f (ports,interior f)) := by
  constructor
  · intro eq
    have native : SAT ∈ P encCNF := eq.symm ▸ CookLevin.SAT_npComplete.1
    obtain ⟨d,poly,correct⟩ := mem_P.mp native
    exact ⟨equalityFromSAT d,equalityFromSAT_poly poly,
      fun _ promised => equalityFromSAT_correct (fun f => (correct f).symm) promised.2.1⟩
  · rintro ⟨d,poly,correct⟩
    exact P_eq_NP_if_equality_decider d poly correct encCNF

end CanonicalResidual.TwoTerminal.PhaseHardness

#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.compile_poly
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.onePhase_npComplete
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.compile_promised
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.P_eq_NP_if_onePhase_decider
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.P_eq_NP_if_equality_decider
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.P_eq_NP_iff_promised_equality_decider
