import ResidualPhaseChoiceLiftStructure
import ResidualPhaseChoicePairNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State offer others)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev O := encList V
abbrev encState : State ↪ List Bool := encPair G T

set_option maxHeartbeats 1200000

private theorem penalty_poly : ComputableInPolyTime penalty V (encOption encNat) := by
  let slot := fst encUnary L
  let sign := (snd encUnary L).snd'
  have at_ (n : Nat) : ComputableInPolyTime (fun a : Choice => a.1 == n) V encBool :=
    beq slot (const n)
  let no := bool_not.comp sign
  have one := bool_and' (at_ 1) sign
  have zero := bool_and' (bool_or' (at_ 2) (at_ 4)) no
  have two := bool_and' (at_ 3) no
  exact one.ite (const (some 1)) (zero.ite (const (some 0)) (two.ite (const (some 2)) (const none)))

private theorem hubBlocks_poly :
    ComputableInPolyTime (fun p : CNF Nat × Choice => hubBlocks p.1 p.2) (encPair C V) encBool := by
  let label := (snd C V).fst'
  have idx := unary_sub' label (const 5)
  have row : ComputableInPolyTime (fun p : CNF Nat × Choice => p.1.getD (p.2.1-5) [])
      (encPair C V) R := by
    simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput (fst C V) idx ([] : Clause Nat))
  have head : ComputableInPolyTime (fun r : Clause Nat => r.headD (0,false)) R L := by fun_prop
  exact bool_and' (unary_le' (const 5) label) (beq (snd C V).snd' (head.comp row))

private theorem oriented_poly :
    ComputableInPolyTime (fun p : CNF Nat × Choice × Choice => oriented p.1 p.2.1 p.2.2)
      (encPair C E) encBool := by
  let a := (snd C E).fst'
  let b := (snd C E).snd'
  have root := beq a.fst' (const 0)
  have forbidden := beq (penalty_poly.comp b) ((optionSome encNat).comp a.snd'.fst')
  have fromHub := bool_and' (beq a.fst' (const 4)) (bool_not.comp a.snd'.snd')
  have linked := hubBlocks_poly.comp ((fst C E).prod b)
  exact root.ite (bool_not.comp forbidden) (fromHub.ite (bool_not.comp linked) (const true))

private theorem permits_poly :
    ComputableInPolyTime (fun p : CNF Nat × Choice × Choice => permits p.1 p.2.1 p.2.2)
      (encPair C E) encBool := by
  let a := (snd C E).fst'
  let b := (snd C E).snd'
  have diff := bool_not.comp (beq a.snd'.fst' b.snd'.fst')
  have sign := beq a.snd'.snd' b.snd'.snd'
  have flipped := oriented_poly.comp ((fst C E).prod (b.prod a))
  exact bool_and' (bool_or' diff sign) (bool_and' oriented_poly flipped)

private theorem relation_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Choice => relation p.1 p.2) (encPair C O) T := by
  let q := encPair C O
  let item := encPair q V
  let data := fst item V
  let a := data.snd'
  let b := snd item V
  have pass := permits_poly.comp (data.fst'.fst'.prod (a.prod b))
  have keep := filterWithInput (test := fun (p : (CNF Nat × List Choice) × Choice) (b : Choice) =>
    permits p.1.1 p.2 b) (fst q V).snd' pass
  have edges := mapWithInput (f := fun (p : (CNF Nat × List Choice) × Choice) b => (p.2,b))
    keep (a.prod b)
  exact flatMapWithInput (snd C O) edges

theorem build_poly : ComputableInPolyTime build C encState := by
  let front : CNF Nat := [pivot.1,guardRow.1,firstTest.1,secondTest.1,hub.1]
  have domains := (zipIdx R).comp (listAppend' (const front) id')
  have table := relation_poly.comp ((fst C G).prod (ChoicePair.options_poly.comp (snd C G)))
  exact ((snd C G).prod table).comp (id'.prod domains)

theorem query_poly : ComputableInPolyTime query encCNF encState := by
  have shift_poly : ComputableInPolyTime shift encNat encNat := by unfold shift; fun_prop
  exact build_poly.comp ((CNF.computableInPolyTime_relabel shift_poly).comp AffinePeriodHardness.query_polynomial)

def Language : Set State := {s | ExtensionExact s pivot}

theorem extension_coNP_hard : coNPHard encState Language := by
  have reduce : PolyTimeReducible encCNF encState UNSAT Language :=
    ⟨query,query_poly,fun f => mem_UNSAT.trans (extension_exact_iff_unsat f).symm⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduce

def Reachable : Set State := {s | ∃ w, Selects (project s pivot) w ∧
  ∃ d ∈ others s.1 pivot, ∃ e ∈ others s.1 pivot, ∃ f ∈ others s.1 pivot,
    commonThree s.2 pivot (offer d (w d.2)) (offer e (w e.2)) (offer f (w f.2)) = false}

theorem reachable_iff_sat (f : CNF Nat) : query f ∈ Reachable ↔ f.Satisfiable := by
  classical
  have none : ExtensionExact (query f) pivot ↔ query f ∉ Reachable :=
    extension_exact_iff_no_reachable_triple (state_unique _) (pivot_member _) (by decide) (by decide)
  have eq := none.symm.trans (extension_exact_iff_unsat f)
  constructor
  · intro found
    by_contra missing
    exact (eq.mpr missing) found
  · intro sat
    by_contra absent
    exact (eq.mp absent) sat

theorem reachability_np_hard : NPHard encState Reachable := by
  have reduce : PolyTimeReducible encCNF encState SAT Reachable :=
    ⟨query,query_poly,fun f => mem_SAT.trans (reachable_iff_sat f).symm⟩
  exact CookLevin.SAT_npComplete.2.trans reduce

def Promise (s : State) : Prop :=
  ChoicePair.Unique s ∧ ConnectedThroughHub s ∧ ChoicePair.Model s ∧
    (∀ d ∈ s.1, d.1.length ≤ 3) ∧
    ChoicePair.neighbors s.2 pivot (ChoicePair.others s.1 pivot) = [guardRow,firstTest,secondTest,hub] ∧
    bad s.2 pivot (project s pivot) = true

theorem query_promised (f : CNF Nat) : Promise (query f) :=
  ⟨state_unique _,query_connected f,original_always_satisfiable f,query_width f,
    fixed_pivot_neighbors f,always_obstruction_flag f⟩

theorem P_eq_NP_of_exact_checker (check : State → Bool)
    (native : ComputableInPolyTime check encState encBool)
    (correct : ∀ s, Promise s → (check s = true ↔ ExtensionExact s pivot))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  apply mem_P.mpr
  refine ⟨fun f => !(check (query f)),bool_not.comp (native.comp query_poly),fun f => ?_⟩
  have eq := (correct (query f) (query_promised f)).trans
    (extension_exact_iff_unsat f)
  rw [Bool.not_eq_true']
  exact mem_SAT.trans ((Bool.eq_false_iff.trans ((not_congr eq).trans not_not)).symm)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.extension_coNP_hard
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.reachability_np_hard
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.P_eq_NP_of_exact_checker
