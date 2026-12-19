import ResidualCyclicWindowAffineDirectedPortMaskFrozenCoreShape
import PvsNPNativeBridge

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2900000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn

abbrev encState := encPair G F

private theorem slot_poly (i : Nat) : ComputableInPolyTime (fun r => slot r i) R N := by
  let literal := listGetDWithInput (id' (encIn := R)) (const i) (0,true)
  exact binary_add' literal.fst' (const 1)

attribute [local irreducible] slot in
private theorem parity_poly : ComputableInPolyTime parity R E := by
  let last := cons' (slot_poly 2) (const (encOut := encList N) [])
  let reads := cons' (const 0) (cons' (slot_poly 0) (cons' (slot_poly 1) last))
  exact encAffineEquation_mk_polyTime N reads (const true)

private theorem edge_poly : ComputableInPolyTime (fun p : Nat × Nat => edge p.1 p.2)
    (encPair N N) R :=
  cons' ((fst N N).prod (const (encOut := B) true))
    (cons' ((snd N N).prod (const (encOut := B) true)) (const []))

attribute [local irreducible] slot edge in
private theorem triangle_poly : ComputableInPolyTime triangle R F := by
  let make (i j : Nat) := edge_poly.comp ((slot_poly i).prod (slot_poly j))
  exact cons' (make 0 1) (cons' (make 0 2) (cons' (make 1 2) (const [])))

attribute [local irreducible] triangle in
private theorem pairs_poly : ComputableInPolyTime pairs F F :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => triangle r) id' (triangle_poly.comp (snd F R))

attribute [local irreducible] edge in
private theorem gate_poly : ComputableInPolyTime gate N R :=
  edge_poly.comp ((const (encOut := N) 0).prod (binary_add' id' (const 1)))

attribute [local irreducible] parity pairs gate in
theorem build_poly : ComputableInPolyTime build F encState := by
  let vars := CNF.computableInPolyTime_distinctVars N
  exact (map parity_poly).prod (listAppend' pairs_poly ((map gate_poly).comp vars))

structure FrozenPositive (s : State) : Prop where
  binary : ∀ r ∈ s.2,r.length = 2 ∧ ∀ l ∈ r,l.2 = true
  affine : ∀ e ∈ s.1,e.vars.length = 4 ∧ 0 ∈ e.vars
  knownAffine : s.1.Holds known
  knownBinary : (source s.2 pivot).eval known = true
  frozen : ∀ a,(source s.2 pivot).eval a = true →
    ∀ v, (v = 0 ∨ v ∈ s.2.vars ∨ ∃ e ∈ s.1,v ∈ e.vars) → a v = known v

theorem build_frozen {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) : FrozenPositive (build f) := by
  refine ⟨ordinary_shape f,affine_shape f,known_board f,source_known shape,fun a model v used => ?_⟩
  apply source_agrees shape model
  rcases used with h | h | ⟨e,he,hv⟩
  · exact Or.inl h
  · exact supported shape h
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (shape c hc)
    have first : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,hc,l.2,by simp⟩
    have second : m.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,hc,m.2,by simp⟩
    have third : n.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,hc,n.2,by simp⟩
    change v ∈ [0,l.1.succ,m.1.succ,n.1.succ] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h | h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨_,first,h⟩
    · exact Or.inr ⟨_,second,h⟩
    · exact Or.inr ⟨_,third,h⟩

def reduce (f : CNF Nat) : State := build (toPositiveOneInExactThreeSATThree f)

private theorem input_shape (f : CNF Nat) : ExactPositive (toPositiveOneInExactThreeSATThree f) :=
  ⟨fun c hc => (exactClauses_toPositiveOneInExactThreeSATThree f c hc).1,
    (OneSAT.positiveCheck_iff _).mp (positive_toPositiveOneInExactThreeSATThree f)⟩

theorem reduce_frozen (f : CNF Nat) : FrozenPositive (reduce f) :=
  build_frozen (input_shape f).1

theorem reduce_exact (f : CNF Nat) : Uniform (reduce f) pivot ↔ f ∈ ThreeSAT :=
  (uniform_exact (input_shape f)).trans (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f)

attribute [local irreducible] build toPositiveOneInExactThreeSATThree in
theorem reduce_poly : ComputableInPolyTime reduce F encState :=
  build_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree

def Language : Set State := {s | FrozenPositive s ∧ Uniform s pivot}

theorem frozen_uniform_npHard : NPHard encState Language := by
  apply ThreeSAT_npHard.trans
  exact ⟨reduce,reduce_poly,fun f => ⟨fun yes => ⟨reduce_frozen f,(reduce_exact f).mpr yes⟩,
    fun yes => (reduce_exact f).mp yes.2⟩⟩

def SafePin (s : State) : Prop :=
  Satisfiable (PortSymmetry.Repair.pinAt s pivot) ↔ Satisfiable s

theorem safe_pin_iff_uniform {s : State} (shape : FrozenPositive s) :
    SafePin s ↔ Uniform s pivot := by
  constructor
  · intro preserve
    have live : Satisfiable s :=
      ⟨known,shape.knownAffine,((source_model s.2 pivot known).mp shape.knownBinary).2⟩
    obtain ⟨a,board,body⟩ := preserve.mpr live
    have pin := (AffineClauseVolume.pin_holds a pivot).mp (board _ List.mem_cons_self)
    have base : s.1.Holds a := fun e he => board e (List.mem_cons_of_mem _ he)
    have original : s.2.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      by_cases seen : pivot ∈ r
      · exact (Clause.eval_eq_true_iff ..).mpr ⟨pivot,seen,pin⟩
      · exact (CNF.eval_eq_true_iff ..).mp body r (PortSymmetry.Repair.retained_mem.mpr ⟨hr,seen⟩)
    exact (uniform_of_known_source shape.knownAffine shape.knownBinary
      (fun a live v used => shape.frozen a live v (Or.inr (Or.inl used)))).mpr ⟨a,pin,base,original⟩
  · exact pinAt_exact

def SafeLanguage : Set State := {s | FrozenPositive s ∧ SafePin s}

theorem frozen_safe_pin_npHard : NPHard encState SafeLanguage := by
  apply ThreeSAT_npHard.trans
  refine ⟨reduce,reduce_poly,fun f => ?_⟩
  have frozen := reduce_frozen f
  have correct := (safe_pin_iff_uniform frozen).trans (reduce_exact f)
  exact ⟨fun yes => ⟨frozen,correct.mpr yes⟩,fun yes => correct.mp yes.2⟩

def compiledHard (f : CNF Nat) : State := compile (reduce f) pivot

theorem compiledHard_exact (f : CNF Nat) : Satisfiable (compiledHard f) ↔ f ∈ ThreeSAT :=
  (compiled_exact (input_shape f)).trans (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f)

theorem compiledHard_core (f : CNF Nat) :
    (compiledHard f).2 = (pairs (toPositiveOneInExactThreeSATThree f)).dedup.map negated :=
  congrArg Prod.snd (compiled_core (input_shape f).1)

attribute [local irreducible] compile reduce in
theorem compiledHard_poly : ComputableInPolyTime compiledHard F encState :=
  compile_poly.comp (reduce_poly.prod (const (encOut := L) pivot))

theorem P_eq_NP_of_frozen_solver (ask : State → Bool) (time : ComputableInPolyTime ask encState B)
    (complete : ∀ s,FrozenPositive s → (ask (compile s pivot) = true ↔ Satisfiable (compile s pivot)))
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => ask (compiledHard f))
  · exact time.comp compiledHard_poly
  · intro f
    exact (complete (reduce f) (reduce_frozen f)).trans (compiledHard_exact f)

#print axioms reduce_frozen
#print axioms reduce_exact
#print axioms reduce_poly
#print axioms frozen_uniform_npHard
#print axioms safe_pin_iff_uniform
#print axioms frozen_safe_pin_npHard
#print axioms compiledHard_exact
#print axioms compiledHard_core
#print axioms compiledHard_poly
#print axioms P_eq_NP_of_frozen_solver

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore
