import ResidualScopeGuardStarLinearBarrier
import ResidualScopeGuardStarLinearEncoding
import ResidualScopeGuardMiddleCutBarrierNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev J := encPair R U
private abbrev K := encPair J U
private abbrev T := encPair K N

private theorem read_poly : ComputableInPolyTime (fun p : Indexed × Nat => read p.1 p.2) K L := by
  simpa only [read,List.getD_eq_getElem?_getD] using listGetDWithInput (fst J U).fst' (snd J U) (0,false)

private theorem address_poly :
    ComputableInPolyTime (fun q : (Indexed × Nat) × Nat => address q.1.1.2 q.1.2 q.2) T N := by
  have i := unary_to_binary.comp (fst K N).fst'.snd'
  have j := unary_to_binary.comp (fst K N).snd'
  have slot := binary_add' (binary_mul' (const 3) i) j
  have cell := binary_add' (binary_mul' (const 14) slot) (snd K N)
  exact binary_add' (binary_mul' (const 2) cell) (const 1)

private theorem rename_poly :
    ComputableInPolyTime (fun q : (Indexed × Nat) × Nat => rename q.1.1 q.1.2 q.2) T N := by
  have source := binary_mul' (const 2) (read_poly.comp (fst K N)).fst'
  simpa only [rename,original,beq_iff_eq,Function.comp_apply] using
    (beq (snd K N) (const 0)).ite source address_poly

private theorem packet_poly :
    ComputableInPolyTime (fun p : Indexed × Nat => packet p.1 p.2) K C := by
  have p := (fst (encPair K R) L).fst'
  have lit := snd (encPair K R) L
  have renameLit := (rename_poly.comp (p.prod lit.fst')).prod lit.snd'
  have row := mapWithInput (f := fun (q : (Indexed × Nat) × Clause Nat) (l : Literal Nat) =>
    (rename q.1.1 q.1.2 l.1,l.2)) (snd K R) renameLit
  exact mapWithInput (f := fun (p : Indexed × Nat) (r : Clause Nat) => r.relabel (rename p.1 p.2))
    (const HornPair.demo) row

private theorem core_poly : ComputableInPolyTime core J R := by
  have input := id' (encIn := K)
  have name := address_poly.comp (input.prod (const 1))
  exact mapWithInput (f := fun (p : Indexed) j => (address p.2 j 1,(read p j).2))
    (const (encOut := encList U) (List.range 3)) (name.prod read_poly.snd')

private theorem block_poly : ComputableInPolyTime block J C := by
  have packets := flatMapWithInput (f := fun (p : Indexed) j => packet p j)
    (const (encOut := encList U) (List.range 3)) packet_poly
  exact cons' core_poly packets

theorem encode_poly : ComputableInPolyTime encode C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => block p) (zipIdx R) (block_poly.comp (snd C J))

def reduce (f : CNF Nat) : CNF Nat := encode (Barrier.source f)

theorem reduce_poly : ComputableInPolyTime reduce C C := encode_poly.comp Barrier.source_poly

theorem reduce_linear (f : CNF Nat) : HornPair.LinearThree (reduce f) ∧ reduce f ≠ [] :=
  ⟨encode_linear _,encode_nonempty (Barrier.source_shape f).2⟩

theorem reduce_preserves (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (encode_exact (fun r hr => ((Barrier.source_shape f).1 r hr).1)).trans (Barrier.source_exact f)

def Stalled (f : CNF Nat) : Prop := (∀ r ∈ f, r.length ≤ 3) ∧ solve f = none

def stalledSAT : Set (CNF Nat) := {f | Stalled f ∧ f.Satisfiable}

theorem reduce_stalled (f : CNF Nat) : Stalled (reduce f) := by
  obtain ⟨linear,nonempty⟩ := reduce_linear f
  exact ⟨fun r hr => (linear.1 r hr).1.le,LinearBarrier.solve_declines linear nonempty⟩

def stalledCheck (f : CNF Nat) : Bool := widthCheck f && (solve f == none)

theorem stalledCheck_exact (f : CNF Nat) : stalledCheck f = true ↔ Stalled f := by
  simp [stalledCheck,widthCheck,Stalled,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]

theorem stalledCheck_poly : ComputableInPolyTime stalledCheck C B := by
  have small : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B := by fun_prop
  have width := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3)) id' (small.comp (snd C R))
  exact bool_and' width (beq solve_poly (const none))

theorem stalled_npComplete : NPComplete C stalledSAT := by
  have lower : NPHard C stalledSAT := EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => by
    change (f ∈ EUThreeSAT) ↔ Stalled (reduce f) ∧ (reduce f).Satisfiable
    exact ((and_iff_right (reduce_stalled f)).trans (reduce_preserves f)).symm⟩
  have upper : PolyTimeReducible C C stalledSAT ThreeSAT := by
    refine ⟨fun f => if stalledCheck f then f else ([[]] : CNF Nat),
      stalledCheck_poly.ite id' (const [[]]),?_⟩
    intro f
    change (Stalled f ∧ f.Satisfiable) ↔ (if stalledCheck f then f else [[]]) ∈ ThreeSAT
    cases checked : stalledCheck f with
    | true =>
      have h := (stalledCheck_exact f).mp checked
      change (Stalled f ∧ f.Satisfiable) ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
      exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨h,p.2⟩⟩
    | false =>
      have no : ¬ Stalled f := fun h => Bool.false_ne_true (checked.symm.trans ((stalledCheck_exact f).mpr h))
      simp [no,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,lower⟩

theorem P_eq_NP_if_linear_decided (decider : CNF Nat → Bool) (native : ComputableInPolyTime decider C B)
    (correct : ∀ f, HornPair.LinearThree f → f ≠ [] → (decider f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨decider ∘ reduce,native.comp reduce_poly,fun f => ?_⟩
    have shape := reduce_linear f
    exact ((correct (reduce f) shape.1 shape.2).trans (reduce_preserves f)).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

theorem fixture_comparison :
    solve HornPair.exampleUnsat = none ∧ (¬ HornPair.exampleUnsat.Satisfiable) ∧
      solve HornPair.exampleSat = none ∧ HornPair.exampleSat.Satisfiable :=
  ⟨LinearBarrier.solve_declines HornPair.example_linear (by decide +kernel),HornPair.example_unsat,
    LinearBarrier.solve_declines HornPair.example_sat_linear (by decide +kernel),HornPair.example_sat⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
