import ResidualAffineUnitPropagation
import ResidualAffineCollectiveFusionNative

namespace CanonicalResidual.PhaseJoin.AffineUnitPropagation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn)
open AffineDenialFusion (Query encQuery pool_poly)
open AffineCollectiveFusion (active_poly asEquation_poly containment_poly restricted_poly decideTarget_poly)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encTest := encPair encQuery encRow

private theorem ready_poly : ComputableInPolyTime ready (encPair encSystem encRow) encBool :=
  unary_le' ((length_list encLit).comp active_poly) (const 1)

attribute [local irreducible] ready AffineCollectiveFusion.active AffineCollectiveFusion.asEquation

set_option maxHeartbeats 2000000 in
private theorem step_poly : ComputableInPolyTime step encQuery encQuery := by
  let p := fst encQuery encRow
  let c := snd encQuery encRow
  let rows := snd encSystem encCNF
  let base := fst encSystem encCNF
  let probe := p.fst'.prod c
  let accept (q : Query) (c : Clause Nat) : Bool := ready (q.1,c)
  have check : ComputableInPolyTime (fun p => accept p.1 p.2) (encPair encQuery encRow) encBool := ready_poly.comp probe
  have chosen := filterWithInput (test := accept) rows check
  have held := filterWithInput (test := fun (q : Query) c => !accept q c) rows (bool_not.comp check)
  have replace := mapWithInput (f := fun (q : Query) c => AffineCollectiveFusion.asEquation (AffineCollectiveFusion.active (q.1,c)))
    chosen (asEquation_poly.comp (active_poly.comp probe))
  exact (listAppend' replace base).prod held

private theorem available_poly : ComputableInPolyTime available encCNF encSystem := by
  have machine := cons' (const (⟨[],true⟩ : Eqn)) ((map AffineClauseLearning.pin_poly).comp (flatten encLit))
  exact machine.of_enc_eq (fun f => by
    simp only [available,List.flatMap_id,Function.comp_apply]
    rfl)

private theorem enc_bound (xs allowed : Equations) (sub : xs ⊆ allowed) :
    (encSystem xs).length ≤ xs.length * (encSystem allowed).length := by
  induction xs with
  | nil =>
    change ((encList encEqn) []).length ≤ _
    simp
  | cons e es ih =>
    have head := length_encList_sublist encEqn (List.singleton_sublist.mpr (sub List.mem_cons_self))
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    change ((encList encEqn) es).length ≤ es.length * ((encList encEqn) allowed).length at tail
    change ((encList encEqn) (e::es)).length ≤ (e::es).length * ((encList encEqn) allowed).length
    simp only [encList_cons,length_frame,List.length_append,encList_nil,List.length_nil,Nat.add_zero] at head
    simp only [encList_cons,length_frame,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem normalize_poly : ComputableInPolyTime normalize encQuery encQuery := by
  let F := fst encSystem encCNF
  let C := snd encSystem encCNF
  let count := (length_list encRow).comp C
  let allowed := listAppend' F (available_poly.comp C)
  have tally := unary_add' ((length_list encEqn).comp F) count
  have terms : PolyBounded (fun q : Query => (encQuery q).length) (fun q => q.1.length + q.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using tally.polyBounded_length
  have storage := terms.mul allowed.polyBounded_length
  have bound := (((PolyBounded.const 2).mul storage).add (.const 1)).add C.polyBounded_length
  refine iterateWith (par := id) (step := fun (_ : Query) => step) id' count id'
    (step_poly.comp (snd encQuery encQuery)) bound ?_
  intro q i _
  obtain ⟨affine,ordinary,count⟩ := iterate_scope q i
  let current := step^[i] q
  have amount : current.1.length ≤ q.1.length + q.2.length := by
    change current.1.length + current.2.length = q.1.length + q.2.length at count
    omega
  have bits := (enc_bound _ _ affine).trans (Nat.mul_le_mul_right _ amount)
  have keep := length_encList_sublist encRow ordinary
  change (encCNF current.2).length ≤ (encCNF q.2).length at keep
  change (encQuery current).length ≤ 2 * ((q.1.length + q.2.length) * (encSystem (q.1 ++ available q.2)).length)
    + 1 + (encCNF q.2).length
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ bits) _) keep

theorem refute_poly : ComputableInPolyTime refute encQuery encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp ((fst encSystem encCNF).comp normalize_poly))

theorem fuses_poly : ComputableInPolyTime fuses encTest encBool :=
  bool_and' containment_poly (refute_poly.comp restricted_poly)

attribute [local irreducible] fuses AffineCollectiveFusion.clauseSAT

set_option maxHeartbeats 2000000 in
theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) := by
  have target : ComputableInPolyTime findTarget encQuery (encOption encRow) :=
    findWithInput (test := fun q t => fuses (q,t))
    (listAppend' (snd encSystem encCNF) pool_poly) fuses_poly
  exact optionMapWithInput (f := fun q t => AffineCollectiveFusion.clauseSAT (q.1,t)) target decideTarget_poly

end CanonicalResidual.PhaseJoin.AffineUnitPropagation

#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.normalize_poly
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.solve_poly
