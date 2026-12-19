import ResidualCyclicWindowRelativeBinaryArmImage
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F

theorem board_poly : ComputableInPolyTime board U F := by
  let n := unary_to_binary.comp (fst U U)
  let v := unary_to_binary.comp (snd U U)
  let left := v.prod (const (encOut := B) false)
  let right := (binary_add' n v).prod (const (encOut := B) true)
  let clause := cons' left (cons' right (const (encOut := R) []))
  let run := mapWithInput (f := fun (k i : Nat) => [(i,false),(k+i,true)]) range clause
  unfold board
  exact run

private theorem slots_poly : ComputableInPolyTime slots F U :=
  unary_mul' (const (encOut := U) 3) (length_list R)

private theorem tripleAt_poly : ComputableInPolyTime (fun i : Nat => 3*i) U N :=
  binary_mul' (const (encOut := N) 3) unary_to_binary

private theorem parityRow_poly : ComputableInPolyTime parityRow U E := by
  let b := tripleAt_poly
  let v := cons' b (cons' (binary_add' b (const 1))
    (cons' (binary_add' b (const 2)) (const (encOut := encList N) [])))
  unfold parityRow
  exact encAffineEquation_mk_polyTime N v (const true)

private theorem getAt_poly (j : Nat) :
    ComputableInPolyTime (fun r : Clause Nat => r[j]?) R (encOption L) := by
  let lift := map (optionSome L)
  let run := listGetDWithInput lift (const (encOut := U) j) none
  exact run.of_enc_eq (fun r => by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases r[j]? <;> rfl)

private theorem link_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Option (Literal Nat) => link p.1.1 p.1.2 p.2)
    (encPair (encPair N N) (encOption L)) E := by
  let P := encPair N N
  let ctx := fst P (encOption L)
  let base := binary_add' ctx.fst' ctx.snd'
  let plain := encAffineEquation_mk_polyTime N
    (cons' base (const (encOut := encList N) [])) (const false)
  let loc := fst (encPair P (encOption L)) L
  let n := loc.fst'.fst'
  let lit := snd (encPair P (encOption L)) L
  let src := binary_add' (binary_mul' (const 2) n) lit.fst'
  let pair := cons' (base.comp loc) (cons' src (const (encOut := encList N) []))
  let wire : ComputableInPolyTime
      (fun p : ((Nat × Nat) × Option (Literal Nat)) × Literal Nat =>
        (⟨[p.1.1.1+p.1.1.2,sourceName p.1.1.1 p.2.1],!p.2.2⟩ : AffineEquation Nat))
      (encPair (encPair P (encOption L)) L) E :=
    encAffineEquation_mk_polyTime N pair (bool_not.comp lit.snd')
  exact (optionElimWithInput
    (body := fun (p : (Nat × Nat) × Option (Literal Nat)) l =>
      (⟨[p.1.1+p.1.2,sourceName p.1.1 l.1],!l.2⟩ : AffineEquation Nat))
    (snd P (encOption L)) plain wire).of_enc_eq
    (fun p => by rcases p with ⟨⟨k,v⟩,l⟩; cases l <;> rfl)

attribute [local irreducible] link parityRow in
private theorem block_poly : ComputableInPolyTime
    (fun p : Nat × (Clause Nat × Nat) => parityRow p.2.2 :: linksAt p.1 p.2.1 p.2.2)
    (encPair N (encPair R U)) G := by
  let k := fst N (encPair R U)
  let r := (snd N (encPair R U)).fst'
  let i := (snd N (encPair R U)).snd'
  let base := tripleAt_poly.comp i
  let go (j : Nat) := link_poly.comp ((k.prod (binary_add' base (const j))).prod ((getAt_poly j).comp r))
  unfold linksAt
  exact cons' (parityRow_poly.comp i) (cons' (go 0) (cons' (go 1) (cons' (go 2) (const (encOut := G) []))))

attribute [local irreducible] slots parityRow linksAt in
theorem affine_poly : ComputableInPolyTime affine F G := by
  let X := encPair F N
  let Zi := encPair R U
  let each := block_poly.comp ((fst X Zi).snd'.prod (snd X Zi))
  let collect := flatMapWithInput
    (f := fun (q : CNF Nat × Nat) (r : Clause Nat × Nat) => parityRow r.2 :: linksAt q.2 r.1 r.2)
    ((zipIdx R).comp (fst F N)) each
  unfold affine
  exact collect.comp (id'.prod (unary_to_binary.comp slots_poly))

theorem encode_poly : ComputableInPolyTime encode F S :=
  affine_poly.prod (board_poly.comp slots_poly)

def source (f : CNF Nat) : CNF Nat :=
  if f.all (fun r => decide (r.length ≤ 3)) then f else [[]]

theorem source_width (f : CNF Nat) : ∀ r ∈ source f,r.length ≤ 3 := by
  unfold source
  split
  · rename_i hit
    exact fun r used => of_decide_eq_true (List.all_eq_true.mp hit r used)
  · simp

theorem source_exact (f : CNF Nat) : (source f).Satisfiable ↔ f ∈ ThreeSAT := by
  unfold source
  split
  · rename_i ok
    change f.Satisfiable ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    exact ⟨fun yes => ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr),yes⟩,And.right⟩
  · rename_i fail
    change (∃ a,CNF.eval a ([[]] : CNF Nat) = true) ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    exact iff_of_false (by simp [CNF.eval_cons,Clause.eval_nil])
      (fun h => fail (List.all_eq_true.mpr fun r hr => decide_eq_true (h.1 r hr)))

def image (f : CNF Nat) : State := encode (source f)

theorem image_poly : ComputableInPolyTime image F S :=
  encode_poly.comp ((computableInPolyTime_all_length_le 3).ite id' (const [[]]))

theorem image_exact (f : CNF Nat) : Satisfiable (image f) ↔ f ∈ ThreeSAT :=
  (encode_sat (source_width f)).trans (source_exact f)

theorem P_eq_NP_of_arm_image_solver (decideState : State → Bool)
    (cost : ComputableInPolyTime decideState S B)
    (correct : ∀ f,decideState (image f) = true ↔ Satisfiable (image f))
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc :=
  ThreeSAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨decideState ∘ image,cost.comp image_poly,fun f => ((correct f).trans (image_exact f)).symm⟩) enc

#print axioms board_poly
#print axioms encode_poly
#print axioms image_poly
#print axioms image_exact
#print axioms P_eq_NP_of_arm_image_solver

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage
