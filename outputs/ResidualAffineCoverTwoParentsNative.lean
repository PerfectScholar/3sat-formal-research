import ResidualAffineCoverTwoParentsSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoParents

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials bottom strip)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage (mass)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev E := encEqn
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev P := encPair G G
private abbrev T := encPair G P
private abbrev R := encList T
private abbrev S := encPair Q R
private abbrev I := encPair P D
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B

set_option maxRecDepth 16000
set_option maxHeartbeats 5100000
attribute [local irreducible] ComputableInPolyTime

theorem misses_poly : ComputableInPolyTime misses (encPair G P) B := by
  let whole := encPair G P
  let first := encPair whole E
  let second := fst first E
  let l := AffineWidthTwo.negate_poly.comp second.snd'
  let r := AffineWidthTwo.negate_poly.comp (snd first E)
  let base := second.fst'.fst'
  let clash := XORSAT.computableInPolyTime_solve.comp (cons' l (cons' r base))
  have arm : ComputableInPolyTime (fun p : (Equations × Parents) × Eqn =>
      p.1.2.2.any (fun e => XORSAT.solve (AffineWidthTwo.negate p.2 :: AffineWidthTwo.negate e :: p.1.1)))
      first B :=
    anyWithInput (test := fun (p : (Equations × Parents) × Eqn) e =>
      XORSAT.solve (AffineWidthTwo.negate p.2 :: AffineWidthTwo.negate e :: p.1.1))
      (fst whole E).snd'.snd' clash
  exact anyWithInput (test := fun (p : Equations × Parents) e =>
    p.2.2.any (fun f => XORSAT.solve (AffineWidthTwo.negate e :: AffineWidthTwo.negate f :: p.1)))
    (snd G P).fst' arm

theorem covers_poly : ComputableInPolyTime covers (encPair I P) B := by
  let base := encPair I P
  let p := fst base G
  let d := snd base G
  let old := p.fst'.fst'
  let meet := listAppend' (listAppend' old.snd' d) old.fst'
  let check := bool_not.comp (misses_poly.comp (meet.prod p.snd'))
  exact allWithInput (test := fun (p : Context × Parents) d =>
    !misses ((p.1.1.2 ++ d) ++ p.1.1.1,p.2)) (fst I P).snd' check

private theorem withLeft_poly : ComputableInPolyTime (fun p : Context × Equations => withLeft p.1 p.2)
    (encPair I G) (encOption P) := by
  let input := encPair I G
  let pair := fst input G
  let options := cons' (const bottom) (fst I G).snd'
  let test := covers_poly.comp (pair.fst'.prod (pair.snd'.prod (snd input G)))
  have found : ComputableInPolyTime (fun p : Context × Equations =>
      (bottom :: p.1.2).find? fun r => covers (p.1,(p.2,r))) input (encOption G) :=
    findWithInput (test := fun (p : Context × Equations) r => covers (p.1,(p.2,r))) options test
  exact optionMapWithInput (f := fun (p : Context × Equations) r => (p.2,r)) found
    (pair.snd'.prod (snd input G))

theorem pickParents_poly : ComputableInPolyTime pickParents I (encOption P) :=
  findSome_poly (offer := withLeft) (cons' (const bottom) (snd P D)) withLeft_poly

theorem tryChild_poly :
    ComputableInPolyTime (fun p : Query × Equations => tryChild p.1 p.2) (encPair Q G) (encOption T) := by
  let arg := encPair Q G
  let q := fst Q G
  let child := snd Q G
  let rest := AffineCoverLeaf.strip_poly.comp (q.snd'.prod child)
  let ctx := (q.fst'.prod child).prod rest
  let old := AffineCoverLeaf.parent_poly.comp ctx
  let fallback := pickParents_poly.comp ctx
  let found := (optionSome P).comp ((snd arg G).prod (const (encOut := G) bottom))
  let answer := optionElimWithInput (body := fun (_ : Query × Equations) d => some (d,bottom))
    old fallback found
  let done := optionMapWithInput (f := fun (p : Query × Equations) parents => (p.2,parents))
    answer ((fst arg P).snd'.prod (snd arg P))
  refine done.of_enc_eq (fun p => ?_)
  unfold tryChild
  dsimp only [Function.comp_apply]
  cases AffineCoverLeaf.parent ((p.1.1,p.2),strip p.1.2 p.2) <;> rfl

theorem pick_poly : ComputableInPolyTime pick Q (encOption T) :=
  findSome_poly (offer := tryChild) (snd G D) tryChild_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  let st := fst S T
  let move := snd S T
  let base := st.fst'.fst'
  let rem := AffineCoverLeaf.strip_poly.comp (st.fst'.snd'.prod move.fst')
  let trail := cons' move st.snd'
  let update := (base.prod rem).prod trail
  exact optionElimWithInput (body := fun (st : State) (t : Transfer) =>
    ((st.1.1,strip st.1.2 t.1),t :: st.2)) (pick_poly.comp (fst Q R)) id' update

private def stateBound (n : Nat) : Nat := 2*n+1 + n*(2*(5*(n+(G bottom).length)+2)+1)

theorem sweep_size (q : Query) (i : Nat) (count : i ≤ q.2.length) :
    (S (advance^[i] (initial q))).length ≤ stateBound (Q q).length := by
  let n := (Q q).length
  let st := (advance^[i]) (initial q)
  have inv := rounds_invariants q i
  have denialsSize : (D q.2).length ≤ n := length_le_encPair_right G D q
  have stSize : (Q st.1).length ≤ n := by
    have sub := length_encList_sublist G inv.2.1
    change (D st.1.2).length ≤ (D q.2).length at sub
    change (Q st.1).length ≤ (Q q).length
    have eq : st.1.1 = q.1 := inv.1
    simp only [Q,length_encPair,eq]
    exact Nat.add_le_add_left sub _
  have each (d : Equations) (ok : d = bottom ∨ d ∈ q.2) : (G d).length ≤ n+(G bottom).length := by
    rcases ok with rfl | used
    · exact Nat.le_add_left _ _
    · exact ((length_le_encList_of_mem G used).trans denialsSize).trans (Nat.le_add_right _ _)
  have termSize (t : Transfer) (used : t ∈ st.2) : (T t).length ≤ 5*(n+(G bottom).length)+2 := by
    obtain ⟨d,l,r⟩ := inv.2.2.2 t used
    have child := each t.1 (.inr d)
    have left := each t.2.1 l
    have right := each t.2.2 r
    simp only [T,P,length_encPair]
    omega
  have len : st.2.length ≤ n := inv.2.2.1.trans (count.trans
    ((length_le_length_encList G q.2).trans denialsSize))
  have trail : (R st.2).length ≤ n*(2*(5*(n+(G bottom).length)+2)+1) :=
    (length_encList_le T st.2 termSize).trans (Nat.mul_le_mul_right _ len)
  change (S st).length ≤ stateBound n
  have expanded : (S st).length = 2 * (Q st.1).length + 1 + (R st.2).length := length_encPair st
  rw [expanded]
  have leading : 2 * (Q st.1).length + 1 ≤ 2*n+1 := by omega
  exact Nat.add_le_add leading trail

theorem sweep_poly : ComputableInPolyTime sweep Q S := by
  have bound : Cslib.PolynomiallyBounded stateBound := by unfold stateBound; fun_prop
  exact iterate ((length_list G).comp (snd G D)) (id'.prod (const [])) advance_poly
    (PolyBounded.of_polynomiallyBounded (fun q : Query => (Q q).length) bound) sweep_size

private theorem budget_poly : ComputableInPolyTime budget Q U := by
  let original := snd G D
  let rows := (length_list E).comp ((flatten E).comp original)
  exact unary_mul' (const 3) (unary_add' rows (const 1))

theorem delta_poly :
    ComputableInPolyTime (fun p : (Nat × Equations) × Transfer => delta p.1.1 p.1.2 p.2)
      (encPair (encPair U G) T) N := by
  let room := fst (encPair U G) T
  let edge := snd (encPair U G) T
  let child := edge.fst'
  let lo := listAppend' child edge.snd'.fst'
  let hi := listAppend' child edge.snd'.snd'
  let both := listAppend' lo edge.snd'.snd'
  let weigh (g : ((Nat × Equations) × Transfer) → Equations)
      (gTime : ComputableInPolyTime g (encPair (encPair U G) T) G) :=
    AffineCoverLeaf.mass_poly.comp (room.fst'.prod (room.snd'.prod gTime))
  exact binary_sub' (binary_add' (weigh _ child) (weigh _ both))
    (binary_add' (weigh _ lo) (weigh _ hi))

private theorem total_poly :
    ComputableInPolyTime (fun p : (Nat × Equations) × Trail => total p.1.1 p.1.2 p.2)
      (encPair (encPair U G) R) N := by
  let arg := encPair (encPair U G) R
  let q := fst arg T
  let move := snd arg T
  exact binary_sum.comp (mapWithInput
    (f := fun (p : (Nat × Equations) × Trail) t => delta p.1.1 p.1.2 t)
    (snd (encPair U G) R) (delta_poly.comp (q.fst'.prod move)))

theorem run_poly : ComputableInPolyTime run Q O := by
  let base := fst G D
  let ready := XORSAT.computableInPolyTime_solve.comp base
  let state := sweep_poly
  let found := (listIsEmpty' G).comp state.fst'.snd'
  let covered := total_poly.comp ((budget_poly.prod base).prod state.snd')
  let capacity := binary_pow' (const 2) budget_poly
  exact ready.ite (found.ite ((optionSome B).comp (binary_lt' covered capacity)) (const none)) (const (some false))

#print axioms misses_poly
#print axioms covers_poly
#print axioms pickParents_poly
#print axioms tryChild_poly
#print axioms pick_poly
#print axioms advance_poly
#print axioms sweep_size
#print axioms sweep_poly
#print axioms delta_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoParents
