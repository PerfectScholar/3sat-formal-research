import ResidualPhaseRelativeBorderPortChainLocalWireRelaxations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable)
open OverlapSubsumption (AlignedTables)

private abbrev U := encUnary
private abbrev V := encNat
private abbrev B := encBool
private abbrev L := encPair V B
private abbrev R := encList L
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev I := encPair U encCNF
private abbrev Positions := encPair U U

set_option maxHeartbeats 2200000

private theorem litAt_poly : ComputableInPolyTime
    (fun q : CNF Nat × (Nat × Nat) => litAt q.1 q.2.1 q.2.2) (encPair encCNF Positions) L := by
  let pos := snd encCNF Positions
  exact listGetDWithInput (listGetDWithInput (fst encCNF Positions) pos.fst' ([] : Clause Nat))
    pos.snd' ((0,false) : Literal Nat)

private theorem tag_poly (offset : Nat) :
    ComputableInPolyTime (fun q : Nat × Nat => 4*Nat.pair q.1 q.2+offset) Positions V :=
  binary_add' (binary_mul' (const 4) (binary_pair' (unary_to_binary.comp (fst U U))
    (unary_to_binary.comp (snd U U)))) (const offset)

private theorem node_poly : ComputableInPolyTime
    (fun q : CNF Nat × (Nat × Nat) => node q.1 q.2.1 q.2.2) (encPair encCNF Positions) V := by
  let place := snd encCNF Positions
  let clause := unary_div' place.fst' (const 3)
  let slot := unary_mod' place.fst' (const 3)
  let lit := litAt_poly.comp ((fst encCNF Positions).prod (clause.prod slot))
  let machine := (beq place.snd' (const 0)).ite (binary_mul' (const 4) lit.fst') ((tag_poly 1).comp place)
  apply machine.of_enc_eq
  rintro ⟨f,p,j⟩
  by_cases zero : j=0 <;> simp [node,owner,hub,point,zero]

private theorem clauseTable_poly : ComputableInPolyTime
    (fun q : (Nat × CNF Nat) × Nat => tableAt q.1.1 q.1.2 (.clause q.2)) (encPair I U) C := by
  let job := encPair I U
  let ctx := fst job U
  let slot := snd job U
  let port := unary_add' (unary_mul' (const 3) ctx.snd') slot
  let tip := unary_succ.comp ctx.fst'.fst'
  let label := (tag_poly 1).comp (port.prod tip)
  let literal := litAt_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.prod slot))
  have literals : ComputableInPolyTime
      (fun q : (Nat × CNF Nat) × Nat => clauseAt q.1.1 q.1.2 q.2) job R :=
    mapWithInput (f := fun (q : (Nat × CNF Nat) × Nat) j => occurrence q.1.1 q.1.2 q.2 j)
      (const (List.range 3)) (label.prod literal.snd')
  exact BlindTriples.tableOf_poly.comp literals

private theorem orTable_poly : ComputableInPolyTime (fun q : Nat × Nat × Nat => orTable q.1 q.2.1 q.2.2)
    (encPair V (encPair V V)) C := by
  let data := id' (encIn := encPair V (encPair V V))
  exact encConstraint_mk_polyTime (const (⟨3,orRows⟩ : Table))
    (cons' data.fst' (cons' data.snd'.fst' (cons' data.snd'.snd' (const []))))

private theorem gateTable_poly (right : Bool) : ComputableInPolyTime
    (fun q : ((Nat × CNF Nat) × Nat) × Nat =>
      tableAt q.1.1.1 q.1.1.2 (.gate q.1.2 q.2 right)) (encPair (encPair I U) U) C := by
  let ctx := fst (encPair I U) U
  let edge := snd (encPair I U) U
  let dest := unary_add' edge (const (if right then 1 else 0))
  let out := node_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.prod dest))
  let wire := ctx.snd'.prod edge
  exact orTable_poly.comp (out.prod (((tag_poly 2).comp wire).prod ((tag_poly 3).comp wire)))

private theorem gatePair_poly : ComputableInPolyTime
    (fun q : ((Nat × CNF Nat) × Nat) × Nat =>
      [tableAt q.1.1.1 q.1.1.2 (.gate q.1.2 q.2 false),tableAt q.1.1.1 q.1.1.2 (.gate q.1.2 q.2 true)])
    (encPair (encPair I U) U) E :=
  cons' (gateTable_poly false) (cons' (gateTable_poly true) (const []))

private theorem wire_poly : ComputableInPolyTime
    (fun q : (Nat × CNF Nat) × Nat => (List.range (q.1.1+1)).flatMap (fun e =>
      [tableAt q.1.1 q.1.2 (.gate q.2 e false),tableAt q.1.1 q.1.2 (.gate q.2 e true)]))
    (encPair I U) E := by
  let edges := range.comp (unary_succ.comp (fst I U).fst')
  exact flatMapWithInput
    (f := fun (q : (Nat × CNF Nat) × Nat) e =>
      [tableAt q.1.1 q.1.2 (.gate q.2 e false),tableAt q.1.1 q.1.2 (.gate q.2 e true)])
    edges gatePair_poly

theorem encode_uniform_poly : ComputableInPolyTime
    (fun q : Nat × CNF Nat => encode q.1 q.2) I E := by
  let count := (length_list R).comp (snd U encCNF)
  let rows := range.comp count
  let ports := range.comp (unary_mul' (const 3) count)
  have originals := mapWithInput
    (f := fun (q : Nat × CNF Nat) i => tableAt q.1 q.2 (.clause i)) rows clauseTable_poly
  have wires := flatMapWithInput
    (f := fun (q : Nat × CNF Nat) p => (List.range (q.1+1)).flatMap (fun e =>
      [tableAt q.1 q.2 (.gate p e false),tableAt q.1 q.2 (.gate p e true)])) ports wire_poly
  refine (listAppend' originals wires).of_enc_eq ?_
  intro q
  simp [encode,sites,List.map_append,List.map_flatMap,List.map_map,Function.comp_def]

attribute [local irreducible] encode

theorem encode_poly (k : Nat) : ComputableInPolyTime (encode k) encCNF E := by
  have fixed : ComputableInPolyTime (fun f : CNF Nat => (k,f)) encCNF I :=
    (const (encIn := encCNF) (encOut := U) k).prod (id' (encIn := encCNF))
  exact encode_uniform_poly.comp fixed

theorem P_eq_NP_of_joint_fixed_solver (k : Nat) (d : Tables → Bool)
    (native : ComputableInPolyTime d E B)
    (decides : ∀ g : Tables, AlignedTables g → (∀ c∈g, c.scope.length=3) → g≠[] → JointSupport k g →
      MixedClosure.byBinary g=g → MixedClosure.byAffine g=g →
      (d g=true ↔ g.Satisfiable Table.sem))
    {X : Type} (enc : X ↪ List Bool) : P enc=NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  let run (f : CNF Nat) := if f.isEmpty then true else if EUThreeSAT.syntaxCheck f then d (encode k f) else false
  have core := EUThreeSAT.computableInPolyTime_syntaxCheck.ite (native.comp (encode_poly k)) (const false)
  have program : ComputableInPolyTime run encCNF B := (listIsEmpty' R).ite (const true) core
  refine ⟨run,program,fun f => ?_⟩
  symm
  change run f=true ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases f with
  | nil => simp [run,CNF.IsExactThreeDistinct,CNF.Satisfiable]
  | cons r rest =>
    by_cases form : EUThreeSAT.syntaxCheck (r::rest)=true
    · have valid := (EUThreeSAT.syntaxCheck_iff _).mp form
      have stable := encode_mixed_fixed k (r::rest)
      have result := (decides _ (fun c hc => (encode_shape k _ c hc).1) (fun c hc => (encode_shape k _ c hc).2)
        (encode_nonempty (f := r::rest) (by simp) k) (encode_jointSupport k (r::rest)) stable.1 stable.2).trans
          (encode_exact valid k)
      simpa [run,form,valid] using result
    · have bad : ¬CNF.IsExactThreeDistinct (r::rest) := fun ok =>
        form ((EUThreeSAT.syntaxCheck_iff _).mpr ok)
      simp [run,form,bad]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires
