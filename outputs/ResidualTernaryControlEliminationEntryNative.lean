import ResidualTernaryControlEliminationEntry

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_poly)

private abbrev F := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev T := encPair L (encPair L L)
private abbrev R := encPair T (encPair N B)
private abbrev G := encList N
private abbrev W := encList B
private abbrev O := encOption B

private theorem groups_poly : ComputableInPolyTime groups encInput G :=
  (AutarkyProfile.dedup_poly N).comp (map (snd T (encPair N B)).fst')

private theorem groupRows_poly : ComputableInPolyTime (fun p : Input × Nat => groupRows p.1 p.2)
    (encPair encInput N) encInput := by
  let i := encPair encInput N
  let r := snd i R
  have test := beq r.snd'.fst' (fst i R).snd'
  exact filterWithInput (test := fun (p : Input × Nat) r => r.2.1 == p.2) (fst encInput N) test

private def zeroLabel (f : Input) : Input := f.map fun r => (r.1,(0,r.2.2))

private theorem specialize_constant_poly (v : Bool) :
    ComputableInPolyTime (fun f => specialize f (fun _ => v)) encInput F := by
  let rest := snd T (encPair N B)
  have shift : ComputableInPolyTime zeroLabel encInput encInput :=
    map ((fst T (encPair N B)).prod ((const (encOut := N) 0).prod rest.snd'))
  have result := Shared.specialize_poly.comp (shift.prod (const (encOut := W) [v]))
  apply result.of_enc_eq
  intro f
  apply congrArg F
  have read : lookup [v] 0 = v := by cases v <;> rfl
  simp only [specialize,zeroLabel,List.flatMap_map,Function.comp_apply,read]
  rfl

theorem load_poly : ComputableInPolyTime load encInput encState := by
  have block : ComputableInPolyTime (fun p : Input × Nat => blockFor p.1 p.2)
      (encPair encInput N) encBlock :=
    ((specialize_constant_poly false).prod (specialize_constant_poly true)).comp groupRows_poly
  have all := mapWithInput (f := blockFor) groups_poly block
  exact Context.binary_poly.prod ((AutarkyProfile.dedup_poly encBlock).comp all)

theorem prepare_poly : ComputableInPolyTime prepare F encState :=
  load_poly.comp (attach_poly.comp legalize_poly)

theorem wordFormula_poly : ComputableInPolyTime (fun p : State × List Bool => wordFormula p.1 p.2)
    (encPair encState W) F := by
  let base := encPair encState W
  let indexed := encPair encBlock encUnary
  let outer := fst base indexed
  let row := snd base indexed
  let bit := listGetDWithInput outer.snd' row.snd' false
  have emit : ComputableInPolyTime (fun p : (State × List Bool) × (Block × Nat) =>
      choosePhase p.2.1 (p.1.2.getD p.2.2 false)) (encPair base indexed) F :=
    bit.ite row.fst'.snd' row.fst'.fst'
  let s := fst encState W
  exact listAppend' s.fst' (flatMapWithInput (f := fun (p : State × List Bool) q =>
    choosePhase q.1 (p.2.getD q.2 false)) ((zipIdx encBlock).comp s.snd') emit)

private def wordTable (k : Nat) : List (List (List Bool)) := (List.range (k+1)).map bitWords

private theorem wordTable_read {k n : Nat} (fits : n ≤ k) : (wordTable k)[n]?.getD [] = bitWords n := by
  have slot : n < (wordTable k).length := by simpa [wordTable] using Nat.lt_succ_of_le fits
  rw [← List.getD_eq_getElem?_getD]
  rw [List.getD_eq_getElem _ _ slot]
  simp [wordTable]

theorem finish_poly (k : Nat) : ComputableInPolyTime (finish k) encState O := by
  let size := (length_list encBlock).comp (snd F encBank)
  let base := TwoSAT.computableInPolyTime_solve.comp (fst F encBank)
  have words := listGetDWithInput (const (encIn := encState) (encOut := encList (encList W)) (wordTable k)) size []
  have test := anyWithInput (test := fun (s : State) w => TwoSAT.solve (wordFormula s w)) words
    (TwoSAT.computableInPolyTime_solve.comp wordFormula_poly)
  let bound := unary_le' size (const k)
  have program := base.ite (bound.ite ((optionSome B).comp test) (const none)) (const (some false))
  apply program.of_enc_eq
  intro s
  cases good : TwoSAT.solve s.1
  · simp [finish,good]
  · by_cases fits : s.2.length ≤ k
    · simp [finish,good,fits,decideWords,wordTable_read fits]
    · simp [finish,good,fits]

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) F O :=
  (finish_poly k).comp (close_poly.comp prepare_poly)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) F O := by
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (attempt_poly k)
    (Context.decideCNF_poly k) ((optionSome B).comp (snd F B))
  exact machine.of_enc_eq fun f => by cases h : attempt k f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
