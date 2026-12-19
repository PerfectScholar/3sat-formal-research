import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxCompile

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 21500
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev P := encPair B (encPair B (encPair B B))
private abbrev Ps := encList P
private abbrev InputCode := encPair K (encPair K Ps)
private abbrev ResultCode := encPair K C
private abbrev Out := encOption ResultCode
private abbrev Emission := encPair K (encPair N (encPair N P))

private theorem missing_poly : ComputableInPolyTime missing Ps Ps :=
  filterWithInput (test := fun (table : List Phase) p => !table.contains p)
    (const (encIn := Ps) (encOut := Ps) phaseBank)
    (bool_not.comp (contains (fst Ps P) (snd Ps P)))

private theorem available_poly :
    ComputableInPolyTime (fun d : Names × Names => available d.1 d.2) (encPair K K) K := by
  let ports := (fst (encPair K K) N).fst'
  let chosen := snd (encPair K K) N
  let off := bool_not.comp (contains ports chosen)
  let possible := filterWithInput (test := fun (d : Names × Names) x => !d.1.contains x) (snd K K) off
  let unique := (AutarkyProfile.dedup_poly N).comp possible
  exact listTakeWithInput unique (const (encOut := encUnary) 2)

private theorem pinCheck_poly : ComputableInPolyTime pinCheck K B := by
  let len := beq (length_list N) (const 5)
  let unique := beq (AutarkyProfile.dedup_poly N) id'
  exact bool_and' len unique

theorem emit_poly :
    ComputableInPolyTime (fun d : Names × Nat × Nat × Phase => emit d.1 d.2.1 d.2.2.1 d.2.2.2)
      Emission C := by
  let ports := fst K (encPair N (encPair N P))
  let data := snd K (encPair N (encPair N P))
  let u := data.fst'
  let v := data.snd'.fst'
  let hole := data.snd'.snd'
  let name (i : Nat) := listGetDWithInput ports (const (encOut := encUnary) i) 0
  let x0 := (name 0).prod (const (encOut := B) false)
  let x1 := (name 1).prod hole.fst'
  let x2 := (name 2).prod hole.snd'.fst'
  let x3 := (name 3).prod hole.snd'.snd'.fst'
  let x4 := (name 4).prod hole.snd'.snd'.snd'
  let u0 := u.prod (const (encOut := B) false)
  let u1 := u.prod (const (encOut := B) true)
  let v0 := v.prod (const (encOut := B) false)
  let v1 := v.prod (const (encOut := B) true)
  let nil := const (encIn := Emission) (encOut := R) []
  let first := cons' x0 (cons' x1 (cons' u1 nil))
  let second := cons' u0 (cons' x2 (cons' v1 nil))
  let third := cons' v0 (cons' x3 (cons' x4 nil))
  let emitCode := cons' first (cons' second (cons' third (const (encOut := C) [])))
  exact emitCode.of_enc_eq (fun _ => by apply congrArg C; simp [emit,pin,List.getD_eq_getElem?_getD])

private def defaultPhase : Phase := (false,false,false,false)

private theorem compile_guard (q : Input) :
    compile q = (if (pinCheck q.1 && ((available q.1 q.2.1).length == 2) &&
      ((missing q.2.2).length == 1)) then
      some (available q.1 q.2.1,emit q.1 ((available q.1 q.2.1).getD 0 0)
        ((available q.1 q.2.1).getD 1 0) ((missing q.2.2).headD defaultPhase)) else none) := by
  cases valid : pinCheck q.1
  · simp [compile,valid]
  · cases picks : available q.1 q.2.1 with
    | nil => simp [compile,valid,picks]
    | cons u rest =>
      cases rest with
      | nil => simp [compile,valid,picks]
      | cons v rest =>
        cases rest with
        | cons w rest => simp [compile,valid,picks]
        | nil =>
          cases misses : missing q.2.2 with
          | nil => simp [compile,valid,picks,misses]
          | cons h rest => cases rest <;> simp [compile,valid,picks,misses]

theorem compile_poly : ComputableInPolyTime compile InputCode Out := by
  let p := fst K (encPair K Ps)
  let data := snd K (encPair K Ps)
  let pool := available_poly.comp (p.prod data.fst')
  let holes := missing_poly.comp data.snd'
  let pairCount := beq ((length_list N).comp pool) (const 2)
  let singleHole := beq ((length_list P).comp holes) (const 1)
  let checked := bool_and' (bool_and' (pinCheck_poly.comp p) pairCount) singleHole
  let u := listGetDWithInput pool (const (encOut := encUnary) 0) 0
  let v := listGetDWithInput pool (const (encOut := encUnary) 1) 0
  let h := listHeadDWithInput holes (const defaultPhase)
  let code := emit_poly.comp (p.prod (u.prod (v.prod h)))
  let pack := (optionSome ResultCode).comp (pool.prod code)
  exact (checked.ite pack (const (encOut := Out) none)).of_enc_eq
    (fun q => congrArg Out (compile_guard q))

#print axioms emit_poly
#print axioms compile_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
