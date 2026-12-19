import ModThreeResiduePairs
import ModThreePairMasksParallelPivotNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResiduePairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encElem
private abbrev B := encBool
abbrev encEntry := encPair N E
abbrev encBan := encPair encEntry encEntry
abbrev encState := encList encBan
private abbrev P := encEntry
private abbrev R := encBan
private abbrev S := encState
private abbrev V := encList N
private abbrev J := encPair S N
private abbrev W := encWord
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev K := encPair B B
private abbrev O := encOption B

set_option maxHeartbeats 2700000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

theorem names_poly : ComputableInPolyTime names S V :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp
    (listAppend' (map (fst P P).fst') (map (snd P P).fst'))

private theorem banned_poly :
    ComputableInPolyTime (fun p : State × Entry => banned p.1 p.2) (encPair S P) B := by
  let v := snd S P
  exact contains (fst S P) (v.prod v)

private theorem redundant_poly :
    ComputableInPolyTime (fun p : State × Ban => redundant p.1 p.2) (encPair S R) B := by
  let row := snd S R
  let src := fst S R
  let same := beq row.fst'.fst' row.snd'.fst'
  let off := bne row.fst'.snd' row.snd'.snd'
  let first := banned_poly.comp (src.prod row.fst')
  let last := banned_poly.comp (src.prod row.snd')
  exact same.ite off (bool_or' first last)

theorem prune_poly : ComputableInPolyTime prune S S :=
  filterWithInput (test := fun (s : State) r => !redundant s r) id'
    (bool_not.comp redundant_poly)

private theorem free_poly :
    ComputableInPolyTime (fun p : State × Entry => free p.1 p.2) (encPair S P) B := by
  let I := encPair S P
  let x := (fst I R).snd'
  let row := snd I R
  exact allWithInput (test := fun (p : State × Entry) r => r.1 != p.2 && r.2 != p.2)
    (fst S P) (bool_and' (bne row.fst' x) (bne row.snd' x))

private theorem candidates_poly : ComputableInPolyTime candidates S (encList P) := by
  let add := mapWithInput (f := fun (p : State × Nat) c => (p.2,c))
    (const (encOut := W) PlanePivot.residues) ((fst J E).snd'.prod (snd J E))
  exact flatMapWithInput (f := fun (_ : State) v => PlanePivot.residues.map (v,·)) names_poly add

theorem choose_poly : ComputableInPolyTime choose S (encOption P) :=
  findWithInput (test := fun (s : State) p => free s p) candidates_poly free_poly

private theorem erase_poly :
    ComputableInPolyTime (fun p : State × Nat => erase p.1 p.2) J S := by
  let name := (fst J R).snd'
  let row := snd J R
  exact filterWithInput (test := fun (p : State × Nat) r => r.1.1 != p.2 && r.2.1 != p.2)
    (fst S N) (bool_and' (bne row.fst'.fst' name) (bne row.snd'.fst' name))

theorem step_poly : ComputableInPolyTime step S S :=
  optionElimWithInput (body := fun (s : State) (p : Entry) => erase s p.1)
    choose_poly id' (erase_poly.comp ((fst S P).prod (snd S P).fst'))

theorem trim_poly : ComputableInPolyTime trim S S := by
  have loop : ComputableInPolyTime (fun s : State => (step^[s.length]) s) S S :=
    .iterate_of_bounded_growth (length_list R) id' step_poly (growth := 0) (fun s => by
      simpa using length_encList_sublist R (step_sublist s))
  exact loop.comp prune_poly

private theorem domain_poly :
    ComputableInPolyTime (fun p : State × Nat => domain p.1 p.2) J W := by
  let x := fst J E
  let pair := x.snd'.prod (snd J E)
  exact filterWithInput (test := fun (p : State × Nat) c => !banned p.1 (p.2,c))
    (const (encOut := W) PlanePivot.residues) (bool_not.comp (banned_poly.comp (x.fst'.prod pair)))

private theorem decode_poly :
    ComputableInPolyTime (fun p : (State × Nat) × Bool => decode p.1.1 p.1.2 p.2) (encPair J B) E := by
  let d := domain_poly.comp (fst J B)
  let hd := listHeadDWithInput d (const (0 : F))
  let tl := listHeadDWithInput ((listTail E).comp d) hd
  let run := (snd J B).ite tl hd
  refine run.of_enc_eq ?_
  intro p
  cases b : p.2 <;> cases ds : domain p.1.1 p.1.2 with
  | nil => simp [decode,ds]
  | cons x xs => cases xs <;> simp [decode,ds]

theorem empty_poly : ComputableInPolyTime empty S B :=
  anyWithInput (test := fun s v => (domain s v).isEmpty) names_poly
    ((listIsEmpty' E).comp domain_poly)

theorem narrow_poly : ComputableInPolyTime narrow S B :=
  allWithInput (test := fun s v => (domain s v).length ≤ 2)
    names_poly (unary_le' ((length_list E).comp domain_poly) (const 2))

private theorem clause_poly :
    ComputableInPolyTime (fun p : Ban × (Bool × Bool) => clause p.1 p.2) (encPair R K) (encList L) := by
  let r := fst R K
  let b := snd R K
  let x := r.fst'.fst'.prod (bool_not.comp b.fst')
  let y := r.snd'.fst'.prod (bool_not.comp b.snd')
  exact cons' x (cons' y (const []))

private theorem badBits_poly :
    ComputableInPolyTime (fun p : (State × Ban) × (Bool × Bool) => badBits p.1.1 p.1.2 p.2)
      (encPair (encPair S R) K) B := by
  let I := encPair S R
  let s := (fst I K).fst'
  let r := (fst I K).snd'
  let k := snd I K
  let left := decode_poly.comp ((s.prod r.fst'.fst').prod k.fst')
  let right := decode_poly.comp ((s.prod r.snd'.fst').prod k.snd')
  exact bool_and' (beq left r.fst'.snd') (beq right r.snd'.snd')

private theorem compileRow_poly :
    ComputableInPolyTime (fun p : State × Ban => compileRow p.1 p.2) (encPair S R) C := by
  let I := encPair S R
  let picks := filterWithInput (test := fun (p : State × Ban) d => badBits p.1 p.2 d)
    (const (encOut := encList K) pairs) badBits_poly
  exact mapWithInput (f := fun (p : State × Ban) d => clause p.2 d)
    picks (clause_poly.comp ((fst I K).snd'.prod (snd I K)))

theorem compile_poly : ComputableInPolyTime compile S C :=
  flatMapWithInput (f := fun s r => compileRow s r) id' compileRow_poly

theorem solve_poly : ComputableInPolyTime solve S O := by
  let compact := ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp compile_poly))
  exact (empty_poly.ite (const (some false)) (narrow_poly.ite compact (const none))).comp trim_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResiduePairs
