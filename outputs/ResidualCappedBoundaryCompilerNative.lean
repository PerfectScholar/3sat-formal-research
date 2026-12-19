import ResidualCappedBoundaryCompiler
import ResidualWideRelativeReportEliminationNative

namespace CanonicalResidual.CappedBoundaryCompiler

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build build_poly)
open WideRelativeCompletion.ReportElimination (check_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encList R
private abbrev C := encCNF
private abbrev Q := encPair C S
private abbrev I := encOracle
private abbrev Work := encPair I (encPair S R)
private abbrev OC := encOption C

set_option maxHeartbeats 1700000

theorem positive_poly : ComputableInPolyTime positive Ps S :=
  map (map (id'.prod (const (encOut := B) true)))

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem names_poly : ComputableInPolyTime names S Ns := by
  have flat : ComputableInPolyTime (fun ps : Cubes => ps.flatMap (List.map Prod.fst)) S Ns :=
    flatMapWithInput (f := fun (_ : Cubes) c => c.map Prod.fst) id' ((map (fst N B)).comp (snd S R))
  exact (AutarkyProfile.dedup_poly N).comp flat

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem implied_poly : ComputableInPolyTime (fun q : (Oracle × Cubes) × Clause Nat =>
    implied q.1.1 q.1.2 q.2) (encPair (encPair I S) R) B := by
  let T := encPair (encPair I S) R
  let input := fst T R
  let deny := (map flip_poly).comp input.snd'
  let req := listAppend' (snd T R) deny
  let test := bool_not.comp (check_poly.comp (input.fst'.fst'.prod req))
  exact allWithInput
    (test := fun (q : (Oracle × Cubes) × Clause Nat) p => !ProjectedPins.Shared.check q.1.1 (p ++ q.2.map flip))
    (fst (encPair I S) R).snd' test

attribute [local irreducible] ComputableInPolyTime encPair encList implied build names in
theorem hull_poly : ComputableInPolyTime hull Q C := by
  let setup := encPair (encPair I S) Ns
  let ps := snd C S
  let catalog := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (snd (encPair I S) Ns)
  let query := (fst setup R).fst'.prod (snd setup R)
  let keep := filterWithInput
    (test := fun (q : (Oracle × Cubes) × Names) c => implied q.1.1 q.1.2 c)
    catalog (implied_poly.comp query)
  exact keep.comp (((build_poly.comp (fst C S)).prod ps).prod (names_poly.comp ps))

attribute [local irreducible] ComputableInPolyTime encPair encList ProjectedPins.Shared.check in
theorem search_poly (cap : Nat) : ComputableInPolyTime
    (fun q : Oracle × Cubes × Clause Nat => search cap q.1 q.2.1 q.2.2) Work B := by
  let rows := (snd I (encPair S R)).fst'
  let read := (fst I (encPair S R)).prod (snd I (encPair S R)).snd'
  let live := check_poly.comp read
  have empty : ComputableInPolyTime (List.isEmpty : Cubes → Bool) S B := by fun_prop
  let noneLeft := empty.comp rows
  induction cap with
  | zero =>
    exact (noneLeft.ite live (const (encOut := B) false)).of_enc_eq (fun q => by
      rcases q with ⟨o,(_ | ⟨p,ps⟩),entries⟩ <;> rfl)
  | succ cap ih =>
    let head := (headD (encA := R) (encL := S) []).comp rows
    let part := fst Work L
    let todo := (listTail R).comp part.snd'.fst'
    let carry := cons' (flip_poly.comp (snd Work L)) part.snd'.snd'
    let branch := ih.comp (part.fst'.prod (todo.prod carry))
    let any := anyWithInput (test := fun (q : Oracle × Cubes × Clause Nat) l =>
      search cap q.1 q.2.1.tail (flip l :: q.2.2)) head branch
    exact (noneLeft.ite live (live.ite any (const (encOut := B) false))).of_enc_eq (fun q => by
      rcases q with ⟨o,(_ | ⟨p,ps⟩),entries⟩
      · rfl
      · change B (ProjectedPins.Shared.check o entries &&
            p.any (fun l => search cap o ps (flip l :: entries))) =
          B (if ProjectedPins.Shared.check o entries then
            p.any (fun l => search cap o ps (flip l :: entries)) else false)
        cases flag : ProjectedPins.Shared.check o entries <;> rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList search build in
theorem validate_poly (cap : Nat) : ComputableInPolyTime (validate cap) (encPair Q C) OC := by
  let input := fst Q C
  let result := snd Q C
  let combined := listAppend' input.fst' result
  let load := (build_poly.comp combined).prod (input.snd'.prod (const (encOut := R) []))
  let miss := (search_poly cap).comp load
  exact miss.ite (const (encOut := OC) none) ((optionSome C).comp result)

attribute [local irreducible] ComputableInPolyTime encPair encList validate hull in
theorem compile_poly (cap : Nat) : ComputableInPolyTime (compile cap) Q OC := by
  let count := (length_list R).comp (snd C S)
  let gate := unary_le' count (const (encOut := encUnary) cap)
  exact (gate.ite ((validate_poly cap).comp (id'.prod hull_poly)) (const (encOut := OC) none)).of_enc_eq
    (fun _ => by simp [compile])

end CanonicalResidual.CappedBoundaryCompiler
