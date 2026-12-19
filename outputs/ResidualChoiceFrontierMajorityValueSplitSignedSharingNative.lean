import ResidualChoiceFrontierMajorityValueSplitSignedSharing

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encTriple := encPair encNat (encPair encNat encNat)
abbrev encForm := encList encTriple

private abbrev P := encPair encNat encNat
private abbrev E := encList P
private abbrev N := encList encNat
private abbrev B := encOption encBool
private abbrev T := encPair N (encList (encList B))
private abbrev F := encList T

private theorem rowRequests_poly : ComputableInPolyTime rowRequests encTriple E := by
  let name := fst encNat P
  let mid := (snd encNat P).fst'
  let last := (snd encNat P).snd'
  exact cons' (name.prod last) (cons' (mid.prod mid) (cons' (last.prod name) (const ([] : Requests))))

theorem requests_poly : ComputableInPolyTime requests encForm E :=
  flatMapWithInput (f := fun (_ : Form) t => rowRequests t) id'
    (rowRequests_poly.comp (snd encForm encTriple))

theorem controller_poly : ComputableInPolyTime (fun q : Requests × Nat => controller q.1 q.2)
    (encPair E encNat) encNat := by
  let Q := encPair E encNat
  let base := fst Q P
  let candidate := snd Q P
  have found := findWithInput (test := fun (q : Requests × Nat) (p : Nat × Nat) => p.1 == q.2)
    (fst E encNat) (beq candidate.fst' base.snd')
  have select := optionElimWithInput (body := fun (_ : Requests × Nat) (p : Nat × Nat) => p.2)
    found (snd E encNat) ((snd Q P).snd')
  refine select.of_enc_eq ?_
  rintro ⟨qs,v⟩
  unfold controller
  cases qs.find? (fun p => p.1 == v) <;> rfl

private theorem checkRequests_poly : ComputableInPolyTime
    (fun q : Requests × List Nat => q.1.all (fun p => q.2.contains p.1 ||
      (q.2.contains p.2 == q.2.contains (controller q.1 p.1)))) (encPair E N) encBool := by
  let Q := encPair E N
  let r := fst Q P
  let p := snd Q P
  have reference := controller_poly.comp (r.fst'.prod p.fst')
  have yes := contains r.snd' p.fst'
  have seen := contains r.snd' p.snd'
  have stored := contains r.snd' reference
  exact allWithInput (test := fun (q : Requests × List Nat) (p : Nat × Nat) => q.2.contains p.1 ||
      (q.2.contains p.2 == q.2.contains (controller q.1 p.1)))
    (fst E N) (bool_or' yes (beq seen stored))

theorem anchorCheck_poly : ComputableInPolyTime
    (fun q : Form × List Nat => anchorCheck q.1 q.2.contains) (encPair encForm N) encBool := by
  have part := requests_poly.comp (fst encForm N)
  exact (checkRequests_poly.comp (part.prod (snd encForm N))).of_enc_eq (fun _ => rfl)

private theorem block_poly : ComputableInPolyTime block encTriple T := by
  let a := fst encNat P
  let b := (snd encNat P).fst'
  let c := (snd encNat P).snd'
  exact (cons' a (cons' b (cons' c (const ([] : List Nat))))).prod (const SignedBarrier.singlePortNAE.2)

theorem merge_poly : ComputableInPolyTime merge encForm F := map block_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing
