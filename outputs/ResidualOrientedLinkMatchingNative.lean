import ResidualOrientedLinkMatching

namespace CanonicalResidual.OrientedLinkBatch.Matching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1050000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev D := encPair Js (encPair C C)
private abbrev E := encPair U U
private abbrev Es := encList E

theorem board_poly : ComputableInPolyTime board Js D := by
  let rows := AutarkyProfile.dedup_poly R
  exact id'.prod ((rows.comp (map (snd N (encPair R R)).fst')).prod
    (rows.comp (map (snd N (encPair R R)).snd')))

private theorem dimension_poly : ComputableInPolyTime dimension D U := by
  let rows := snd Js (encPair C C)
  exact unary_add' ((length_list R).comp rows.fst') ((length_list R).comp rows.snd')

theorem read_poly : ComputableInPolyTime (fun p : Board × Address => read p.1 p.2)
    (encPair D E) (encOption J) := by
  let input := encPair D E
  let boardArg := fst D E
  let address := snd D E
  let left := boardArg.snd'.fst'
  let right := boardArg.snd'.snd'
  let valid := bool_and' (unary_lt' address.fst' ((length_list R).comp left))
    (unary_lt' address.snd' ((length_list R).comp right))
  let p := listGetDWithInput left address.fst' ([] : Clause Nat)
  let n := listGetDWithInput right address.snd' ([] : Clause Nat)
  let cand := snd input J
  let args := fst input J
  let test := bool_and' (beq cand.snd'.fst' (p.comp args)) (beq cand.snd'.snd' (n.comp args))
  have scan : ComputableInPolyTime (fun q : Board × Address =>
    q.1.1.find? fun j => j.2.1 == q.1.2.1.getD q.2.1 [] && j.2.2 == q.1.2.2.getD q.2.2 [])
      input (encOption J) := findWithInput boardArg.fst' test
  exact valid.ite scan (const none)

theorem word_poly : ComputableInPolyTime word D encBits := by
  let n := dimension_poly.comp (fst D U)
  let k := snd D U
  let addresses := (fst D U).prod ((unary_div' k n).prod (unary_mod' k n))
  let cell := optionIsSome (read_poly.comp addresses)
  exact listToBits.comp (mapWithInput
    (f := fun (d : Board) k => (read d (k/dimension d,k%dimension d)).isSome)
    (unary_range' (unary_mul' dimension_poly dimension_poly)) cell)

attribute [local irreducible] word dimension BipartitePerfectMatching.maximumMatching in
theorem addresses_poly : ComputableInPolyTime addresses D Es :=
  (AutarkyProfile.dedup_poly E).comp
    (BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp (word_poly.prod dimension_poly))

attribute [local irreducible] addresses read in
theorem pick_poly : ComputableInPolyTime pick D Js := by
  let input := encPair D E
  let single : ComputableInPolyTime (fun p : (Board × Address) × Job => [p.2]) (encPair input J) Js :=
    cons' (snd input J) (const (encOut := Js) [])
  let rows := optionElimWithInput (body := fun (_ : Board × Address) j => [j]) read_poly (const []) single
  have decoded : ComputableInPolyTime (fun p : Board × Address => (read p.1 p.2).toList) input Js :=
    rows.of_enc_eq (fun p => by apply congrArg Js; cases read p.1 p.2 <;> rfl)
  let scan := flatMapWithInput (f := fun d e => (read d e).toList) addresses_poly decoded
  exact scan.of_enc_eq (fun d => by rw [pick,List.filterMap_eq_flatMap_toList])

attribute [local irreducible] selected proposed pick board in
theorem jobs_poly : ComputableInPolyTime jobs C Js := by
  let lengths := length_list J
  let allIsolated := beq (lengths.comp selected_poly) (lengths.comp proposed_poly)
  exact allIsolated.ite selected_poly (pick_poly.comp (board_poly.comp proposed_poly))

attribute [local irreducible] applyJobs jobs in
theorem reduceMatched_poly : ComputableInPolyTime reduceMatched C C :=
  applyJobs_poly.comp (jobs_poly.prod id')

attribute [local irreducible] ChainMatching.Layout.layout ChainMatching.Layout.clean
  CompanionCollapse.collapse reduceMatched in
theorem prepare_poly : ComputableInPolyTime prepare C C :=
  ChainMatching.Layout.layout_poly.comp (ChainMatching.Layout.clean_poly.comp
    (CompanionCollapse.collapse_poly.comp (CompanionCollapse.collapse_poly.comp
      (reduceMatched_poly.comp CompanionCollapse.collapse_poly))))

attribute [local irreducible] prepare ChainMatching.reject ChainMatching.Layout.run in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let check : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => decide (p.2.length ≤ 2))
      (encPair C R) B :=
    (unary_le' (length_list L) (const 2)).comp (snd C R)
  have narrow : ComputableInPolyTime Reduction.binary C B := by
    unfold Reduction.binary
    exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2))
      (id' (encIn := C)) check
  let reject := ChainMatching.reject_poly.comp prepare_poly
  let binary := narrow.comp prepare_poly
  let solveBinary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp prepare_poly)
  exact reject.ite (const (some false)) (binary.ite solveBinary ChainMatching.Layout.run_poly)

end CanonicalResidual.OrientedLinkBatch.Matching
