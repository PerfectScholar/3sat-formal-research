import ResidualChoiceFrontierMajorityValueSplitTerminalCut
import ResidualChoiceFrontierMajorityValueSplitSignedSharingNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut

open Merge (Edges connected connected_poly)
open SignedSharing (Form Triple encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev E := encPair encNat encNat
private abbrev G := encList E
private abbrev GG := encList G
private abbrev Q := encPair encForm E
private abbrev View := encPair Q G
private abbrev Search := encPair View G
private abbrev Result := encOption encBool

theorem edge_poly : ComputableInPolyTime (fun p : Nat × Nat => edge p.1 p.2) E E := by
  let x := fst encNat encNat
  let y := snd encNat encNat
  refine ((binary_lt' y x).ite (y.prod x) (x.prod y)).of_enc_eq ?_
  rintro ⟨u,v⟩
  by_cases order : v < u
  · simp [edge,order,min_eq_right order.le,max_eq_left order.le]
  · have weak := Nat.le_of_not_gt order
    simp [edge,order,min_eq_left weak,max_eq_right weak]

private theorem rowEdges_poly : ComputableInPolyTime rowEdges encTriple G := by
  let x := fst encNat E
  let y := (snd encNat E).fst'
  let z := (snd encNat E).snd'
  exact cons' (edge_poly.comp (x.prod y)) (cons' (edge_poly.comp (x.prod z)) (const ([] : Edges)))

theorem support_poly : ComputableInPolyTime support encForm G := by
  have rows := flatMapWithInput (f := fun (_ : Form) (r : Triple) => rowEdges r) id'
    (rowEdges_poly.comp (snd encForm encTriple))
  have distinct := ComputableInPolyTime.bne (fst encNat encNat) (snd encNat encNat)
  exact (AutarkyProfile.dedup_poly E).comp ((filter distinct).comp rows)

theorem remove_poly : ComputableInPolyTime (fun p : Edges × Edges => remove p.1 p.2)
    (encPair G G) G := by
  let p := fst (encPair G G) E
  let e := snd (encPair G G) E
  exact filterWithInput (test := fun (p : Edges × Edges) (e : Nat × Nat) => !(p.2.contains e))
    (fst G G) (bool_not.comp (contains p.snd' e))

theorem component_poly : ComputableInPolyTime (fun p : Edges × Nat => component p.1 p.2)
    (encPair G encNat) G := by
  let input := encPair G encNat
  let p := fst input E
  let e := snd input E
  have raw := connected_poly.comp (p.fst'.prod (p.snd'.prod e.fst'))
  have step : ComputableInPolyTime (fun q : (Edges × Nat) × (Nat × Nat) => connected q.1.1 q.1.2 q.2.1)
      (encPair input E) encBool := raw.of_enc_eq (fun _ => rfl)
  have scan := filterWithInput (test := fun (p : Edges × Nat) (e : Nat × Nat) => connected p.1 p.2 e.1)
    (fst G encNat) step
  exact scan.of_enc_eq (fun _ => rfl)

private theorem removeOne_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => remove p.1 [p.2])
    (encPair G E) G := remove_poly.comp ((fst G E).prod (cons' (snd G E) (const ([] : Edges))))

theorem forestCheck_poly : ComputableInPolyTime forestCheck G encBool := by
  have path := connected_poly.comp (removeOne_poly.prod (snd G E))
  exact allWithInput (test := fun (g : Edges) (e : Nat × Nat) => !(connected (remove g [e]) e.1 e.2))
    id' (bool_not.comp path)

theorem oneException_poly : ComputableInPolyTime oneException G encBool := by
  have retest := anyWithInput (test := fun (g : Edges) (e : Nat × Nat) => forestCheck (remove g [e]))
    id' (forestCheck_poly.comp removeOne_poly)
  exact bool_or' forestCheck_poly retest

theorem candidates_poly : ComputableInPolyTime candidates G GG := by
  have one : ComputableInPolyTime (fun e : Nat × Nat => [e]) E G := cons' id' (const ([] : Edges))
  let e := (fst (encPair G E) E).snd'
  let p := snd (encPair G E) E
  have both := mapWithInput (f := fun (q : Edges × (Nat × Nat)) p => [q.2,p])
    (fst G E) (cons' e (cons' p (const ([] : Edges))))
  have every := flatMapWithInput (f := fun (gs : Edges) e => gs.map fun p => [e,p]) (id' (encIn := G)) both
  exact cons' (const ([] : Edges)) (listAppend' (map one) every)

theorem allowedCheck_poly : ComputableInPolyTime (fun p : Form × Edges => allowedCheck p.1 p.2)
    (encPair encForm G) encBool := by
  let data := (fst (encPair encForm G) encTriple).snd'
  let r := snd (encPair encForm G) encTriple
  let x := r.fst'
  let y := r.snd'.fst'
  let z := r.snd'.snd'
  have first := contains data (edge_poly.comp (x.prod y))
  have last := contains data (edge_poly.comp (x.prod z))
  exact allWithInput (test := fun (p : Form × Edges) (r : Triple) =>
    !(p.2.contains (edge r.1 r.2.1) && p.2.contains (edge r.1 r.2.2)))
    (fst encForm G) (bool_not.comp (bool_and' first last))

theorem tests_poly : ComputableInPolyTime (fun p : (Query × Edges) × Edges => tests p.1.1 p.1.2 p.2)
    Search encBool := by
  let q := (fst View G).fst'
  let g := (fst View G).snd'
  let marks := snd View G
  have safe := allowedCheck_poly.comp (q.fst'.prod marks)
  have kept := remove_poly.comp (g.prod marks)
  have reach := connected_poly.comp (kept.prod q.snd')
  exact bool_and' safe (bool_not.comp reach)

private theorem finds_poly : ComputableInPolyTime (fun p : Query × Edges => finds p.1 p.2) View encBool := by
  have pool := candidates_poly.comp (snd Q G)
  exact anyWithInput (test := fun (p : Query × Edges) (m : Edges) => tests p.1 p.2 m) pool tests_poly

private theorem prepare_poly :
    ComputableInPolyTime (fun q : Query => (q,component (support q.1) q.2.1)) Q View := by
  have g := support_poly.comp (fst encForm E)
  have portion := component_poly.comp (g.prod (snd encForm E).fst')
  exact id'.prod portion

private theorem decideView_poly : ComputableInPolyTime (fun p : Query × Edges => decideView p.1 p.2)
    View Result := by
  have recognize := oneException_poly.comp (snd Q G)
  exact finds_poly.ite (const (some true)) (recognize.ite (const (some false)) (const none))

theorem decide_poly : ComputableInPolyTime decide Q Result :=
  (decideView_poly.comp prepare_poly).of_enc_eq (fun _ => rfl)

def findMarks (q : Query) : Option Edges :=
  let g := component (support q.1) q.2.1
  (candidates g).find? (tests q g)

theorem findMarks_sound {q : Query} {marks : Edges} (hit : findMarks q = some marks) :
    Cut q marks ∧ marks.length ≤ 2 := by
  have live := List.mem_of_find?_eq_some hit
  have passed := List.find?_some (p := tests q _) hit
  obtain ⟨sub,size⟩ := (candidates_exact ..).mp live
  obtain ⟨okay,absent⟩ := (tests_exact ..).mp passed
  exact ⟨⟨fun _ h => component_subset _ _ (sub h),okay,fun trail => absent (root_walk.mp trail)⟩,size⟩

theorem findMarks_complete {q : Query} (coverage : oneException (component (support q.1) q.2.1) = true)
    (good : Pinned q) : ∃ marks,findMarks q = some marks := by
  obtain ⟨marks,live,test⟩ := List.any_eq_true.mp (finds_complete coverage good)
  cases h : findMarks q with
  | none =>
    have denied := List.find?_eq_none.mp h marks live
    exact (denied test).elim
  | some x => exact ⟨x,rfl⟩

theorem findMarks_poly : ComputableInPolyTime findMarks Q (encOption G) := by
  have scan := findWithInput (test := fun (p : Query × Edges) (m : Edges) => tests p.1 p.2 m)
    (candidates_poly.comp (snd Q G)) tests_poly
  exact (scan.comp prepare_poly).of_enc_eq (fun _ => rfl)

theorem cutModel_poly : ComputableInPolyTime (fun p : (Query × Edges) × Nat => cutModel p.1.1 p.1.2 p.2)
    (encPair (encPair Q G) encNat) encBool := by
  let data := fst (encPair Q G) encNat
  let q := data.fst'
  let x := snd (encPair Q G) encNat
  have prepared := remove_poly.comp ((support_poly.comp q.fst').prod data.snd')
  exact (connected_poly.comp (prepared.prod (q.snd'.fst'.prod x))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut
