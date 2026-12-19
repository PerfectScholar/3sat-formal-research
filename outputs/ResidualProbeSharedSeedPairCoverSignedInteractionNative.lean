import ResidualProbeSharedSeedPairCoverSignedInteractionEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortPrices (Prices atMask)

set_option maxHeartbeats 650000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair N (encPair N (encPair N N))
private abbrev T := encPair E P
private abbrev Ts := encList T
private abbrev Q := encPair Ts N
private abbrev Ns := encList N
private abbrev A := encPair E N
private abbrev As := encList A
private abbrev F := encPair B B

private theorem swap_table_poly : ComputableInPolyTime swapped P P := by
  let rest := snd N (encPair N E)
  exact (fst N (encPair N E)).prod (rest.snd'.fst'.prod (rest.fst'.prod rest.snd'.snd'))

theorem oriented_poly : ComputableInPolyTime oriented T T := by
  let key := fst E P
  let table := snd E P
  let flipped := (key.snd'.prod key.fst').prod (swap_table_poly.comp table)
  exact ((binary_le' key.fst' key.snd').ite id' flipped).of_enc_eq (fun r => by simp [oriented,Prod.swap])

theorem by_key_poly :
    ComputableInPolyTime (fun p : List Term × (Nat × Nat) => byKey p.1 p.2) (encPair Ts E) Ts := by
  let stored := fst (encPair Ts E) T
  let row := snd (encPair Ts E) T
  exact filterWithInput (test := fun (p : List Term × (Nat × Nat)) r => r.1 == p.2)
    (fst Ts E) (beq row.fst' stored.snd')

theorem sum_tables_poly : ComputableInPolyTime sumTables Ts P := by
  let table := snd E P
  let a := binary_sum.comp (map table.fst')
  let b := binary_sum.comp (map table.snd'.fst')
  let c := binary_sum.comp (map table.snd'.snd'.fst')
  let d := binary_sum.comp (map table.snd'.snd'.snd')
  exact a.prod (b.prod (c.prod d))

theorem merge_poly : ComputableInPolyTime merge Ts Ts := by
  let keys := (AutarkyProfile.dedup_poly E).comp (map (fst E P))
  let gatherOne := (snd Ts E).prod (sum_tables_poly.comp by_key_poly)
  exact (mapWithInput (f := gather) keys gatherOne).comp (map oriented_poly)

private theorem diagonal_poly : ComputableInPolyTime diagonal P N := by
  let t := id' (encIn := P)
  exact binary_add' t.fst' t.snd'.snd'.snd'

private theorem off_diagonal_poly : ComputableInPolyTime offDiagonal P N := by
  let t := id' (encIn := P)
  exact binary_add' t.snd'.fst' t.snd'.snd'.fst'

private theorem frame_rows_poly : ComputableInPolyTime frameRows T encCNF := by
  let key := fst E P
  let t := snd E P
  let diag := diagonal_poly.comp t
  let off := off_diagonal_poly.comp t
  let noEdge := bool_or' (beq key.fst' key.snd') (beq diag off)
  let left (bit : Bool) := key.fst'.prod (const (encOut := B) bit)
  let right (bit : Bool) := key.snd'.prod (const (encOut := B) bit)
  let clause (x y : Bool) := cons' (left x) (cons' (right y) (const []))
  let different := cons' (clause true true) (cons' (clause false false) (const (encOut := encCNF) []))
  let equal := cons' (clause true false) (cons' (clause false true) (const (encOut := encCNF) []))
  exact (noEdge.ite (const []) ((binary_lt' off diag).ite different equal)).of_enc_eq (fun r => by
    simp [encCNF,frameRows,Bool.or_eq_true])

theorem frame_formula_poly : ComputableInPolyTime frameFormula Ts encCNF :=
  flatMapWithInput (f := fun (_ : List Term) r => frameRows r) id'
    (frame_rows_poly.comp (snd Ts T))

theorem find_frame_poly : ComputableInPolyTime findFrame Ts (encOption Ns) := by
  let selector := TwoSAT.computableInPolyTime_solve
  let model := (optionSome Ns).comp BinaryFrameMonomials.center_poly
  exact (selector.ite model (const none)).comp frame_formula_poly

attribute [local irreducible] merge findFrame

private theorem mask_poly :
    ComputableInPolyTime (fun p : Prices × (Bool × Bool) => atMask p.1 p.2.1 p.2.2) (encPair P F) N := by
  let t := fst P F
  let b := snd P F
  exact b.fst'.ite (b.snd'.ite t.snd'.snd'.snd' t.snd'.fst')
    (b.snd'.ite t.snd'.snd'.fst' t.fst')

private theorem retable_poly :
    ComputableInPolyTime (fun p : Prices × (Bool × Bool) => retable p.1 p.2.1 p.2.2) (encPair P F) P := by
  let t := fst P F
  let b := snd P F
  let x := b.fst'
  let y := b.snd'
  let nx := bool_not.comp x
  let ny := bool_not.comp y
  let entry {a c : Prices × (Bool × Bool) → Bool}
      (aa : ComputableInPolyTime a (encPair P F) B) (cc : ComputableInPolyTime c (encPair P F) B) :=
    mask_poly.comp (t.prod (aa.prod cc))
  exact (entry x y).prod ((entry nx y).prod ((entry x ny).prod (entry nx ny)))

private theorem condition_term_poly :
    ComputableInPolyTime (fun p : List Nat × Term => conditioned p.1.contains p.2) (encPair Ns T) T := by
  let flips := fst Ns T
  let term := snd Ns T
  let x := contains flips term.fst'.fst'
  let y := contains flips term.fst'.snd'
  exact (term.fst'.prod (retable_poly.comp (term.snd'.prod (x.prod y)))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] conditioned

private theorem condition_terms_poly :
    ComputableInPolyTime (fun p : List Term × List Nat => p.1.map (conditioned p.2.contains)) (encPair Ts Ns) Ts := by
  let data := fst (encPair Ts Ns) T
  let term := snd (encPair Ts Ns) T
  have one : ComputableInPolyTime
      (fun p : (List Term × List Nat) × Term => conditioned p.1.2.contains p.2)
      (encPair (encPair Ts Ns) T) T :=
    (condition_term_poly.comp (data.snd'.prod term)).of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : List Term × List Nat) t => conditioned p.2.contains t)
    (fst Ts Ns) one

theorem prepare_poly : ComputableInPolyTime prepare Q (encOption Q) := by
  let normalize := (merge_poly.comp (fst Ts N)).prod (snd Ts N)
  let picked := find_frame_poly.comp (fst Ts N)
  let old := fst Q Ns
  let solved := condition_terms_poly.comp (old.fst'.prod (snd Q Ns))
  let packaged : ComputableInPolyTime (fun p : Query × List Nat =>
      (p.1.1.map (conditioned p.2.contains),p.1.2)) (encPair Q Ns) Q := (solved.prod old.snd').of_enc_eq (fun _ => rfl)
  let machine := optionMapWithInput (f := fun (q : Query) (flip : List Nat) => (q.1.map (conditioned flip.contains),q.2))
    picked packaged
  exact (machine.comp normalize).of_enc_eq (fun _ => rfl)

attribute [local irreducible] prepare

theorem names_poly : ComputableInPolyTime names Ts Ns :=
  vertices_poly.comp (map (fst E P))

attribute [local irreducible] names

private theorem place_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => place p.1 p.2) (encPair Ns N) N :=
  unary_to_binary.comp (unary_add' (idxOf N) (const 2))

private theorem left_price_poly :
    ComputableInPolyTime (fun p : Prices × Bool => leftPrice p.1 p.2) (encPair P B) N := by
  let t := fst P B
  exact (snd P B).ite (binary_add' t.snd'.fst' t.snd'.snd'.snd') (binary_add' t.fst' t.snd'.snd'.fst')

private theorem right_price_poly :
    ComputableInPolyTime (fun p : Prices × Bool => rightPrice p.1 p.2) (encPair P B) N := by
  let t := fst P B
  exact (snd P B).ite (binary_add' t.snd'.snd'.fst' t.snd'.snd'.snd') (binary_add' t.fst' t.snd'.fst')

private theorem coupling_poly : ComputableInPolyTime coupling P N :=
  binary_sub' off_diagonal_poly diagonal_poly

theorem arcs_for_poly :
    ComputableInPolyTime (fun p : List Nat × Term => arcsFor p.1 p.2) (encPair Ns T) As := by
  let term := snd Ns T
  let ns := fst Ns T
  let x := term.fst'.fst'
  let y := term.fst'.snd'
  let t := term.snd'
  let u := place_poly.comp (ns.prod x)
  let v := place_poly.comp (ns.prod y)
  let s := const (encIn := encPair Ns T) (encOut := N) 0
  let z := const (encIn := encPair Ns T) (encOut := N) 1
  let stop := const (encIn := encPair Ns T) (encOut := As) []
  let left (b : Bool) := left_price_poly.comp (t.prod (const b))
  let right (b : Bool) := right_price_poly.comp (t.prod (const b))
  let cross := coupling_poly.comp t
  let double := const (encIn := encPair Ns T) (encOut := N) 2
  let unary := cons' ((s.prod u).prod (binary_mul' double t.fst'))
    (cons' ((u.prod z).prod (binary_mul' double t.snd'.snd'.snd')) stop)
  let paired := cons' ((s.prod u).prod (left false)) (cons' ((u.prod z).prod (left true))
    (cons' ((s.prod v).prod (right false)) (cons' ((v.prod z).prod (right true))
    (cons' ((u.prod v).prod cross) (cons' ((v.prod u).prod cross) stop)))))
  exact ((beq x y).ite unary paired).of_enc_eq (fun p => by simp [arcsFor])

theorem arcs_poly :
    ComputableInPolyTime (fun p : List Nat × List Term => arcs p.1 p.2) (encPair Ns Ts) As :=
  flatMapWithInput (f := fun (p : List Nat × List Term) t => arcsFor p.1 t)
    (snd Ns Ts) (arcs_for_poly.comp ((fst (encPair Ns Ts) T).fst'.prod (snd (encPair Ns Ts) T)))

attribute [local irreducible] arcs

private theorem offset_poly : ComputableInPolyTime offset T N := by
  let endpoints := fst E P
  exact ((beq endpoints.fst' endpoints.snd').ite (const 0) (off_diagonal_poly.comp (snd E P))).of_enc_eq
    (fun r => by simp [offset])

theorem threshold_poly : ComputableInPolyTime threshold Q N :=
  binary_add' (binary_mul' (const 2) (snd Ts N)) ((binary_sum.comp (map offset_poly)).comp (fst Ts N))

private theorem capacity_poly :
    ComputableInPolyTime (fun p : List Arc × (Nat × Nat) => capacity p.1 p.2.1 p.2.2) (encPair As E) N := by
  let stored := fst (encPair As E) A
  let row := snd (encPair As E) A
  let selected := filterWithInput (test := fun (p : List Arc × (Nat × Nat)) a => a.1 == p.2)
    (fst As E) (beq row.fst' stored.snd')
  exact (binary_sum.comp (map (snd E N))).comp selected

private theorem dense_poly :
    ComputableInPolyTime (fun p : List Arc × Nat => denseCapacities p.1 p.2) (encPair As U) Ns := by
  let box := encPair As U
  let ids := unary_range' (snd As U)
  let line := encPair box U
  let rowIds := ids.comp (fst box U)
  let context := fst line U
  let x := unary_to_binary.comp context.snd'
  let y := unary_to_binary.comp (snd line U)
  let cell := capacity_poly.comp (context.fst'.fst'.prod (x.prod y))
  let inner := mapWithInput
    (f := fun (p : (List Arc × Nat) × Nat) v => capacity p.1.1 p.2 v) rowIds cell
  exact flatMapWithInput
    (f := fun (p : List Arc × Nat) u => (List.range p.2).map fun v => capacity p.1 u v) ids inner

attribute [local irreducible] denseCapacities

theorem words_poly : ComputableInPolyTime words Ts Ns := by
  let layout := names_poly.prod (id' (encIn := Ts))
  let arcList := arcs_poly
  let count := unary_add' ((length_list N).comp (fst Ns Ts)) (const 2)
  let dense := dense_poly.comp (arcList.prod count)
  let emitted := cons' (unary_to_binary.comp count) (cons' (const 0) (cons' (const 1) dense))
  exact (emitted.comp layout).of_enc_eq (fun _ => rfl)

attribute [local irreducible] words threshold

theorem machine_input_poly : ComputableInPolyTime machineInput Q (encOption (encPair Ns N)) := by
  let chosen := snd Q Q
  let payload := (words_poly.comp chosen.fst').prod (threshold_poly.comp chosen)
  exact optionMapWithInput (f := fun (_ : Query) (p : Query) => (words p.1,threshold p)) prepare_poly payload

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
