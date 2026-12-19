import ResidualProbeSharedSeedPairBipartite

/-! Bit-time bounds for whitelist preparation, two-coloring, matching, and the guarded decision. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es (encPair Ns Ns)
private abbrev O := encOption U

set_option maxHeartbeats 1100000

private theorem restrict_group_poly : ComputableInPolyTime (fun p : List Nat × List Nat => restrictGroup p.1 p.2)
    (encPair Ns Ns) Ns := by
  let z := encPair Ns Ns
  exact (AutarkyProfile.dedup_poly N).comp (filterWithInput (test := fun (p : List Nat × List Nat) v => p.1.contains v)
    (snd Ns Ns) (contains (fst z N).fst' (snd z N)))

theorem normalized_poly : ComputableInPolyTime normalized Q G := by
  exact mapWithInput (f := fun (q : Input) g => restrictGroup q.2 g) (fst G Ns)
    (restrict_group_poly.comp ((fst Q Ns).snd'.prod (snd Q Ns)))

theorem singles_poly : ComputableInPolyTime singles G Ns :=
  (AutarkyProfile.dedup_poly N).comp ((flatten N).comp (filter (beq (length_list N) (const (encOut := U) 1))))

private theorem touches_poly : ComputableInPolyTime (fun p : List Nat × List Nat => p.1.any p.2.contains)
    (encPair Ns Ns) B := by
  let pair := encPair Ns Ns
  exact anyWithInput (test := fun (p : List Nat × List Nat) x => p.2.contains x) (fst Ns Ns)
    (contains (fst pair N).snd' (snd pair N))

theorem residual_poly : ComputableInPolyTime (fun p : Groups × List Nat => residual p.1 p.2) Q G := by
  have notTouch := bool_not.comp (touches_poly.comp ((snd Q Ns).prod (fst Q Ns).snd'))
  exact filterWithInput (test := fun (p : Groups × List Nat) g => !(g.any p.2.contains)) (fst G Ns)
    (notTouch.of_enc_eq (fun _ => rfl))

theorem pair_only_poly : ComputableInPolyTime pairOnly G B := by
  have check := beq ((length_list N).comp (snd G Ns)) (const (encOut := U) 2)
  exact allWithInput (test := fun (_ : Groups) g => g.length == 2) (id' (encIn := G))
    (check.of_enc_eq (fun _ => rfl))

theorem edges_poly : ComputableInPolyTime edges G Es :=
  (map ((listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 0) (0 : Nat)).prod
    (listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 1) (0 : Nat))))

theorem vertices_poly : ComputableInPolyTime vertices Es Ns := by
  let pair := snd Es E
  have both := cons' pair.fst' (cons' pair.snd' (const []))
  exact (AutarkyProfile.dedup_poly N).comp (flatMapWithInput (f := fun (_ : Edges) e => [e.1,e.2]) id' both)

theorem coloring_poly : ComputableInPolyTime coloring Es C := by
  let pair := snd Es E
  let row (b : Bool) := cons' (pair.fst'.prod (const (encOut := B) b))
    (cons' (pair.snd'.prod (const (encOut := B) b)) (const ([] : Clause Nat)))
  have block := cons' (row true) (cons' (row false) (const ([] : CNF Nat)))
  exact flatMapWithInput (f := fun (_ : Edges) e => colorRows e) id' block

theorem layout_poly : ComputableInPolyTime layout Es D :=
  id'.prod (vertices_poly.prod (BinaryFrameMonomials.center_poly.comp coloring_poly))

private theorem cell_poly : ComputableInPolyTime (fun p : Layout × Nat × Nat => cell p.1 p.2.1 p.2.2)
    (encPair D (encPair U U)) B := by
  let x := fst D (encPair U U)
  let addresses := snd D (encPair U U)
  let names := x.snd'.fst'
  let color := x.snd'.snd'
  let a := listGetDWithInput names addresses.fst' (0 : Nat)
  let b := listGetDWithInput names addresses.snd' (0 : Nat)
  let comparison := bool_or' (contains x.fst' (a.prod b)) (contains x.fst' (b.prod a))
  exact bool_and' (bool_not.comp (contains color a)) (bool_and' (contains color b) comparison)

theorem word_poly : ComputableInPolyTime word D encBits := by
  let n := (length_list N).comp (snd Es (encPair Ns Ns)).fst'
  let outer := fst D U
  let address := snd D U
  let size := n.comp outer
  have indices := unary_range' (unary_mul' n n)
  have matrix := cell_poly.comp (outer.prod ((unary_div' address size).prod (unary_mod' address size)))
  exact listToBits.comp
    (mapWithInput (f := fun (p : Layout) k => cell p (k/p.2.1.length) (k%p.2.1.length)) indices matrix)

theorem maximum_size_poly : ComputableInPolyTime maximumSize D U := by
  let pairs := encPair U U
  let size := (length_list N).comp (snd Es (encPair Ns Ns)).fst'
  let matching := BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp (word_poly.prod size)
  exact (length_list pairs).comp ((AutarkyProfile.dedup_poly pairs).comp matching)

theorem pair_minimum_poly : ComputableInPolyTime pairMinimum Es O :=
  (TwoSAT.computableInPolyTime_solve.comp coloring_poly).ite
    ((optionSome U).comp (maximum_size_poly.comp layout_poly)) (const none)

theorem solve_poly : ComputableInPolyTime solve Q (encOption O) := by
  let rows := id' (encIn := G)
  have empty : ComputableInPolyTime (fun rows : Groups => rows.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) rows ((listIsEmpty' N).comp (snd G Ns))
  have state := rows.prod singles_poly
  let live := residual_poly.comp state
  let compute := (pair_minimum_poly.comp edges_poly).comp live
  have showAnswer : ComputableInPolyTime (fun p : Groups =>
      (pairMinimum (edges (residual p (singles p)))).map (fun n => some ((singles p).length+n))) G (encOption O) := by
    exact optionMapWithInput (f := fun (p : Groups) n => some ((singles p).length+n)) compute
      ((optionSome U).comp (unary_add' ((length_list N).comp (singles_poly.comp (fst G U))) (snd G U)))
  exact (empty.ite (const (some none)) ((pair_only_poly.comp live).ite showAnswer (const none))).comp normalized_poly

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let cost := (solve_poly.comp (fst Q N))
  let outer := encPair Z O
  have compare := binary_le' (unary_to_binary.comp (snd outer U)) (fst outer U).fst'.snd'
  have choose : ComputableInPolyTime (fun p : (Input × Nat) × Option Nat =>
      p.2.elim false (fun k => decide (k ≤ p.1.2))) outer B :=
    optionElimWithInput (body := fun (p : (Input × Nat) × Option Nat) (n : Nat) => decide (n ≤ p.1.2))
      (snd Z O) (const false) compare
  exact optionMapWithInput (f := fun (p : Input × Nat) n => n.elim false (fun k => decide (k ≤ p.2))) cost choose

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
