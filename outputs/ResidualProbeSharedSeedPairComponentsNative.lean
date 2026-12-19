import ResidualProbeSharedSeedPairComponents

/-! Bound the entire component entry, including component and pivot discovery, in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)
open Pivot (drop neighbors pivot omission atPivot localMinimum)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup lookup_poly aliases_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es N
private abbrev O := encOption U

set_option maxHeartbeats 1600000

theorem drop_poly : ComputableInPolyTime (fun p : Edges × List Nat => drop p.1 p.2)
    (encPair Es Ns) Es := by
  let A := encPair Es Ns
  let forced := (fst A E).snd'
  let pair := snd A E
  have keep := bool_not.comp (bool_or' (contains forced pair.fst') (contains forced pair.snd'))
  exact filterWithInput (test := fun (q : Edges × List Nat) e => !(q.2.contains e.1 || q.2.contains e.2))
    (fst Es Ns) (keep.of_enc_eq (fun _ => rfl))

theorem neighbors_poly : ComputableInPolyTime (fun p : Edges × Nat => neighbors p.1 p.2) D Ns := by
  let q := fst D N
  let w := snd D N
  let list := vertices_poly.comp (fst Es N)
  let near := bool_or' (contains q.fst' (q.snd'.prod w)) (contains q.fst' (w.prod q.snd'))
  exact filterWithInput (test := fun (p : Edges × Nat) x => adjacent p.1 p.2 x) list near

private theorem deleted_poly : ComputableInPolyTime (fun p : Edges × Nat => drop p.1 [p.2]) D Es :=
  drop_poly.comp ((fst Es N).prod (cons' (snd Es N) (const ([] : List Nat))))

theorem pivot_poly : ComputableInPolyTime pivot Es (encOption N) := by
  have check := TwoSAT.computableInPolyTime_solve.comp (coloring_poly.comp deleted_poly)
  exact findWithInput (test := fun es u => TwoSAT.solve (coloring (drop es [u]))) vertices_poly check

private theorem omission_poly : ComputableInPolyTime (fun p : Edges × Nat => omission p.1 p.2) D O := by
  let forced := (length_list N).comp (neighbors_poly.comp (fst D U))
  have value := pair_minimum_poly.comp (drop_poly.comp ((fst Es N).prod neighbors_poly))
  exact optionMapWithInput (f := fun (p : Edges × Nat) k => (neighbors p.1 p.2).length + k)
    value (unary_add' forced (snd D U))

theorem at_pivot_poly : ComputableInPolyTime (fun p : Edges × Nat => atPivot p.1 p.2) D O := by
  let T := encPair D U
  let input := fst D U
  let yes := unary_add' (const 1) (snd D U)
  have loop := contains (neighbors_poly.comp input) input.snd'
  have skip := omission_poly.comp input
  have numerical := optionMapWithInput
    (f := fun (p : (Edges × Nat) × Nat) no => min (1+p.2) no) skip
    (unary_min' (yes.comp (fst T U)) (snd T U))
  have step := loop.ite ((optionSome U).comp yes) numerical
  have result := optionElimWithInput
    (body := fun (p : Edges × Nat) y => if (neighbors p.1 p.2).contains p.2 then some (1+y)
      else (omission p.1 p.2).map fun n => min (1+y) n)
    (pair_minimum_poly.comp deleted_poly) (const none) step
  exact result.of_enc_eq (fun p => by
    cases h : pairMinimum (drop p.1 [p.2]) <;> simp [atPivot,h])

theorem local_minimum_poly : ComputableInPolyTime localMinimum Es O := by
  have search := optionElimWithInput (body := atPivot) pivot_poly (const none) at_pivot_poly
  have method := optionElimWithInput (body := fun (_ : Edges) n => some n) pair_minimum_poly
    search ((optionSome U).comp (snd Es U))
  exact method.of_enc_eq (fun es => by
    cases a : pairMinimum es <;> cases b : pivot es <;> simp [localMinimum,a,b])

private theorem keys_poly : ComputableInPolyTime keys Es Ns :=
  (AutarkyProfile.dedup_poly N).comp (map (snd N N))

private theorem block_poly : ComputableInPolyTime (fun p : (Edges × Edges) × Nat => block p.1.1 p.1.2 p.2)
    (encPair (encPair Es Es) N) Es := by
  let layout := encPair Es Es
  let block := encPair layout N
  let p := fst block E
  let key := p.snd'
  let repr := lookup_poly.comp (p.fst'.snd'.prod (snd block E).fst')
  have belongs := beq repr key
  exact filterWithInput (test := fun (p : (Edges × Edges) × Nat) e => lookup p.1.2 e.1 == p.2)
    (fst layout N).fst' (belongs.of_enc_eq (fun _ => rfl))

theorem split_poly : ComputableInPolyTime split Es (encList Es) := by
  have chunks := mapWithInput (f := fun (p : Edges × Edges) k => block p.1 p.2 k)
    (keys_poly.comp (snd Es Es)) block_poly
  exact chunks.comp (id'.prod aliases_poly)

private theorem sumUnary_poly : ComputableInPolyTime (List.sum : List Nat → Nat) (encList U) U := by
  let inp := encList U
  let args := fst (encPair inp U) U
  let row := snd (encPair inp U) U
  have add : ComputableInPolyTime (fun q : (List Nat × Nat) × Nat => q.1.2 + q.2)
      (encPair (encPair inp U) U) U := unary_add' args.snd' row
  have loop : ComputableInPolyTime (fun q : List Nat => q.foldl (· + ·) 0) inp U := by
    refine foldlWithInput_of_bounded_growth (encA := U) (encL := inp) (encB := U)
      (list := id) (step := fun (_ : List Nat) acc x => acc+x) (const 0)
      ⟨id',add,inferInstance,inferInstance⟩
      (growth := fun q => (inp q).length) ⟨PolyBounded.self,?_⟩
    intro src acc n used
    have h : (U n).length ≤ (inp src).length := length_le_encList_of_mem U used
    simpa only [encUnary_apply,List.length_replicate,Nat.add_le_add_iff_left] using h
  exact loop.of_enc_eq (fun q => by rw [List.sum_eq_foldl])

theorem sum_costs_poly : ComputableInPolyTime sumCosts (encList O) O := by
  let A := encList O
  have value : ComputableInPolyTime (fun n : Option Nat => n.getD 0) O U :=
    optionGetDWithInput (id' (encIn := O)) (const 0)
  have absent : ComputableInPolyTime (fun n : Option Nat => n.isNone) O B :=
    (bool_not.comp (optionIsSome (id' (encIn := O)))).of_enc_eq (fun q => by cases q <;> rfl)
  have bad := anyWithInput (test := fun (_ : List (Option Nat)) x => x.isNone)
    (id' (encIn := A)) (absent.comp (snd A O))
  exact bad.ite (const none) ((optionSome U).comp (sumUnary_poly.comp (map value)))

theorem minimum_poly : ComputableInPolyTime minimum Es O :=
  sum_costs_poly.comp ((map local_minimum_poly).comp split_poly)

theorem cost_poly : ComputableInPolyTime cost Q (encOption O) := by
  have empty : ComputableInPolyTime (fun rows : Groups => rows.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let live := residual_poly.comp (id'.prod singles_poly)
  let check := (minimum_poly.comp edges_poly).comp live
  let forced := (length_list N).comp (singles_poly.comp (fst G U))
  have answer : ComputableInPolyTime (fun rows : Groups =>
      (minimum (edges (residual rows (singles rows)))).map (fun n => some ((singles rows).length+n))) G (encOption O) :=
    optionMapWithInput (f := fun (rows : Groups) n => some ((singles rows).length+n)) check
      ((optionSome U).comp (unary_add' forced (snd G U)))
  exact (empty.ite (const (some none)) ((pair_only_poly.comp live).ite answer (const none))).comp normalized_poly

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let outer := encPair Z O
  have compare := binary_le' (unary_to_binary.comp (snd outer U)) (fst outer U).fst'.snd'
  have choose : ComputableInPolyTime (fun p : (Input × Nat) × Option Nat =>
      p.2.elim false (fun k => decide (k ≤ p.1.2))) outer B :=
    optionElimWithInput (body := fun (p : (Input × Nat) × Option Nat) (n : Nat) => decide (n ≤ p.1.2))
      (snd Z O) (const false) compare
  exact optionMapWithInput (f := fun (p : Input × Nat) n => n.elim false (fun k => decide (k ≤ p.2)))
    (cost_poly.comp (fst Q N)) choose

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components
