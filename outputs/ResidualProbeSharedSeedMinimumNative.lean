import ResidualProbeSharedSeedMinimumLists
import ResidualProbeSharedSeedListsNative

/-! Binary bit-time bounds for dominance checks, pruned saturation, and the three-pin entry. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Minimum.Lists

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ListTable (Entry Rows Input Network State lineBank fuel decision)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev E := encPair L R
private abbrev D := encList E
private abbrev W := encPair R D
private abbrev I := encPair C C
private abbrev S := encPair D B

set_option maxHeartbeats 1000000

theorem improves_poly : ComputableInPolyTime (fun p : Entry × Entry => improves p.1 p.2) (encPair E E) B := by
  let a := fst E E
  let b := snd E E
  have left := ListTable.subset_list_poly.comp (a.snd'.prod b.snd')
  have right := ListTable.subset_list_poly.comp (b.snd'.prod a.snd')
  exact bool_and' (beq a.fst' b.fst') (bool_and' left (bool_not.comp right))

theorem prune_poly : ComputableInPolyTime prune D D := by
  let ctx := encPair D E
  let p := fst ctx E
  let other := snd ctx E
  have excluded := anyWithInput (test := fun (p : Rows × Entry) a => improves a p.2)
    (fst D E) (improves_poly.comp (other.prod p.snd'))
  exact filterWithInput (test := fun (rows : Rows) b => !(rows.any fun a => improves a b)) id' (bool_not.comp excluded)

theorem round_poly (cap : Nat) : ComputableInPolyTime (fun p : Network × Rows => round cap p.1 p.2)
    (encPair W D) D := prune_poly.comp (ListTable.advance_poly cap)

theorem reversible_poly : ComputableInPolyTime (fun p : Rows × Rows => reversible p.1 p.2) (encPair D D) B := by
  let pair := encPair D D
  have old := (fst pair E).fst'
  have e := snd pair E
  exact allWithInput (test := fun (p : Rows × Rows) e => p.1.contains e) (snd D D) (contains old e)

theorem tick_poly (cap : Nat) : ComputableInPolyTime (fun p : Network × State => tick cap p.1 p.2)
    (encPair W S) S := by
  let net := fst W S
  let state := snd W S
  have next := (round_poly cap).comp (net.prod state.fst')
  exact state.snd'.ite state (next.prod (reversible_poly.comp (state.fst'.prod next)))

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) W D := by
  have start : ComputableInPolyTime (init cap) W S :=
    (prune_poly.comp ((ListTable.start_poly cap).comp (fst R D))).prod (const false)
  have bank := ((ListTable.bank_poly cap).comp (fst R D)).prod (const (encOut := B) false)
  have run := (iterateWith_spec (step := tick cap) id' (ListTable.fuel_poly cap) start (tick_poly cap)
    (fun (net : Network) _ state => state.1.Nodup ∧ state.1 ⊆ lineBank cap net.1)
    (init_shape cap) (fun _ _ _ _ hs => tick_shape hs.1 hs.2) bank.polyBounded_length ?_).1
  · exact (fst D B).comp run
  · intro net _ state _ shape
    have size : (D state.1).length ≤ (D (lineBank cap net.1)).length := ListTable.bits_le_of_subset E shape.1 shape.2
    change (S state).length ≤ (S (lineBank cap net.1,false)).length
    rw [length_encPair,length_encPair]
    dsimp only
    have flag : (B state.2).length = (B false).length := by cases state.2 <;> rfl
    omega

theorem cache_poly (cap : Nat) : ComputableInPolyTime (cache cap) I (encPair B C) :=
  (ListTable.empty_row_poly.comp (fst C C)).prod ((ListTable.conflicts_poly cap).comp
    (ListTable.names_poly.prod ((reduce_poly cap).comp ListTable.prepare_poly)))

theorem batch_poly (cap : Nat) : ComputableInPolyTime (batchMin cap) I (encList B) := by
  let ready := encPair B C
  let frame := encPair ready C
  have tests := mapWithInput (f := fun (p : (Bool × CNF Nat) × CNF Nat) r => decision p.1.1 p.1.2 r)
    (snd ready C) (ListTable.decision_poly.comp ((fst frame R).fst'.prod (snd frame R)))
  exact tests.comp ((cache_poly cap).prod (snd C C))

def learnMinLists (f : CNF Nat) : CNF Nat :=
  let qs := scheduledPaths f
  let done := cache 3 (f,qs)
  ((qs.filter (decision done.1 done.2)).map (List.map opposite)).dedup

theorem learn_min_lists_eq (f : CNF Nat) : learnMinLists f = ListTable.learnLists f := by
  unfold learnMinLists ListTable.learnLists
  dsimp only
  apply congrArg List.dedup
  apply congrArg (List.map (List.map opposite))
  exact List.filter_congr (fun p _ => query_view 3 (f,scheduledPaths f) p)

theorem learn_min_lists_poly : ComputableInPolyTime learnMinLists C C := by
  let done := encPair B C
  let q := encPair done C
  have chosen := filterWithInput (test := fun (p : (Bool × CNF Nat) × CNF Nat) r => decision p.1.1 p.1.2 r)
    (snd done C) (ListTable.decision_poly.comp ((fst q R).fst'.prod (snd q R)))
  have compiled := ((cache_poly 3).comp (id'.prod ListTable.scheduled_paths_poly)).prod ListTable.scheduled_paths_poly
  exact (AutarkyProfile.dedup_poly R).comp ((map (map ListTable.signed_opposite_poly)).comp (chosen.comp compiled))

def learnMin (f : CNF Nat) : CNF Nat :=
  if ListTable.uniqueRows f then learnMinLists f else SupportClosure.LinearSeeds.learn f

theorem learn_eq (f : CNF Nat) : learnMin f = ListTable.learnNative f := by
  simp only [learnMin,ListTable.learnNative,learn_min_lists_eq]

theorem learn_poly : ComputableInPolyTime learnMin C C :=
  ListTable.unique_rows_poly.ite learn_min_lists_poly SupportClosure.LinearSeeds.learn_poly

def strengthenMin (f : CNF Nat) : CNF Nat :=
  f ++ (learnMin f).filter fun c => !f.any (fun r => WidthThreeProjection.subsumes (r,c))

theorem strengthen_eq (f : CNF Nat) : strengthenMin f = ListTable.strengthenNative f := by
  simp only [strengthenMin,ListTable.strengthenNative,learn_eq]

theorem strengthen_poly : ComputableInPolyTime strengthenMin C C := by
  let arg := encPair C R
  let cand := (fst arg R).snd'
  let row := snd arg R
  have known := anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => WidthThreeProjection.subsumes (r,p.2))
    (fst C R) (ListTable.subset_list_poly.comp (row.prod cand))
  exact listAppend' id' (filterWithInput (test := fun (f : CNF Nat) c => !f.any (fun r => WidthThreeProjection.subsumes (r,c)))
    learn_poly (bool_not.comp known))

end CanonicalResidual.Probe.SharedSeedConsequences.Minimum.Lists
