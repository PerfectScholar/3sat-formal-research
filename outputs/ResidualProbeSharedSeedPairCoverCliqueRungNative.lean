import ResidualProbeSharedSeedPairCoverCliqueRungBudget
import ResidualProbeSharedSeedPairWeightedTwinsNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery readWeight)
open WeightedTwins (readWeight_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev V := encPair N (encPair N N)
private abbrev W := encPair (encPair Es Es) N

set_option maxHeartbeats 1700000

private theorem update_poly :
    ComputableInPolyTime (fun p : Values × (Nat × Nat) => update p.2 p.1) (encPair V E) V := by
  let old := fst V E
  let price := snd V E
  have left₀ := binary_max' old.fst' price.fst'
  have right₀ := binary_max' old.snd'.fst' price.snd'
  have leftChoice := binary_add' price.fst' old.snd'.fst'
  have rightChoice := binary_add' price.snd' old.fst'
  have both := binary_max' old.snd'.snd' (binary_max' leftChoice rightChoice)
  exact left₀.prod (right₀.prod both)

theorem mass_poly : ComputableInPolyTime mass Es N :=
  binary_sum.comp (map (binary_add' (fst N N) (snd N N)))

theorem values_poly : ComputableInPolyTime values Es V := by
  let reverse := listReverse E
  let bits (xs : Edges) := (N (mass xs.reverse)).length
  let inv (_ : Edges) (used : Edges) (s : Values) :=
    s.1 ≤ mass used ∧ s.2.1 ≤ mass used ∧ s.2.2 ≤ mass used
  have span : PolyBounded (fun xs => (Es xs).length) (fun xs => 5*bits xs+2) :=
    ((PolyBounded.const 5).mul (mass_poly.comp reverse).polyBounded_length).add (.const 2)
  have run := (foldl_spec (step := fun s row => update row s) reverse
    (const (encOut := V) (0,0,0)) update_poly inv ?_ ?_ span ?_).1
  · exact run.of_enc_eq (fun _ => by rw [values,List.foldr_eq_foldl_reverse])
  · intro xs
    change 0 ≤ mass [] ∧ 0 ≤ mass [] ∧ 0 ≤ mass []
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · intro _ used s row _ held
    change s.1 ≤ mass used ∧ s.2.1 ≤ mass used ∧ s.2.2 ≤ mass used at held
    obtain ⟨a,b,c⟩ := held
    have cost : mass (used ++ [row]) = mass used + (row.1 + row.2) := by
      simp [mass,List.sum_append]
    change (update row s).1 ≤ _ ∧ (update row s).2.1 ≤ _ ∧ (update row s).2.2 ≤ _
    simp only [update,cost,max_le_iff]
    omega
  · intro xs used s part held
    obtain ⟨tail,same⟩ := part
    have upper : mass used ≤ mass xs.reverse := by
      change used ++ tail = xs.reverse at same
      rw [← same]
      simp [mass,List.sum_append]
    change s.1 ≤ mass used ∧ s.2.1 ≤ mass used ∧ s.2.2 ≤ mass used at held
    have measure (v : Nat) (h : v ≤ mass used) : (N v).length ≤ bits xs := by
      simp only [bits,length_encNat_eq_size]
      exact Nat.size_le_size (h.trans upper)
    have a := measure s.1 held.1
    have b := measure s.2.1 held.2.1
    have c := measure s.2.2 held.2.2
    simp only [V,length_encPair]
    omega

theorem labels_poly : ComputableInPolyTime labels Es Ns := by
  let item := snd Es E
  exact flatMapWithInput (f := fun (_ : Edges) e => [e.1,e.2]) id'
    (cons' item.fst' (cons' item.snd' (const [])))

private theorem lane_poly : ComputableInPolyTime lane Ns Es := by
  let arg := encPair Ns N
  let vertex := snd Ns N
  have others := filterWithInput (test := fun (p : List Nat × Nat) y => p.2 != y) (fst Ns N)
    (bool_not.comp (beq (fst arg N).snd' (snd arg N)))
  have pairs := mapWithInput (f := fun (p : List Nat × Nat) y => (p.2,y)) others
    ((fst arg N).snd'.prod (snd arg N))
  exact flatMapWithInput (f := fun (ns : List Nat) (x : Nat) =>
    (ns.filter (fun y => x != y)).map (fun y => (x,y))) (id' (encIn := Ns)) pairs

theorem graph_poly : ComputableInPolyTime graph Es Es := by
  have leftGraph := lane_poly.comp (map (fst N N))
  have rightGraph := lane_poly.comp (map (snd N N))
  exact listAppend' (listAppend' leftGraph rightGraph) id'

theorem edgeIn_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => edgeIn p.1 p.2)
    (encPair Es E) B := by
  let graph₀ := fst Es E
  let edge := snd Es E
  exact bool_or' (contains graph₀ edge) (contains graph₀ (edge.snd'.prod edge.fst'))

theorem check_poly : ComputableInPolyTime (fun p : Edges × Edges => check p.1 p.2) (encPair Es Es) B := by
  let input := encPair Es Es
  let giv := fst Es Es
  let layout := snd Es Es
  let ctx := fst input E
  let e := snd input E
  have ns := labels_poly.comp layout
  have ds := (AutarkyProfile.dedup_poly N).comp ns
  have nodupTest := beq ((length_list N).comp ds) ((length_list N).comp ns)
  have built := graph_poly.comp layout
  have front := allWithInput (test := fun (p : Edges × Edges) e => edgeIn (graph p.2) e) giv
    (edgeIn_poly.comp ((graph_poly.comp ctx.snd').prod e))
  have back := allWithInput (test := fun (p : Edges × Edges) e => edgeIn p.1 e) built
    (edgeIn_poly.comp (ctx.fst'.prod e))
  exact bool_and' nodupTest (bool_and' front back)

theorem weigh_poly :
    ComputableInPolyTime (fun p : Edges × Edges => weigh (readWeight p.1) p.2) (encPair Es Es) Es := by
  let ctx := fst (encPair Es Es) E
  let e := snd (encPair Es Es) E
  have l := readWeight_poly.comp (ctx.fst'.prod e.fst')
  have r := readWeight_poly.comp (ctx.fst'.prod e.snd')
  have body : ComputableInPolyTime (fun p : (Edges × Edges) × (Nat × Nat) =>
      (readWeight p.1.1 p.2.1,readWeight p.1.1 p.2.2)) (encPair (encPair Es Es) E) E := l.prod r
  exact mapWithInput (f := fun (p : Edges × Edges) e => (readWeight p.1 e.1,readWeight p.1 e.2))
    (snd Es Es) body

theorem affordable_poly :
    ComputableInPolyTime (fun p : Edges × Nat => affordable p.1 p.2) (encPair Es N) B := by
  let input := fst Es N
  have saved := (values_poly.comp input).snd'.snd'
  exact binary_le' (mass_poly.comp input) (binary_add' saved (snd Es N))

theorem decideWith_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Edges => decideWith p.1 p.2)
      (encPair W Es) (encOption B) := by
  let q := fst W Es
  let rs := snd W Es
  have valid := check_poly.comp (q.fst'.fst'.prod rs)
  have prices := weigh_poly.comp (q.fst'.snd'.prod rs)
  have allows := affordable_poly.comp (prices.prod q.snd')
  exact valid.ite ((optionSome B).comp allows) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
