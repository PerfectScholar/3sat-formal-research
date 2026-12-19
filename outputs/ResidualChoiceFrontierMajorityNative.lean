import ResidualChoiceFrontierMajorityEliminate

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev D := encPair T (encPair T T)
private abbrev R := encPair T W
private abbrev S := encPair R W
private abbrev C := encPair S W
private abbrev X := encPair F encNat

private theorem vote_poly :
    ComputableInPolyTime (fun p : Value × Value × Value => vote p.1 p.2.1 p.2.2) (encPair V (encPair V V)) V := by
  let x := fst V (encPair V V)
  let y := (snd V (encPair V V)).fst'
  let z := (snd V (encPair V V)).snd'
  exact (bool_or' (beq x y) (beq x z)).ite x ((beq y z).ite y (const (some false)))

theorem check_poly : ComputableInPolyTime check T encBool := by
  let arg := fst C encNat
  let v := snd C encNat
  let source := arg.fst'.fst'.fst'.fst'
  let a := arg.fst'.fst'.snd'
  let b := arg.fst'.snd'
  let c := arg.snd'
  let table := (fst S W).fst'.fst'
  let listA := (fst T W)
  let listB := (fst R W).fst'
  have getA := read_poly.comp ((source.prod a).prod v)
  have getB := read_poly.comp ((source.prod b).prod v)
  have getC := read_poly.comp ((source.prod c).prod v)
  have combineAt := vote_poly.comp (getA.prod (getB.prod getC))
  have word := mapWithInput (f := fun (p : ((Table × Word) × Word) × Word) v =>
    combine (read p.1.1.1.1 p.1.1.2) (read p.1.1.1.1 p.1.2) (read p.1.1.1.1 p.2) v)
    table.fst' combineAt
  have valid := contains table.snd' word
  have allC := allWithInput (test := fun (p : (Table × Word) × Word) z =>
    eval p.1.1 (combine (read p.1.1.1 p.1.2) (read p.1.1.1 p.2) (read p.1.1.1 z)))
    (RowProjection.rows_poly.comp listB) valid
  have allB := allWithInput (test := fun (p : Table × Word) y =>
    (RowProjection.rows p.1).all fun z =>
      eval p.1 (combine (read p.1.1 p.2) (read p.1.1 y) (read p.1.1 z)))
    (RowProjection.rows_poly.comp listA) allC
  exact allWithInput (test := fun (t : Table) x =>
    (RowProjection.rows t).all fun y => (RowProjection.rows t).all fun z =>
      eval t (combine (read t.1 x) (read t.1 y) (read t.1 z)))
    RowProjection.rows_poly allB

theorem pairs_poly : ComputableInPolyTime pairs T F := by
  have keys := (ConsequenceClosure.shortWords_poly encNat 2).comp
    ((AutarkyProfile.dedup_poly encNat).comp (fst N (encList W)))
  exact mapWithInput (f := RowProjection.project) keys RowProjection.project_poly

private theorem prep_poly : ComputableInPolyTime prep F F :=
  (AutarkyProfile.dedup_poly T).comp
    (flatMapWithInput (f := fun (_ : Network) t => pairs t) id' (pairs_poly.comp (snd F T)))

private theorem touches_poly : ComputableInPolyTime (fun p : (Network × Nat) × Table => p.2.1.contains p.1.2)
    (encPair X T) encBool := contains (snd X T).fst' (fst X T).snd'

private theorem bucket_poly :
    ComputableInPolyTime (fun p : Network × Nat => SemanticScope.bucket p.1 p.2) X F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => t.1.contains p.2)
    (fst F encNat) touches_poly
  exact raw.of_enc_eq (fun _ => rfl)

private theorem outside_poly :
    ComputableInPolyTime (fun p : Network × Nat => SemanticScope.outside p.1 p.2) X F := by
  have raw := filterWithInput (test := fun (p : Network × Nat) (t : Table) => !t.1.contains p.2)
    (fst F encNat) (bool_not.comp touches_poly)
  exact raw.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 1400000 in
theorem eliminate_poly : ComputableInPolyTime (fun p : Network × Nat => eliminate p.1 p.2) X F := by
  let q := snd X D
  let p := fst X D
  have picked := cons' q.fst' (cons' q.snd'.fst' (cons' q.snd'.snd' (const ([] : Network))))
  have projectionPoly := (SemanticScope.emit_poly 4).comp (picked.prod p.snd')
  have offered := LocalWitness.triples_poly.comp bucket_poly
  have replacement := flatMapWithInput (f := fun (p : Network × Nat) q => pairs (projected p.2 q))
    offered (pairs_poly.comp projectionPoly)
  exact (AutarkyProfile.dedup_poly T).comp (listAppend' replacement outside_poly)

private theorem advance_poly : ComputableInPolyTime advance F F := by
  have found := findWithInput (test := fun (_ : Network) (_ : Nat) => true) names_poly (const true)
  exact found.optionElimWithInput (body := eliminate) id' eliminate_poly

open ConsequenceClosure (shortWords mem_shortWords)

theorem pairs_pool {t u : Table} {alphabet : List Nat} (within : t.1 ⊆ alphabet)
    (used : u ∈ pairs t) : u ∈ LocalWitness.tablePool 2 alphabet := by
  obtain ⟨sub,_,ns,rfl⟩ := pair_properties used
  have width : ns.length ≤ 2 := (pair_properties used).2.1
  have keys : ns ⊆ alphabet := fun _ h => within (sub h)
  have values : (RowProjection.project t ns).2 ⊆ shortWords palette 2 := by
    intro w hw
    apply mem_shortWords.mpr
    refine ⟨(RowProjection.row_projection_length hw).symm ▸ width,?_⟩
    intro x _
    cases x with
    | none => simp [palette]
    | some b => cases b <;> simp [palette]
  have unique : (RowProjection.project t ns).2.Nodup := List.nodup_dedup _
  exact List.mem_flatMap.mpr ⟨ns,mem_shortWords.mpr ⟨width,keys⟩,
    List.mem_map.mpr ⟨(RowProjection.project t ns).2,
      mem_shortWords.mpr ⟨unique.length_le_of_subset values,values⟩,rfl⟩⟩

theorem prep_names (ts : Network) : names (prep ts) ⊆ names ts := by
  intro v hv
  obtain ⟨t,ht,field⟩ := mem_names.mp hv
  obtain ⟨s,hs,chosen⟩ := List.mem_flatMap.mp (List.mem_dedup.mp ht)
  exact mem_names.mpr ⟨s,hs,(pair_properties chosen).1 field⟩

private def InPool (source state : Network) : Prop :=
  state.Nodup ∧ state ⊆ LocalWitness.tablePool 2 (names source) ∧ names state ⊆ names source

private theorem prep_pool (source : Network) : InPool source (prep source) := by
  refine ⟨List.nodup_dedup _,?_ ,prep_names source⟩
  intro t used
  obtain ⟨s,hs,chosen⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  exact pairs_pool (fun v hv => mem_names.mpr ⟨s,hs,hv⟩) chosen

private theorem advance_pool {source s : Network} (old : InPool source s) : InPool source (advance s) := by
  cases h : firstName s with
  | none => simpa [advance,h] using old
  | some v =>
    rw [advance,h,Option.elim_some]
    refine ⟨List.nodup_dedup _,?_ ,fun _ used => old.2.2 ((eliminate_names s v).1 used)⟩
    intro t ht
    rcases List.mem_append.mp (List.mem_dedup.mp ht) with made | prior
    · obtain ⟨q,hq,chosen⟩ := List.mem_flatMap.mp made
      exact pairs_pool (fun _ hv => old.2.2 (projected_names hq hv).1) chosen
    · exact old.2.1 (SemanticScope.mem_outside.mp prior).1

theorem sweep_poly : ComputableInPolyTime sweep F F := by
  let pool (ts : Network) := LocalWitness.tablePool 2 (names ts)
  let inv (src : Network) (_ : Nat) (state : Network) := InPool src state
  have bits := ((LocalWitness.tablePool_poly 2).comp names_poly).polyBounded_length
  have rate : PolyBounded (fun ts => (F ts).length) (fun ts => (F (pool ts)).length * (2*(F (pool ts)).length+1)) :=
    bits.mul (((PolyBounded.const 2).mul bits).add (PolyBounded.const 1))
  have count := (length_list encNat).comp (names_poly.comp prep_poly)
  refine (iterate_spec count prep_poly advance_poly inv prep_pool
    (fun _ _ _ _ h => advance_pool h) rate ?_).1
  intro src _ state _ present
  have limit := (present.1.length_le_of_subset present.2.1).trans (length_le_length_encList T (pool src))
  have each (t : Table) (ht : t ∈ state) : (T t).length ≤ (F (pool src)).length :=
    SizedListEncoding.length_elem_le (encA := T) (encL := F) _ _ (present.2.1 ht)
  exact (length_encList_le T _ each).trans (Nat.mul_le_mul_right _ limit)

theorem decideMajority_poly : ComputableInPolyTime decideMajority F (encOption encBool) := by
  have tested := allWithInput (test := fun (_ : Network) t => check t) id' (check_poly.comp (snd F T))
  have verdict := BlockSummary.check_poly.comp (sweep_poly.prod (const (([],[]) : List Nat × Word)))
  exact tested.ite ((optionSome encBool).comp verdict) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority
