import ResidualProbeSharedSeedLists
import ResidualProbeLinearSeedScheduleCoverage

/-! Binary bit-time certificates for the concrete bounded support table. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.ListTable

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev E := encPair L R
private abbrev D := encList E
private abbrev W := encPair R D
private abbrev I := encPair C C
private abbrev S := encPair D B
private abbrev Combined := encPair W R

set_option maxHeartbeats 1400000

theorem bits_le_of_subset {α : Type} (enc : α ↪ List Bool) {a b : List α}
    (nd : a.Nodup) (included : a ⊆ b) : (encList enc a).length ≤ (encList enc b).length := by
  obtain ⟨ordered,perm,sub⟩ := List.subperm_iff.mp (nd.subperm included)
  have same : (encList enc ordered).length = (encList enc b).length := by
    simp only [length_encList]
    exact (perm.map (fun x => 2*(enc x).length+1)).sum_eq
  exact (length_encList_sublist enc sub).trans_eq same

theorem normalize_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => normalize p.1 p.2)
    (encPair R R) R :=
  filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l) (fst R R)
    (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

private theorem cap_dedup_poly (cap : Nat) : ComputableInPolyTime (fun rows : CNF Nat =>
    (rows.filter (fun r => decide (r.length ≤ cap))).dedup) C C :=
  (AutarkyProfile.dedup_poly R).comp (filter (unary_le' (length_list L) (const cap)))

theorem join_poly (cap : Nat) : ComputableInPolyTime (fun p : Clause Nat × (CNF Nat × CNF Nat) =>
    join cap p.1 p.2.1 p.2.2) (encPair R (encPair C C)) C := by
  let J := encPair R (encPair C C)
  let A := encPair J R
  let v := (fst A R).fst'.fst'
  let p := (fst A R).snd'
  let q := snd A R
  have one := normalize_poly.comp (v.prod (listAppend' p q))
  have row := mapWithInput (f := fun (s : (Clause Nat × (CNF Nat × CNF Nat)) × Clause Nat) q =>
    normalize s.1.1 (s.2 ++ q)) (fst J R).snd'.snd' one
  exact (cap_dedup_poly cap).comp (flatMapWithInput
    (f := fun (s : Clause Nat × (CNF Nat × CNF Nat)) p => s.2.2.map fun q => normalize s.1 (p ++ q))
    (snd R (encPair C C)).fst' row)

theorem bucket_poly : ComputableInPolyTime (fun p : Rows × Lit => bucketOf p.1 p.2) (encPair D L) C := by
  let arg := encPair D L
  let literal := (fst arg E).snd'
  let row := snd arg E
  have useful := filterWithInput (test := fun (p : Rows × Lit) e => e.1 == p.2)
    (fst D L) (beq row.fst' literal)
  exact (AutarkyProfile.dedup_poly R).comp ((map (snd L R)).comp useful)

private theorem combine_step_poly (cap : Nat) : ComputableInPolyTime
    (fun p : ((Clause Nat × Rows) × CNF Nat) × Lit => join cap p.1.1.1 (bucketOf p.1.1.2 p.2) p.1.2)
      (encPair (encPair W C) L) C := by
  let ctx := fst (encPair W C) L
  let l := snd (encPair W C) L
  have b := bucket_poly.comp (ctx.fst'.snd'.prod l)
  exact (join_poly cap).comp (ctx.fst'.fst'.prod (b.prod ctx.snd'))

theorem combine_poly (cap : Nat) : ComputableInPolyTime
    (fun p : (Clause Nat × Rows) × Clause Nat => combineOf cap p.1.1 p.1.2 p.2) Combined C := by
  let context := fst W R
  have reverseR : ComputableInPolyTime List.reverse R R := by fun_prop
  have bound := ((ConsequenceClosure.shortWords_poly L cap).comp context.fst').polyBounded_length
  apply (foldlWith_spec (step := fun (p : Clause Nat × Rows) current l => join cap p.1 (bucketOf p.2 l) current)
    context (reverseR.comp (snd W R)) (const ([[]] : CNF Nat)) (combine_step_poly cap)
    (fun (p : (Clause Nat × Rows) × Clause Nat) _ current =>
      current.Nodup ∧ current ⊆ ConsequenceClosure.shortWords p.1.1 cap) ?_ ?_ bound ?_).1
  · intro p
    refine ⟨List.nodup_singleton _,?_⟩
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact ConsequenceClosure.mem_shortWords.mpr ⟨by simp,List.nil_subset _⟩
  · intro p _ state l _ _
    obtain ⟨unique,inside⟩ := join_shape cap p.1.1 (bucketOf p.1.2 l) state
    exact ⟨unique,fun r hr => ConsequenceClosure.mem_shortWords.mpr (inside r hr)⟩
  · exact fun _ _ _ _ h => bits_le_of_subset R h.1 h.2

theorem signed_opposite_poly : ComputableInPolyTime opposite L L :=
  (fst encNat B).prod (bool_not.comp (snd encNat B))

private theorem body_poly : ComputableInPolyTime (fun p : Clause Nat × Lit => body p.1 p.2) (encPair R L) R := by
  let input := encPair R L
  let l := (fst input L).snd'
  let x := snd input L
  have different : ComputableInPolyTime (fun p : (Clause Nat × Lit) × Lit => decide (p.2 ≠ p.1.2))
      (encPair input L) B := (bool_not.comp (decide_eq' x l)).of_enc_eq (fun _ => by simp)
  exact (map signed_opposite_poly).comp
    (filterWithInput (test := fun (p : Clause Nat × Lit) x => decide (x ≠ p.2)) (fst R L) different)

theorem rules_poly : ComputableInPolyTime rulesOf C D := by
  have row := mapWithInput (f := fun (r : Clause Nat) l => (l,body r l)) id' ((snd R L).prod body_poly)
  exact flatMapWithInput (f := fun (_ : CNF Nat) r => r.map fun l => (l,body r l)) id' (row.comp (snd C R))

theorem names_poly : ComputableInPolyTime names I R :=
  (AutarkyProfile.dedup_poly L).comp (listAppend' ((flatten L).comp (fst C C)) ((flatten L).comp (snd C C)))

theorem prepare_poly : ComputableInPolyTime prepare I W := names_poly.prod (rules_poly.comp (fst C C))

private theorem generate_poly (cap : Nat) : ComputableInPolyTime (fun p : Network × Rows => generate cap p.1 p.2)
    (encPair W D) D := by
  let base := encPair W D
  let arg := encPair base E
  let net := (fst base E).fst'
  let rule := snd base E
  have eligible := filterWithInput (test := fun (p : Network × Rows) r => p.1.1.contains r.1)
    (fst W D).snd' (contains net.fst' rule.fst')
  have merged := (combine_poly cap).comp ((net.fst'.prod (fst base E).snd').prod rule.snd')
  have emit := mapWithInput (f := fun (p : (Network × Rows) × Rule) r => (p.2.1,r)) merged
    ((fst arg R).snd'.fst'.prod (snd arg R))
  exact flatMapWithInput (f := fun (p : Network × Rows) rule =>
    (combineOf cap p.1.1 p.2 rule.2).map fun r => (rule.1,r)) eligible emit

theorem advance_poly (cap : Nat) : ComputableInPolyTime (fun p : Network × Rows => advanceOf cap p.1 p.2)
    (encPair W D) D :=
  (AutarkyProfile.dedup_poly E).comp (listAppend' (snd W D) (generate_poly cap))

theorem tick_poly (cap : Nat) : ComputableInPolyTime (fun p : Network × State => tick cap p.1 p.2)
    (encPair W S) S := by
  let ctx := fst W S
  let old := snd W S
  have next := (advance_poly cap).comp (ctx.prod old.fst')
  have size := length_list E
  exact old.snd'.ite old (next.prod (beq (size.comp next) (size.comp old.fst')))

theorem start_poly (cap : Nat) : ComputableInPolyTime (startOf cap) R D := by
  by_cases h : cap = 0
  · exact (const (encOut := D) ([] : Rows)).of_enc_eq (fun _ => by simp [startOf,h])
  · let one := (id' (encIn := L)).prod (cons' id' (const []))
    exact ((AutarkyProfile.dedup_poly E).comp (map one)).of_enc_eq (fun _ => by simp [startOf,h])

private theorem power_poly (d : Nat) : ComputableInPolyTime (fun n : Nat => n^d) encUnary encUnary := by
  induction d with
  | zero => simpa only [pow_zero] using (const (encIn := encUnary) (encOut := encUnary) 1)
  | succ d ih => exact (unary_mul' ih id').of_enc_eq (fun _ => by simp [pow_succ])

theorem fuel_poly (cap : Nat) : ComputableInPolyTime (fuel cap) W encUnary := by
  have n := (length_list L).comp (fst R D)
  have p := (power_poly cap).comp (unary_add' n (const 1))
  exact unary_mul' n (unary_mul' (const (cap+1)) p)

theorem bank_poly (cap : Nat) : ComputableInPolyTime (lineBank cap) R D := by
  have word := (ConsequenceClosure.shortWords_poly L cap).comp (fst R L)
  have row := mapWithInput (f := fun (p : Clause Nat × Lit) w => (p.2,w)) word
    ((fst (encPair R L) R).snd'.prod (snd (encPair R L) R))
  exact flatMapWithInput (f := fun (vocab : Clause Nat) l =>
    (ConsequenceClosure.shortWords vocab cap).map fun w => (l,w)) id' row

theorem compiled_poly (cap : Nat) : ComputableInPolyTime (compiled cap) W D := by
  have start : ComputableInPolyTime (init cap) W S := ((start_poly cap).comp (fst R D)).prod (const false)
  have bank := ((bank_poly cap).comp (fst R D)).prod (const (encOut := B) false)
  have run := (iterateWith_spec (step := tick cap) id' (fuel_poly cap) start (tick_poly cap)
    (fun (net : Network) _ state => state.1.Nodup ∧ state.1 ⊆ lineBank cap net.1)
    (fun net => start_shape cap net.1) (fun _ _ _ _ cont => tick_shape cont.1 cont.2)
    bank.polyBounded_length ?_).1
  · exact (fst D B).comp run
  · intro net _ state _ invariant
    have bound := bits_le_of_subset E invariant.1 invariant.2
    change (D state.1).length ≤ (D (lineBank cap net.1)).length at bound
    change (S state).length ≤ (S (lineBank cap net.1,false)).length
    rw [length_encPair,length_encPair]
    dsimp only
    have b : (B state.2).length = (B false).length := by cases state.2 <;> rfl
    omega

theorem conflicts_poly (cap : Nat) : ComputableInPolyTime (fun p : Clause Nat × Rows => conflictsOf cap p.1 p.2) W C := by
  let arg := encPair W E
  let q := fst W E
  let e := snd W E
  have against := bucket_poly.comp (q.snd'.prod (signed_opposite_poly.comp e.fst'))
  let env := fst arg R
  have merge := normalize_poly.comp (env.fst'.fst'.prod (listAppend' env.snd'.snd' (snd arg R)))
  have entries := mapWithInput (f := fun (p : (Clause Nat × Rows) × Entry) r => normalize p.1.1 (p.2.2 ++ r)) against merge
  exact (cap_dedup_poly cap).comp (flatMapWithInput (f := fun (p : Clause Nat × Rows) e =>
    (bucketOf p.2 (opposite e.1)).map fun r => normalize p.1 (e.2 ++ r)) (snd R D) entries)

theorem empty_row_poly : ComputableInPolyTime Probe.emptyRow C B := by
  apply (contains (id' (encIn := C)) (const ([] : Clause Nat))).of_enc_eq
  intro f
  apply congrArg B
  rw [Bool.eq_iff_iff,Probe.emptyRow_iff,List.contains_iff_mem]

theorem cache_poly (cap : Nat) : ComputableInPolyTime (cache cap) I (encPair B C) :=
  (empty_row_poly.comp (fst C C)).prod ((conflicts_poly cap).comp (names_poly.prod ((compiled_poly cap).comp prepare_poly)))

theorem subset_list_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains)
    (encPair R R) B :=
  allWithInput (test := fun (p : Clause Nat × Clause Nat) x => p.2.contains x) (fst R R)
    (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

theorem decision_poly : ComputableInPolyTime (fun p : (Bool × CNF Nat) × Clause Nat => decision p.1.1 p.1.2 p.2)
    (encPair (encPair B C) R) B := by
  let ctx := encPair B C
  let arg := encPair ctx R
  let data := fst ctx R
  have someBad := anyWithInput (test := fun (p : (Bool × CNF Nat) × Clause Nat) s => s.all p.2.contains)
    data.snd' (subset_list_poly.comp ((snd arg R).prod (fst arg R).snd'))
  exact bool_or' data.fst' someBad

theorem batch_poly (cap : Nat) : ComputableInPolyTime (batchOf cap) I (encList B) := by
  let arg := encPair (encPair B C) C
  have use := mapWithInput (f := fun (p : (Bool × CNF Nat) × CNF Nat) r => decision p.1.1 p.1.2 r)
    (snd (encPair B C) C) (decision_poly.comp ((fst arg R).fst'.prod (snd arg R)))
  exact use.comp ((cache_poly cap).prod (snd C C))

theorem batch_exact (cap : Nat) (q : Input) (unique : ∀ r ∈ q.1,r.Nodup)
    (eligible : ∀ p ∈ q.2,(p.map Prod.fst).Nodup ∧ p.toFinset.card ≤ cap) :
    batchOf cap q = q.2.map (fun p => Probe.scan 0 (q.1.restrictList p)) :=
  (batch_view cap q).trans (SharedSeedConsequences.batch_exact unique eligible)

def learnLists (f : CNF Nat) : CNF Nat :=
  let queries := scheduledPaths f
  let done := cache 3 (f,queries)
  ((queries.filter (decision done.1 done.2)).map (List.map opposite)).dedup

private theorem emit_queries (queries : CNF Nat) (test : Clause Nat → Bool) :
    emit queries (queries.map test) = (queries.filter test).map (List.map opposite) := by
  induction queries with
  | nil => rfl
  | cons p tail ih => cases h : test p <;> simp [emit,h] at ih ⊢ <;> exact ih

theorem learn_lists_eq {f : CNF Nat} (unique : ∀ r ∈ f,r.Nodup) :
    learnLists f = SupportClosure.LinearSeeds.learn f := by
  calc
    learnLists f = (emit (scheduledPaths f) (batchOf 3 (f,scheduledPaths f))).dedup := by
      unfold learnLists batchOf
      dsimp only
      rw [emit_queries]
    _ = learnWithTable f := by rw [batch_view]; rfl
    _ = _ := learn_with_table_eq unique

theorem scheduled_paths_poly : ComputableInPolyTime scheduledPaths C C := by
  let names := encList encNat
  exact flatMapWithInput (f := fun (_ : CNF Nat) s => SupportClosure.LinearSeeds.assignments s)
    SupportClosure.LinearSeeds.schedule_poly
    (SupportClosure.LinearSeeds.assignments_poly.comp (snd C names))

theorem learn_lists_poly : ComputableInPolyTime learnLists C C := by
  let ready := encPair B C
  let bundled := encPair ready C
  have reject := decision_poly.comp ((fst bundled R).fst'.prod (snd bundled R))
  have chosen := filterWithInput (test := fun (p : (Bool × CNF Nat) × CNF Nat) r => decision p.1.1 p.1.2 r)
    (snd ready C) reject
  have compiled := ((cache_poly 3).comp (id'.prod scheduled_paths_poly)).prod scheduled_paths_poly
  exact (AutarkyProfile.dedup_poly R).comp ((map (map signed_opposite_poly)).comp (chosen.comp compiled))

def uniqueRows (f : CNF Nat) : Bool := f.all (fun r => r.dedup.length == r.length)

theorem unique_rows_exact (f : CNF Nat) : uniqueRows f = true ↔ ∀ r ∈ f,r.Nodup := by
  simp only [uniqueRows,List.all_eq_true,beq_iff_eq]
  constructor
  · intro all r hr
    have same := (List.dedup_sublist r).eq_of_length (all r hr)
    exact same ▸ List.nodup_dedup r
  · intro all r hr
    rw [List.dedup_eq_self.mpr (all r hr)]

theorem unique_rows_poly : ComputableInPolyTime uniqueRows C B := by
  let r := snd C R
  have count := (length_list L).comp r
  have short := (length_list L).comp ((AutarkyProfile.dedup_poly L).comp r)
  exact allWithInput (test := fun (_ : CNF Nat) r => r.dedup.length == r.length) id' (beq short count)

def learnNative (f : CNF Nat) : CNF Nat :=
  if uniqueRows f then learnLists f else SupportClosure.LinearSeeds.learn f

theorem learn_native_eq (f : CNF Nat) : learnNative f = SupportClosure.LinearSeeds.learn f := by
  cases h : uniqueRows f
  · simp [learnNative,h]
  · simp [learnNative,h,learn_lists_eq ((unique_rows_exact f).mp h)]

theorem learn_native_poly : ComputableInPolyTime learnNative C C :=
  unique_rows_poly.ite learn_lists_poly SupportClosure.LinearSeeds.learn_poly

def strengthenNative (f : CNF Nat) : CNF Nat :=
  f ++ (learnNative f).filter fun c => !f.any (fun r => WidthThreeProjection.subsumes (r,c))

theorem strengthen_native_eq (f : CNF Nat) : strengthenNative f = SupportClosure.LinearSeeds.strengthen f := by
  simp only [strengthenNative,SupportClosure.LinearSeeds.strengthen,SupportClosure.LinearSeeds.fresh,learn_native_eq]

theorem strengthen_native_poly : ComputableInPolyTime strengthenNative C C := by
  let arg := encPair C R
  let candidate := (fst arg R).snd'
  let row := snd arg R
  have hasSub := anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => WidthThreeProjection.subsumes (r,p.2))
    (fst C R) (subset_list_poly.comp (row.prod candidate))
  have fresh := filterWithInput (test := fun (f : CNF Nat) c => !f.any (fun r => WidthThreeProjection.subsumes (r,c)))
    learn_native_poly (bool_not.comp hasSub)
  exact listAppend' id' fresh

open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation in
def solveNative (f : CNF Nat) : Option Bool :=
  (Subsuming.solve (strengthenNative f)).orElse (fun _ => Subsuming.solve f)

theorem solve_native_eq (f : CNF Nat) : solveNative f = SupportClosure.LinearSeeds.solve f := by
  simp only [solveNative,SupportClosure.LinearSeeds.solve,strengthen_native_eq]

open CanonicalResidual.BinaryTorsoPath CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation in
theorem solve_native_poly : ComputableInPolyTime solveNative C (encOption B) :=
  Mixed.orElse_poly (Subsuming.solve_poly.comp strengthen_native_poly) Subsuming.solve_poly

theorem solve_native_exact {f : CNF Nat} {b : Bool} (answered : solveNative f = some b) :
    b = true ↔ f.Satisfiable := SupportClosure.LinearSeeds.solve_exact (solve_native_eq f ▸ answered)

theorem staged_native_yields_binary :
    [(0,false),(1,false)] ∈ CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming.shorten
      (strengthenNative SupportClosure.LinearSeeds.staged) := by
  rw [strengthen_native_eq]
  exact SupportClosure.LinearSeeds.staged_yields_binary

end CanonicalResidual.Probe.SharedSeedConsequences.ListTable
