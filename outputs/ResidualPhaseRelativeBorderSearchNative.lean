import ResidualPhaseRelativeBorderSearchRun

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

private abbrev C := encCNF
private abbrev N := encList encNat
private abbrev B := encPair encNat (encPair encNat encNat)
private abbrev Seed := encPair (encPair encNat encNat) encNat
private abbrev Q := Trim.encQuery
private abbrev R := encPair B N
private abbrev O := encOption C

set_option maxHeartbeats 1550000

theorem borders_poly : ComputableInPolyTime borders C (encList B) := by
  let seed := id' (encIn := Seed)
  have orderedTest : ComputableInPolyTime ordered Seed encBool :=
    bool_and' (binary_lt' seed.fst'.fst' seed.fst'.snd') (binary_lt' seed.fst'.snd' seed.snd')
  have toNames : ComputableInPolyTime toBorder Seed B :=
    seed.fst'.fst'.prod (seed.fst'.snd'.prod seed.snd')
  exact ((ComputableInPolyTime.map toNames).comp (filter orderedTest)).comp TwoTerminal.activeSeeds_poly

private theorem names_poly : ComputableInPolyTime names B N := by
  let b := id' (encIn := B)
  exact cons' b.fst' (cons' b.snd'.fst' (cons' b.snd'.snd' (const [])))

theorem query_poly : ComputableInPolyTime (fun p : CNF Nat × Border => query p.1 p.2) (encPair C B) Q := by
  let input := encPair C B
  let parent := fst input encNat
  let labels := (CNF.computableInPolyTime_distinctVars encNat).comp (fst C B)
  have unmarked := bool_not.comp (contains (names_poly.comp parent.snd') (snd input encNat))
  exact (fst C B).prod (filterWithInput (test := fun (p : CNF Nat × Border) v => !(names p.2).contains v) labels unmarked)

theorem reach_poly :
    ComputableInPolyTime (fun p : Trim.Query × Nat => Blocks.reach (fuel p.1) p.1 p.2) (encPair Q encNat) N := by
  let input := encPair Q encNat
  let parent := fst Q encNat
  let start (p : Trim.Query × Nat) := [p.2]
  have initial : ComputableInPolyTime start input N := cons' (snd Q encNat) (const [])
  have active := Blocks.active_poly.comp parent
  have count := (length_list encNat).comp active
  let size (p : Trim.Query × Nat) := (N (start p)).length + (N (Blocks.active p.1)).length
  have sub (p : Trim.Query) (seen : List Nat) : (N (Blocks.grow p seen)).length ≤ (N (Blocks.active p)).length :=
    length_encList_sublist encNat List.filter_sublist
  exact (iterateWith_spec (step := Blocks.grow) parent count initial Blocks.grow_poly
    (fun x _ state => (N state).length ≤ size x)
    (fun _ => Nat.le_add_right ..)
    (fun p _ state _ _ => (sub p.1 state).trans (Nat.le_add_left ..))
    (size := size) (initial.polyBounded_length.add active.polyBounded_length) (fun _ _ _ _ h => h)).1

private theorem blocks_poly : ComputableInPolyTime (fun p : Trim.Query => Blocks.blocks (fuel p) p) Q (encList N) := by
  let input := encPair Q encNat
  let parent := fst input encNat
  have offer : ComputableInPolyTime (fun p : Trim.Query × Nat => Blocks.offer (fuel p.1) p.1 p.2) input N :=
    filterWithInput (test := fun (p : Trim.Query × Nat) v => (Blocks.reach (fuel p.1) p.1 p.2).contains v)
      (Blocks.active_poly.comp (fst Q encNat)) (contains (reach_poly.comp parent) (snd input encNat))
  exact (AutarkyProfile.dedup_poly N).comp (mapWithInput Blocks.active_poly offer)

theorem interiors_poly : ComputableInPolyTime (fun p : CNF Nat × Border => interiors p.1 p.2) (encPair C B) (encList N) :=
  blocks_poly.comp query_poly

theorem regions_poly : ComputableInPolyTime regions C (encList R) := by
  let input := encPair C B
  have pair := (fst input N).snd'.prod (snd input N)
  have offers := mapWithInput (f := fun (p : CNF Nat × Border) b => (p.2,b)) interiors_poly pair
  exact flatMapWithInput (f := fun (f : CNF Nat) (b : Border) => (interiors f b).map (b, ·)) borders_poly offers

theorem offers_poly : ComputableInPolyTime offers C (encList O) :=
  mapWithInput (f := Minimum.reduce) regions_poly Minimum.reduce_poly

theorem detectThree_poly : ComputableInPolyTime detectThree C O := by
  have found := findWithInput (test := fun (_ : CNF Nat) v => v.isSome) offers_poly (optionIsSome (snd C O))
  have run := optionElimWithInput (body := fun (_ : CNF Nat) a => a) found (const none) (snd C O)
  apply run.of_enc_eq
  intro f
  cases h : (offers f).find? Option.isSome <;> simp [detectThree,h]

theorem detect_poly : ComputableInPolyTime detect C O := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) g => some g)
    HullRegion.detect_poly detectThree_poly ((optionSome C).comp (snd C C))
  apply run.of_enc_eq
  intro f
  cases h : HullRegion.detect f <;> simp [detect,h]

theorem step_poly : ComputableInPolyTime step C C := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) g => g) detect_poly id' (snd C C)
  exact run.of_enc_eq (fun f => by cases h : detect f <;> simp [step,h])

theorem run_poly : ComputableInPolyTime run C C := by
  let count := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact (iterate_spec count id' step_poly
    (fun (f : CNF Nat) _ g => Minimum.bits g ≤ Minimum.bits f)
    (fun _ => le_rfl)
    (fun _ _ g _ h => (step_invariants g).2.1.trans h)
    (size := Minimum.bits) PolyBounded.self (fun _ _ _ _ h => h)).1

theorem solve_poly : ComputableInPolyTime solve C (encOption encBool) := HullSplit.solve_poly.comp run_poly

abbrev FixedThree := {f : CNF Nat // (∀ r ∈ f, r.length ≤ 3) ∧ detect f = none}

def encFixed : FixedThree ↪ List Bool := (Function.Embedding.subtype _).trans C

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedThree :=
  if wide : widthCheck f then
    ⟨run f,(run_invariants f).2.2.2 ((widthCheck_iff f).mp wide),run_fixed f⟩
  else
    ⟨run [[]],(run_invariants [[]]).2.2.2 (by simp),run_fixed [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed C encFixed := by
  have test : ComputableInPolyTime widthCheck C encBool := computableInPolyTime_all_length_le 3
  apply (test.ite run_poly (const (run [[]]))).of_enc_eq
  intro f
  by_cases h : widthCheck f = true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_exact (f : CNF Nat) : (reduceToFixed f).val.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).val.Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f = true
  · simpa [reduceToFixed,h] using (run_invariants f).1
  · have no : ¬ (run [[]]).Satisfiable := by
      rw [(run_invariants [[]]).1]
      simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

theorem P_eq_NP_of_fixed_solver (ask : FixedThree → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.val.Satisfiable)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_exact f)) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.Search
