import ResidualUnitBankAdaptiveSharedGateSchedule

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1500000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev T := encPair L L
private abbrev Q := encPair C K
private abbrev O := encPair K C

private theorem wide_rows_poly : ComputableInPolyTime wideRows C C := by
  have short : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B :=
    unary_le' (length_list L) (const 3)
  have wide : ComputableInPolyTime (fun r : Clause Nat => decide (3 < r.length)) R B :=
    (bool_not.comp short).of_enc_eq (fun r => by
      by_cases small : r.length ≤ 3
      · simp [small,Nat.not_lt.mpr small]
      · simp [small,Nat.lt_of_not_ge small])
  exact filter wide

private theorem shared_pair_poly :
    ComputableInPolyTime (fun p : CNF Nat × Pair => sharedPair p.1 p.2) (encPair C T) B := by
  let ctx := encPair C T
  let pair := snd C T
  let row := snd ctx R
  let passed := (fst ctx R).snd'
  have apart := bool_not.comp (beq pair.fst'.fst' pair.snd'.fst')
  have test := bool_and' (contains row passed.fst') (contains row passed.snd')
  have all := allWithInput
    (test := fun (p : CNF Nat × Pair) r => r.contains p.2.1 && r.contains p.2.2)
    (wide_rows_poly.comp (fst C T)) test
  exact bool_and' apart all

private theorem pair_candidates_poly : ComputableInPolyTime candidates C (encList T) := by
  let header := encPair R L
  let data := fst header L
  let right := snd header L
  have per := mapWithInput (f := fun (p : Clause Nat × Lit) k => (p.2,k))
    (fst R L) (data.snd'.prod right)
  have both := flatMapWithInput (f := fun (r : Clause Nat) l => r.map (fun k => (l,k))) id' per
  exact both.comp (listHeadDWithInput wide_rows_poly (const ([] : Clause Nat)))

theorem choose_pair_poly : ComputableInPolyTime choosePair C (encOption T) :=
  findWithInput (test := fun f p => sharedPair f p) pair_candidates_poly shared_pair_poly

private theorem shrink_poly :
    ComputableInPolyTime (fun p : (Nat × Pair) × Clause Nat => shrink p.1.1 p.1.2 p.2)
      (encPair (encPair N T) R) R := by
  let args := encPair (encPair N T) R
  let data := fst args L
  let l := snd args L
  let labels := data.fst'.snd'
  let a := fst (encPair N T) R
  let row := snd (encPair N T) R
  have short := unary_le' ((length_list L).comp row) (const 3)
  have keep := bool_and' (bool_not.comp (beq l labels.fst')) (bool_not.comp (beq l labels.snd'))
  have clean := filterWithInput (test := fun (p : (Nat × Pair) × Clause Nat) l =>
    l != p.1.2.1 && l != p.1.2.2) row keep
  exact short.ite row (cons' (a.fst'.prod (const true)) clean)

theorem pack_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Pair) => pack p.1 p.2.1 p.2.2)
      (encPair C (encPair N T)) C := by
  let J := encPair N T
  let j := snd C J
  let atRow := fst (encPair C J) R
  let row := snd (encPair C J) R
  have definition := cons' (j.fst'.prod (const false)) (cons' j.snd'.fst' (cons' j.snd'.snd' (const [])))
  have trimmed := mapWithInput (f := fun (p : CNF Nat × (Nat × Pair)) r => shrink p.2.1 p.2.2 r)
    (fst C J) (shrink_poly.comp (atRow.snd'.prod row))
  exact (AutarkyProfile.dedup_poly R).comp (cons' definition trimmed)

private theorem width_four_poly : ComputableInPolyTime widthFour C B :=
  allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 4))

theorem offer_poly : ComputableInPolyTime (fun p : CNF Nat × Names => offer p.1 p.2) Q (encOption O) := by
  let P := encPair Q C
  let right := snd Q C
  have minimum := unary_le' (const 2) ((length_list N).comp (snd C K))
  have carry := (fst Q C).snd'
  have label := listHeadDWithInput carry (const 0)
  let data := fst P T
  let pair := snd P T
  have build := pack_poly.comp (data.snd'.prod ((label.comp data).prod pair))
  have emit := (carry.comp data).prod build
  have choose := optionMapWithInput
    (f := fun (p : (CNF Nat × Names) × CNF Nat) k => (p.1.2,pack p.2 (p.1.2.headD 0) k))
    (choose_pair_poly.comp right) emit
  have guarded := (width_four_poly.comp right).ite choose (const none)
  refine (minimum.ite (guarded.comp (id'.prod SymbolicBlock.compile_poly)) (const none)).of_enc_eq ?_
  rintro ⟨f,s⟩
  by_cases enough : 2 ≤ s.length <;> simp [offer,enough]

theorem pick_poly : ComputableInPolyTime pick C (encOption O) :=
  findSome_poly (encC := C) (encO := O) (offer := offer) ScopeWindow.catalogue_poly offer_poly

theorem step_poly : ComputableInPolyTime step C C := by
  have choose := optionElimWithInput (body := fun (_ : CNF Nat) (a : Offer) => a.2) pick_poly id'
    (snd C O).snd'
  exact (beq SymbolicBlock.safe_step_poly id').ite choose SymbolicBlock.safe_step_poly

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have each (k : Nat) (f : CNF Nat) : (step^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (step_sat f)
  exact each _ f

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ prepare f,r.length ≤ 3 := by
  have each (k : Nat) : ∀ r ∈ step^[k] f,r.length ≤ 3 := by
    induction k with
    | zero => exact width
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact each _

theorem prepare_fixed (f : CNF Nat) : step (prepare f) = prepare f := by
  have each (k : Nat) (f : CNF Nat) (enough : f.numVars ≤ k) : step (step^[k] f) = step^[k] f := by
    induction k generalizing f with
    | zero =>
      change step f = f
      by_contra h
      have lt := step_decreases h
      omega
    | succ k ih =>
      by_cases fixed : step f = f
      · rw [Function.iterate_fixed fixed,fixed]
      · have lt := step_decreases fixed
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact each _ f (by simp [CNF.length_distinctVars])

theorem prepare_core {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ScopeWindow.NoWindow (prepare f) ∧ SymbolicBlock.NoShortBlock (prepare f) ∧ NoPackedBlock (prepare f) :=
  (step_fixed_iff (prepare_width width)).mp (prepare_fixed f)

theorem rounds_shape (f : CNF Nat) (k : Nat) : let g := step^[k] f
    g.distinctVars ⊆ f.distinctVars ∧ (g = f ∨ (g.Nodup ∧ ∀ r ∈ g,r.length ≤ 3)) := by
  induction k with
  | zero => exact ⟨fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let g := step^[k] f
    have names : g.distinctVars ⊆ f.distinctVars := ih.1
    refine ⟨fun _ used => names (step_names g used),?_⟩
    rcases step_shape g with eq | shape
    · rw [eq]; exact ih.2
    · exact Or.inr shape

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  iterate ((length_list N).comp (CNF.computableInPolyTime_distinctVars N))
    id' step_poly SymbolicBlock.storage_poly (fun f k _ =>
      SymbolicBlock.storage_of_shape (rounds_shape f k).1 (rounds_shape f k).2)

theorem P_eq_NP_of_no_packed_blocks (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → ScopeWindow.NoWindow f → SymbolicBlock.NoShortBlock f →
      NoPackedBlock f → (ask f = true ↔ f.Satisfiable)) {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply SymbolicBlock.P_eq_NP_of_no_short_blocks (fun f => ask (prepare f)) (native.comp prepare_poly) _ enc
  intro f width _ _
  obtain ⟨a,b,c⟩ := prepare_core width
  exact (correct _ (prepare_width width) a b c).trans (prepare_sat f)

def run (f : CNF Nat) : Option Bool := leaf (prepare f.unitPropagate)

theorem run_exact {f : CNF Nat} {b : Bool} (got : run f = some b) : b = true ↔ f.Satisfiable :=
  (leaf_exact got).trans ((prepare_sat _).trans (CNF.satisfiable_unitPropagate_iff _))

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  leaf_poly.comp (prepare_poly.comp Probe.unit_poly)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate
