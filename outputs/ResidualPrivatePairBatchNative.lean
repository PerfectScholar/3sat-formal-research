import ResidualPrivatePairBatch
import AffineConditionalSyndromeSharedPivotNative

namespace CanonicalResidual.PrivatePairBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SinglePairPivot (rowCount eligible)
open BooleanWitnessAlgebra.Conditional.Syndrome
open BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice (Groups Safe encGroups)

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev I := encPair C N
private abbrev S := encList N
private abbrev O := encOption B

private theorem count_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => rowCount p.1 (p.2,b)) I encUnary := by
  let inRow := (fst I R).snd'.prod (const (encOut := B) b)
  have rows := filterWithInput (test := fun (p : CNF Nat × Nat) r => r.contains (p.2,b))
    (fst C N) (PureSweep.contains_poly.comp ((snd I R).prod inRow))
  apply ((length_list R).comp rows).of_enc_eq
  intro p
  simp only [Function.comp_apply,rowCount,List.countP_eq_length_filter]

theorem candidate_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => candidate p.1 p.2) I B :=
  bool_and' (unary_le' (count_poly false) (const 1)) (unary_le' (count_poly true) (const 1))

theorem schedule_poly : ComputableInPolyTime schedule C S :=
  filterWithInput (CNF.computableInPolyTime_distinctVars N) candidate_poly

private theorem step_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => step p.1 p.2) I C :=
  SinglePairPivot.eligible_poly.ite BoundedPivot.output_poly (fst C N)

private theorem step_encoding (f : CNF Nat) (v : Nat) : (C (step f v)).length ≤ (C f).length := by
  cases h : eligible (f,v)
  · simp [step,h]
  · simpa [step,h] using SinglePairPivot.output_encoding (f,v) h

theorem process_encoding (f : CNF Nat) (vs : List Nat) :
    (C (process f vs)).length ≤ (C f).length := by
  induction vs generalizing f with
  | nil => exact le_rfl
  | cons v rest ih => exact (ih (step f v)).trans (step_encoding f v)

theorem project_encoding (f : CNF Nat) : (C (project f)).length ≤ (C f).length :=
  process_encoding f (schedule f)

theorem process_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => process p.1 p.2) (encPair C S) C :=
  foldl_of_bounded_growth (snd C S) (fst C S) step_poly (growth := 0) fun f v => by
    simpa only [Nat.add_zero] using step_encoding f v

theorem project_poly : ComputableInPolyTime project C C :=
  process_poly.comp (id'.prod schedule_poly)

def residual (f : CNF Nat) : CNF Nat := project (SharedPivot.residual f)

theorem residual_exact (f : CNF Nat) : (residual f).Satisfiable ↔ f.Satisfiable :=
  (project_sat _).trans (SharedPivot.residual_exact f)

theorem residual_poly : ComputableInPolyTime residual C C := project_poly.comp SharedPivot.residual_poly

def probe (f : CNF Nat) : Option Bool :=
  (SharedPivot.probe f).orElse (fun _ => TwoTerminal.finishBinary (residual f))

theorem probe_exact {f : CNF Nat} {b : Bool} (seen : probe f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : SharedPivot.probe f with
  | none =>
    have next : TwoTerminal.finishBinary (residual f) = some b := by simpa [probe,old] using seen
    exact (TwoTerminal.finishBinary_sound next).trans (residual_exact f)
  | some q => exact SharedPivot.probe_exact (old.trans (by simpa [probe,old] using seen))

theorem probe_poly : ComputableInPolyTime probe C O := by
  have old := TwoTerminal.finishBinary_poly.comp SharedPivot.residual_poly
  have next := TwoTerminal.finishBinary_poly.comp residual_poly
  apply ((optionIsSome old).ite old next).of_enc_eq
  intro f
  change O (probe f) = O (if (SharedPivot.probe f).isSome then SharedPivot.probe f else
    TwoTerminal.finishBinary (residual f))
  cases h : SharedPivot.probe f <;> simp [probe,h]

def decideSafety (gs : Groups) : Option Bool := SharedPivot.finish ((SharedPivot.pool gs).map probe)

theorem decideSafety_exact {gs : Groups} {b : Bool} (out : decideSafety gs = some b) :
    b = true ↔ Safe gs := by
  unfold decideSafety SharedPivot.finish at out
  split at out
  · rename_i positive
    obtain ⟨f,hf,hit⟩ := List.mem_map.mp (List.contains_iff_mem.mp positive)
    have bad := (SharedPivot.pool_exact gs).mpr ⟨f,hf,(probe_exact hit).mp rfl⟩
    have bit := Option.some.inj out
    simp [← bit,bad]
  · split at out
    · rename_i negative
      have safe : Safe gs := by
        by_contra bad
        obtain ⟨f,hf,model⟩ := (SharedPivot.pool_exact gs).mp bad
        have hit : probe f = some false := beq_iff_eq.mp
          (List.all_eq_true.mp negative _ (List.mem_map_of_mem hf))
        exact Bool.false_ne_true ((probe_exact hit).mpr model)
      have bit := Option.some.inj out
      simp [← bit,safe]
    · contradiction

theorem decideSafety_poly : ComputableInPolyTime decideSafety encGroups O := by
  let Os := encList O
  have positive := contains (id' (encIn := Os)) (const (some true))
  have negative := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false)
    id' (beq (snd Os O) (const (some false)))
  exact (positive.ite (const (some false)) (negative.ite (const (some true)) (const none))).comp
    ((map probe_poly).comp SharedPivot.pool_poly)

theorem challenge_residual_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) :
    (residual (SharedPivot.uniqueQuery f)).Satisfiable ↔ f.Satisfiable :=
  (residual_exact _).trans (SharedPivot.challenge_query_exact width)

theorem P_eq_NP_if_residual_decider {d : CNF Nat → Bool} (cost : ComputableInPolyTime d C B)
    (correct : ∀ f : CNF Nat, (∀ c ∈ f, c.length ≤ 3) →
      (d (residual (SharedPivot.uniqueQuery f)) = true ↔ (residual (SharedPivot.uniqueQuery f)).Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  SharedPivot.P_eq_NP_if_residual_decider (cost.comp project_poly)
    (fun f width => (correct f width).trans (project_sat _)) enc

end CanonicalResidual.PrivatePairBatch
