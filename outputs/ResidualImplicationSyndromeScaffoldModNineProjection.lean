import ResidualImplicationSyndromeScaffoldModNine

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection

open Cslib.Logic.PL
open Barrier (Triple)
open ModNineDense (F)
open Differences (Entry)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2100000
set_option maxRecDepth 15500

def bank (f : CNF Nat) : Option (List Entry) :=
  let ts := recover f
  (ModNineDense.Projection.project (compile9 ts)).bind fun q =>
    (ModThreeDense.Signatures.prepare q).map (Differences.entries (columns ts))

def learn (f : CNF Nat) : Option (Clause Nat) := (bank f).map Differences.units

private theorem residue_bit : ∀ b : Bool,ModNineDense.residue (bit b) = fromBool b := by decide +kernel

theorem boolean_projects {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∃ q, ModNineDense.Projection.project (compile9 (recover f)) = some q ∧
      ModThreeDense.Holds q.rows ((columns (recover f)).map (fromBool ∘ a)) := by
  let ts := recover f
  have model9 := (compileModels ts (bit ∘ a)).mpr (recover9_sound model)
  have len : ((columns ts).map (fromBool ∘ a)).length = (compile9 ts).width := List.length_map _
  refine (ModNineDense.Projection.project_exact _ (compileWidth ts) len).mpr ?_
  exact ⟨(columns ts).map (bit ∘ a),[],by simp [List.map_map,Function.comp_def,residue_bit],rfl,model9⟩

theorem learn_none {f : CNF Nat} (hit : learn f = none) : ¬ f.Satisfiable := by
  intro ⟨a,model⟩
  obtain ⟨q,hq,holds⟩ := boolean_projects model
  have ⟨len,width⟩ := ModNineDense.Projection.project_width (compileWidth (recover f)) hq
  have yes : ModThreeDense.decide q = true := (ModThreeDense.decide_exact _).mpr
    ⟨width,_,(List.length_map _).trans len.symm,holds⟩
  simp [learn,bank,hq,ModThreeDense.Signatures.prepare_exact _ width,yes] at hit

theorem entry_value {labels : List Nat} {q : ModThreeDense.Input} (len : q.width = labels.length)
    (width : ModThreeDense.Width q.width q.rows) (a : Nat → Bool)
    (holds : ModThreeDense.Holds q.rows (labels.map (fromBool ∘ a)))
    {e : Entry} (used : e ∈ Differences.entries labels (ModThreeDense.Signatures.trace q.width q.rows)) :
    ModThreeDense.value e.2 (labels.map (fromBool ∘ a)) = fromBool (a e.1) := by
  obtain ⟨⟨v,i⟩,name,rfl⟩ := List.mem_map.mp used
  obtain ⟨hi,actual⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp name)
  change i < labels.length at hi
  change labels[i] = v at actual
  have lenValues : (labels.map (fromBool ∘ a)).length = q.width := (List.length_map _).trans len.symm
  rw [ModThreeDense.Signatures.signature_exact,
    ModThreeDense.Signatures.normal_value width ((Differences.basis_width _ _).trans len.symm) lenValues holds]
  have fits : i < (labels.map (fromBool ∘ a)).length := by simpa using hi
  simpa [List.getElem_map,actual] using Differences.basis_value (labels.map (fromBool ∘ a)) i fits

private theorem bit_difference : ∀ x y : Bool, ∀ d : F,
    d ≠ 0 → fromBool x - fromBool y = d → x = (d == 1) ∧ y = (d == 2) := by decide +kernel

theorem signature_units_sound {labels : List Nat} {q : ModThreeDense.Input}
    (len : q.width = labels.length) (width : ModThreeDense.Width q.width q.rows) (a : Nat → Bool)
    (holds : ModThreeDense.Holds q.rows (labels.map (fromBool ∘ a))) :
    LeafMessages.Pins (Differences.units (Differences.entries labels
      (ModThreeDense.Signatures.trace q.width q.rows))) a := by
  intro l inPins
  obtain ⟨x,hx,loc⟩ := List.mem_flatMap.mp (List.mem_dedup.mp inPins)
  obtain ⟨y,hy,used⟩ := List.mem_flatMap.mp loc
  by_cases accept : (x.2.coeffs == y.2.coeffs && Differences.offset x y != 0) = true
  · have ⟨same,notZero⟩ : x.2.coeffs = y.2.coeffs ∧ Differences.offset x y ≠ 0 := by simpa using accept
    have diff : fromBool (a x.1) - fromBool (a y.1) = Differences.offset x y := by
      rw [← entry_value len width a holds hx,← entry_value len width a holds hy]
      simp only [ModThreeDense.value,same,Differences.offset]
      ring
    have bits := bit_difference _ _ _ notZero diff
    rcases (show l = (x.1,Differences.offset x y == 1) ∨ l = (y.1,Differences.offset x y == 2) by
      simpa [Differences.report,accept] using used) with rfl | rfl
    · exact bits.1
    · exact bits.2
  · simp [Differences.report,accept] at used

theorem learn_sound {f : CNF Nat} {pins : Clause Nat} (hit : learn f = some pins)
    {a : Nat → Bool} (model : f.eval a = true) : LeafMessages.Pins pins a := by
  let ts := recover f
  obtain ⟨q,hq,holds⟩ := boolean_projects model
  have ⟨len,width⟩ := ModNineDense.Projection.project_width (compileWidth ts) hq
  have yes : ModThreeDense.decide q = true := (ModThreeDense.decide_exact _).mpr
    ⟨width,_,(List.length_map _).trans len.symm,holds⟩
  have eq : Differences.units (Differences.entries (columns ts)
      (ModThreeDense.Signatures.trace q.width q.rows)) = pins := by
    simpa [learn,bank,hq,ModThreeDense.Signatures.prepare_exact _ width,yes] using hit
  rw [← eq]
  exact signature_units_sound len width a holds

theorem augment_exact {f : CNF Nat} {pins : Clause Nat} (hit : learn f = some pins) :
    (f ++ ProjectedPins.units pins).Satisfiable ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  rw [CNF.eval_append,Bool.and_eq_true,ProjectedPins.units_exact]
  exact ⟨And.left,fun h => ⟨h,learn_sound hit h⟩⟩

def finish (k cap : Nat) (f : CNF Nat) (pins : Clause Nat) : Option Bool :=
  if Differences.clash pins then some false
  else if pins.isEmpty then Nine.decideCNF k cap f
  else (Nine.decideCNF k cap (f ++ ProjectedPins.units pins)).orElse fun _ => Nine.decideCNF k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (learn f).elim (some false) (finish k cap f)

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (answer : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases learning : learn f with
  | none =>
    have eq : false = b := by simpa [decideCNF,learning] using answer
    subst b
    exact iff_of_false Bool.false_ne_true (learn_none learning)
  | some pins =>
    by_cases dead : Differences.clash pins = true
    · have eq : false = b := by simpa [decideCNF,learning,finish,dead] using answer
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,model⟩ => Differences.clash_sound dead a (learn_sound learning model))
    · by_cases empty : pins.isEmpty = true
      · exact Nine.decideCNF_exact (by simpa [decideCNF,learning,finish,dead,empty] using answer)
      · cases next : Nine.decideCNF k cap (f ++ ProjectedPins.units pins) with
        | none => exact Nine.decideCNF_exact (by simpa [decideCNF,learning,finish,dead,empty,next] using answer)
        | some v =>
          have eq : v = b := by simpa [decideCNF,learning,finish,dead,empty,next] using answer
          subst b
          exact (Nine.decideCNF_exact next).trans (augment_exact learning)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (old : Nine.decideCNF k cap f = some b) :
    decideCNF k cap f = some b := by
  have no (h : ¬ f.Satisfiable) : false = b := by
    cases b
    · rfl
    · exact (h ((Nine.decideCNF_exact old).mp rfl)).elim
  cases learning : learn f with
  | none => simp [decideCNF,learning,no (learn_none learning)]
  | some pins =>
    by_cases dead : Differences.clash pins = true
    · have impossible : ¬ f.Satisfiable :=
        fun ⟨a,model⟩ => Differences.clash_sound dead a (learn_sound learning model)
      simp [decideCNF,learning,finish,dead,no impossible]
    · by_cases empty : pins.isEmpty = true
      · simpa [decideCNF,learning,finish,dead,empty] using old
      · cases next : Nine.decideCNF k cap (f ++ ProjectedPins.units pins) with
        | none => simpa [decideCNF,learning,finish,dead,empty,next] using old
        | some v =>
          have eq : v = b := Bool.eq_iff_iff.mpr (((Nine.decideCNF_exact next).trans
            (augment_exact learning)).trans (Nine.decideCNF_exact old).symm)
          simp [decideCNF,learning,finish,dead,empty,next,eq]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection
