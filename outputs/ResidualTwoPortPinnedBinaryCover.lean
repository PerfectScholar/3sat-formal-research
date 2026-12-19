import ResidualChosenPairTwoPortGuardPeelNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.TwoCut (Pins Bits Query admits)
open TwoTerminal (Names mem_local mem_outside)

set_option maxRecDepth 19500
set_option maxHeartbeats 2500000
attribute [local irreducible] Peel.code

abbrev Prepared := Pins × (Rows × Rows)

def names (p : Pins) : Names := [p.1,p.2]
def inside (q : Query) : Rows := TwoTerminal.outsideRows q.1 (names q.2)
def contact (q : Query) : Rows := TwoTerminal.localRows q.1 (names q.2)

def shortRow (r : Clause') : Rows := if r.length ≤ 2 then [r] else Peel.rowCode r
def short (f : Rows) : Rows := f.flatMap shortRow

def tighten (f : Rows) (p : Pins) (b : Bits) : Rows :=
  (f.restrict p.1 b.1).restrict p.2 b.2

def prepared (q : Query) : Prepared := (q.2,short (inside q),contact q)

def binaryAt (data : Prepared) (b : Bits) : Rows :=
  data.2.1 ++ short (tighten data.2.2 data.1 b)

def tryPhase (data : Prepared) (b : Bits) : Bool := TwoSAT.solve (binaryAt data b)

theorem short_width (f : Rows) : ∀ r ∈ short f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨s,_,row⟩ := List.mem_flatMap.mp hr
  by_cases fit : s.length ≤ 2
  · have hit : r = s := List.mem_singleton.mp (by simpa only [shortRow,ite_eq_left fit] using row)
    exact hit.symm ▸ fit
  · have h : r ∈ Peel.rowCode s := by simpa only [shortRow,ite_eq_right fit] using row
    apply Peel.code_width [s] r
    unfold Peel.code
    exact List.mem_flatMap.mpr ⟨s,List.mem_cons_self,h⟩

theorem short_sound {f : Rows} {a : Nat → Bool} (model : (short f).eval a = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have result : (shortRow r).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun s hs =>
      (CNF.eval_eq_true_iff ..).mp model s (List.mem_flatMap.mpr ⟨r,hr,hs⟩)
  by_cases small : r.length ≤ 2
  · exact (CNF.eval_eq_true_iff ..).mp result r (by simp [shortRow,small])
  · exact (Peel.row_code_models (by simpa only [shortRow,ite_eq_right small] using result)).1

theorem short_of_code {f : Rows} {a : Nat → Bool} (model : (Peel.code f).eval a = true) :
    (short f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,hs,row⟩ := List.mem_flatMap.mp hr
  have ok := Peel.Fixed.code_rows.mp model s hs
  by_cases small : s.length ≤ 2
  · have hit : r = s := List.mem_singleton.mp (by simpa only [shortRow,ite_eq_left small] using row)
    exact hit.symm ▸ (Peel.row_code_models ok).1
  · exact (CNF.eval_eq_true_iff ..).mp ok r (by simpa only [shortRow,ite_eq_right small] using row)

theorem short_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 2) : short f = f := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    have yes := width r List.mem_cons_self
    have old := ih (fun x hx => width x (List.mem_cons_of_mem _ hx))
    change shortRow r ++ short rest = r :: rest
    rw [shortRow,ite_eq_left yes,old]
    rfl

theorem tighten_small {q : Query} (width : ∀ r ∈ q.1,r.length ≤ 3) (b : Bits) :
    ∀ r ∈ tighten (contact q) q.2 b,r.length ≤ 2 := by
  intro r hr
  obtain ⟨s,hs,no₂,eq₂⟩ := CNF.mem_restrict.mp hr
  obtain ⟨t,ht,no₁,eq₁⟩ := CNF.mem_restrict.mp hs
  have len₁ : s.length ≤ t.length := eq₁ ▸ List.length_filter_le ..
  have len₂ : r.length ≤ s.length := eq₂ ▸ List.length_filter_le ..
  obtain ⟨raw,l,lit,seen⟩ := mem_local.mp ht
  have bound := width t raw
  rcases List.mem_pair.mp seen with left | right
  · have drop : s.length < t.length := by
      have same : l = (q.2.1,!b.1) := by
        obtain ⟨v,bit⟩ := l
        change v = q.2.1 at left
        subst v
        cases h : b.1 <;> cases bit <;> simp_all
      rw [← eq₁]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨l,lit,by simp [same]⟩
    omega
  · by_cases lost : l = (q.2.1,!b.1)
    · have drop : s.length < t.length := by
        rw [← eq₁]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨l,lit,by simp [lost]⟩
      omega
    · have lived : l ∈ s := by
        rw [← eq₁]
        exact List.mem_filter.mpr ⟨lit,decide_eq_true_eq.mpr lost⟩
      have same : l = (q.2.2,!b.2) := by
        obtain ⟨v,bit⟩ := l
        change v = q.2.2 at right
        subst v
        cases h : b.2 <;> cases bit <;> simp_all
      have drop : r.length < s.length := by
        rw [← eq₂]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨l,lived,by simp [same]⟩
      omega

private theorem lift_contact {q : Query} {b : Bits} {a : Nat → Bool}
    (model : (tighten (contact q) q.2 b).eval a = true) :
    (contact q).eval (Function.update (Function.update a q.2.2 b.2) q.2.1 b.1) = true := by
  simpa only [tighten,CNF.eval_restrict] using model

private theorem inner_agrees (q : Query) (b : Bits) (a : Nat → Bool) :
    (inside q).eval (Function.update (Function.update a q.2.2 b.2) q.2.1 b.1) =
      (inside q).eval a := by
  apply CNF.eval_congr
  intro v used
  obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp used
  have away := (mem_outside.mp hr).2 (v,bit) lit
  have lo : v ≠ q.2.1 := fun hit => away (List.mem_pair.mpr (.inl hit))
  have hi : v ≠ q.2.2 := fun hit => away (List.mem_pair.mpr (.inr hit))
  rw [Function.update_of_ne lo,Function.update_of_ne hi]

theorem prepared_phase_sat {data : Prepared} (wide : ∀ r ∈ data.2.1,r.length ≤ 2) (b : Bits) :
    tryPhase data b = true ↔ (binaryAt data b).Satisfiable := by
  have width (r : Clause') (hr : r ∈ binaryAt data b) : r.length ≤ 2 :=
    (List.mem_append.mp hr).elim (wide r) (short_width _ r)
  rw [tryPhase,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]

theorem phase_sat (q : Query) (b : Bits) :
    tryPhase (prepared q) b = true ↔ (binaryAt (prepared q) b).Satisfiable :=
  prepared_phase_sat (short_width _) b

theorem try_prepared_sound {q : Query} {b : Bits} {localCode : Rows}
    (ne : q.2.1 ≠ q.2.2) (wide : ∀ r ∈ localCode,r.length ≤ 2)
    (source : ∀ a : Nat → Bool,localCode.eval a = true → (inside q).eval a = true)
    (yes : tryPhase (q.2,localCode,contact q) b = true) : admits q b := by
  obtain ⟨a,model⟩ := (prepared_phase_sat wide b).mp yes
  have both := Bool.and_eq_true_iff.mp (show
    (localCode.eval a && (short (tighten (contact q) q.2 b)).eval a) = true by
      simpa only [binaryAt,CNF.eval_append] using model)
  let out := Function.update (Function.update a q.2.2 b.2) q.2.1 b.1
  refine ⟨out,?_,Function.update_self ..,by simp [out,Function.update_of_ne ne.symm]⟩
  have modelIn : (inside q).eval out = true := (inner_agrees ..).trans (source a both.1)
  have modelOut : (contact q).eval out = true := lift_contact (short_sound both.2)
  exact (PairProjection.eval_filter_split q.1 (TwoTerminal.touches (names q.2)) out).mpr
    ⟨modelOut,modelIn⟩

theorem try_sound {q : Query} {b : Bits} (ne : q.2.1 ≠ q.2.2) (yes : tryPhase (prepared q) b = true) :
    admits q b := try_prepared_sound ne (short_width _) (fun _ => short_sound) yes

theorem try_covers_old {q : Query} {b : Bits} (width : ∀ r ∈ q.1,r.length ≤ 3)
    (old : phaseOK (summarize q) b = true) : tryPhase (prepared q) b = true := by
  obtain ⟨a,model,left,right⟩ := (summarize_exact q b).mp old
  apply (phase_sat q b).mpr
  refine ⟨a,?_⟩
  simp only [binaryAt,prepared,CNF.eval_append,Bool.and_eq_true]
  refine ⟨short_of_code (Peel.Fixed.code_rows.mpr ?_),?_⟩
  · intro r hr
    exact Peel.Fixed.code_rows.mp model r (mem_outside.mp hr).1
  · rw [short_exact (tighten_small width b),tighten,CNF.eval_restrict,CNF.eval_restrict,
      ← left,← right,Function.update_eq_self,Function.update_eq_self]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (Peel.row_code_models (Peel.Fixed.code_rows.mp model r (mem_local.mp hr).1)).1

theorem binary_inside_exact {q : Query} {b : Bits} (ne : q.2.1 ≠ q.2.2)
    (width : ∀ r ∈ q.1,r.length ≤ 3) (inner : ∀ r ∈ inside q,r.length ≤ 2) :
    tryPhase (prepared q) b = true ↔ admits q b := by
  refine ⟨try_sound ne,?_⟩
  rintro ⟨a,model,left,right⟩
  apply (phase_sat q b).mpr
  have both := (PairProjection.eval_filter_split q.1 (TwoTerminal.touches (names q.2)) a).mp model
  refine ⟨a,?_⟩
  rw [binaryAt,prepared,short_exact inner,short_exact (tighten_small width b),CNF.eval_append,
      Bool.and_eq_true,tighten,CNF.eval_restrict,CNF.eval_restrict,
      ← left,← right,Function.update_eq_self,Function.update_eq_self]
  exact ⟨both.2,both.1⟩

#print axioms tighten_small
#print axioms prepared_phase_sat
#print axioms try_prepared_sound
#print axioms try_sound
#print axioms try_covers_old
#print axioms binary_inside_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary
