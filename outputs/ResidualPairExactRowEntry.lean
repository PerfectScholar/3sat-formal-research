import ResidualPairExactRowNative

namespace CanonicalResidual.PairExactRow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input outsideRows)

set_option maxHeartbeats 790000

def accept (p : Input) (out : CNF Nat) : Option (CNF Nat) :=
  let result := outsideRows p ++ out
  if out.all (fun r => decide (r.length ≤ 3)) && decide (result.length < p.1.length)
  then some result else none

def tryPair (p : Input) : Option (CNF Nat) := (summarize p).elim none (accept p)

def pick (f : CNF Nat) : Option (Nat × Nat) :=
  (PairUniversalErase.pairs f).find? fun p => (tryPair (f,p)).isSome

def step (f : CNF Nat) : CNF Nat :=
  (pick f).elim f fun p => (tryPair (f,p)).elim f id

theorem tryPair_has_summary {p : Input} {g : CNF Nat} (found : tryPair p = some g) :
    ∃ out, summarize p = some out ∧ g = outsideRows p ++ out ∧
      (∀ r ∈ out,r.length ≤ 3) ∧ g.length < p.1.length := by
  cases summary : summarize p with
  | none => simp [tryPair,summary] at found
  | some out =>
    simp only [tryPair,summary,Option.elim_some,accept] at found
    split at found
    · rename_i approved
      cases found
      have checks := Bool.and_eq_true_iff.mp approved
      exact ⟨out,rfl,rfl,fun r hr => of_decide_eq_true (List.all_eq_true.mp checks.1 r hr),
        of_decide_eq_true checks.2⟩
    · simp at found

theorem tryPair_exact {p : Input} {g : CNF Nat} (found : tryPair p = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨out,good,rfl,_,_⟩ := tryPair_has_summary found
  exact summarize_project good width a

theorem tryPair_sat {p : Input} {g : CNF Nat} (found : tryPair p = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) : g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (tryPair_exact found width a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(tryPair_exact found width a).mpr ⟨a,fun _ _ _ => rfl,model⟩⟩

theorem step_sat (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
    (step f).Satisfiable ↔ f.Satisfiable := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some p =>
    cases applied : tryPair (f,p) with
    | none => simp [step,chosen,applied]
    | some g => simpa only [step,chosen,Option.elim_some,applied,id_eq] using tryPair_sat applied width

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ step f,r.length ≤ 3 := by
  intro r hr
  cases chosen : pick f with
  | none => exact width r (by simpa [step,chosen] using hr)
  | some p =>
    cases applied : tryPair (f,p) with
    | none => exact width r (by simpa [step,chosen,applied] using hr)
    | some g =>
      obtain ⟨out,_,form,well,_⟩ := tryPair_has_summary applied
      have used : r ∈ outsideRows (f,p) ++ out := by simpa [step,chosen,applied,form] using hr
      exact (List.mem_append.mp used).elim (fun old => width r (List.mem_filter.mp old).1) (well r)

theorem step_drops_of_choice {f : CNF Nat} {p : Nat × Nat} (chosen : pick f = some p) :
    (step f).length < f.length := by
  have ready : (tryPair (f,p)).isSome = true :=
    List.find?_some (p := fun q : Nat × Nat => (tryPair (f,q)).isSome) chosen
  cases h : tryPair (f,p) with
  | none => simp [h] at ready
  | some g =>
    obtain ⟨_,_,_,_,short⟩ := tryPair_has_summary h
    simpa only [step,chosen,Option.elim_some,h,id_eq] using short

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev N := encNat
private abbrev P := encPair N N
private abbrev X := PairProjection.encInput
private abbrev E := encPair X C
private abbrev O := encOption C

theorem accept_poly : ComputableInPolyTime (fun q : Input × CNF Nat => accept q.1 q.2) E O := by
  let p := fst X C
  let out := snd X C
  let result := listAppend' (PairProjection.outsideRows_poly.comp p) out
  have small := (computableInPolyTime_all_length_le 3).comp out
  have drops := unary_lt' ((length_list R).comp result) ((length_list R).comp p.fst')
  exact (bool_and' small drops).ite ((optionSome C).comp result) (const none)

attribute [local irreducible] summarize accept in
theorem tryPair_poly : ComputableInPolyTime tryPair X O :=
  optionElimWithInput (body := accept) summarize_poly (const none) accept_poly

theorem pick_poly : ComputableInPolyTime pick C (encOption P) :=
  findWithInput (test := fun f p => (tryPair (f,p)).isSome)
    PairUniversalErase.pairs_poly (optionIsSome tryPair_poly)

attribute [local irreducible] pick tryPair in
theorem step_poly : ComputableInPolyTime step C C := by
  have pass : ComputableInPolyTime (fun p : Input => (tryPair p).elim p.1 id) X C :=
    optionElimWithInput (body := fun (_ : Input) g => g) tryPair_poly (fst C P) (snd X C)
  exact optionElimWithInput (body := fun f p => (tryPair (f,p)).elim f id) pick_poly id' pass

end CanonicalResidual.PairExactRow
