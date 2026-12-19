import ResidualRecursiveSeparatorGuardQuotient

/-! Rule out each phase whose binary background already contradicts two required guards. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Guarded (Query)
open GuardQuotient (table)
open BoundaryStates (Fits)

def pairBlocked (t : CNF Nat) (pins r s : Clause Nat) : Bool :=
  r.all fun x => s.all fun y => BinaryAffine.blocked t (x :: y :: pins)

def phaseBlocked (p : Query × CNF Nat) (pins : Clause Nat) : Bool :=
  BinaryAffine.blocked p.2 pins ||
    p.1.2.1.any (fun r => p.1.2.1.any (fun s => pairBlocked p.2 pins r s))

def refutes (p : Query × CNF Nat) : Bool := (terms p.1.2.2).all (phaseBlocked p)

private theorem name_in_alphabet {q : Query} {r : Clause Nat} (hr : r ∈ Guarded.source q)
    {l : Literal Nat} (hl : l ∈ r) : Unate.flip l ∈ Guarded.alphabet q := by
  obtain ⟨v,b⟩ := l
  exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩))

private theorem phase_names {q : Query} {pins : Clause Nat} (phase : pins ∈ terms q.2.2) :
    ∀ l ∈ pins,Unate.flip l ∈ Guarded.alphabet q :=
  fun _ hl => name_in_alphabet (List.mem_append_right _ (List.mem_append_right _ phase)) hl

private theorem fits_cons (a : Nat → Bool) (l : Literal Nat) (pins : Clause Nat) :
    Fits a (l :: pins) ↔ a l.1 = l.2 ∧ Fits a pins := by
  simp only [Fits,List.forall_mem_cons]

theorem pairBlocked_exact {q : Query} {pins r s : Clause Nat} (thin : Context.Binary q.1)
    (phase : pins ∈ terms q.2.2) (hr : r ∈ q.2.1) (hs : s ∈ q.2.1) :
    pairBlocked (table q) pins r s = true ↔
      ¬ ∃ a,q.1.eval a = true ∧ Fits a pins ∧ r.eval a = true ∧ s.eval a = true := by
  have exactPins {x y : Literal Nat} (hx : x ∈ r) (hy : y ∈ s) :=
    BinaryAffine.summary_blocks_iff thin (pins := x :: y :: pins) (names := Guarded.alphabet q) (by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | rest
      · exact name_in_alphabet (List.mem_append_right _ (List.mem_append_left _ hr)) hx
      · rcases List.mem_cons.mp rest with rfl | inPhase
        · exact name_in_alphabet (List.mem_append_right _ (List.mem_append_left _ hs)) hy
        · exact phase_names phase l inPhase)
  simp only [pairBlocked,List.all_eq_true]
  constructor
  · rintro h ⟨a,base,fit,rYes,sYes⟩
    obtain ⟨x,hx,xx⟩ := (Clause.eval_eq_true_iff ..).mp rYes
    obtain ⟨y,hy,yy⟩ := (Clause.eval_eq_true_iff ..).mp sYes
    exact (exactPins hx hy).mp (h x hx y hy) ⟨a,base,(fits_cons ..).mpr ⟨xx,(fits_cons ..).mpr ⟨yy,fit⟩⟩⟩
  · intro fail x hx y hy
    apply (exactPins hx hy).mpr
    rintro ⟨a,base,fit⟩
    obtain ⟨xx,yy,phaseFits⟩ := (fits_cons ..).mp fit |>.imp id ((fits_cons ..).mp)
    exact fail ⟨a,base,phaseFits,(Clause.eval_eq_true_iff ..).mpr ⟨x,hx,xx⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨y,hy,yy⟩⟩

theorem phaseBlocked_exact {q : Query} {pins : Clause Nat} (thin : Context.Binary q.1)
    (phase : pins ∈ terms q.2.2) :
    phaseBlocked (q,table q) pins = true ↔
      (¬ ∃ a,q.1.eval a = true ∧ Fits a pins) ∨
        ∃ r ∈ q.2.1,∃ s ∈ q.2.1,
          ¬ ∃ a,q.1.eval a = true ∧ Fits a pins ∧ r.eval a = true ∧ s.eval a = true := by
  simp only [phaseBlocked,Bool.or_eq_true_iff,List.any_eq_true]
  refine or_congr (BinaryAffine.summary_blocks_iff thin (phase_names phase)) ?_
  exact exists_congr (fun r => and_congr_right (fun hr =>
    exists_congr (fun s => and_congr_right (fun hs => pairBlocked_exact thin phase hr hs))))

theorem refutes_sound {q : Query} (thin : Context.Binary q.1) (hit : refutes (q,table q) = true) :
    ¬ ∃ a,Guarded.Holds q a := by
  rintro ⟨a,base,guards,pins,phase,fit⟩
  rcases (phaseBlocked_exact thin phase).mp (List.all_eq_true.mp hit pins phase) with denied | ⟨r,hr,s,hs,no⟩
  · exact denied ⟨a,base,fit⟩
  · exact no ⟨a,base,fit,(CNF.eval_eq_true_iff ..).mp guards r hr,(CNF.eval_eq_true_iff ..).mp guards s hs⟩

def decide (k : Nat) (q : Query) : Option Bool :=
  if Context.widthCheck q.1 then
    let p := (q,table q)
    if refutes p then some false else decideQuery k (GuardQuotient.mergeUsing p)
  else none

theorem decide_of_refutes {k : Nat} {q : Query} (thin : Context.Binary q.1)
    (hit : refutes (q,table q) = true) : decide k q = some false := by
  simp only [decide,(Context.widthCheck_exact _).mpr thin,ite_true,hit]

theorem decide_of_clear {k : Nat} {q : Query} (thin : Context.Binary q.1)
    (clear : refutes (q,table q) = false) : decide k q = GuardQuotient.decideMerged k q := by
  simp only [decide,(Context.widthCheck_exact _).mpr thin,ite_true,clear,Bool.false_eq_true,ite_false,
    GuardQuotient.decideMerged,GuardQuotient.merge]

theorem decide_exact {k : Nat} {q : Query} {b : Bool} (out : decide k q = some b) :
    b = true ↔ ∃ a,Guarded.Holds q a := by
  by_cases narrow : Context.widthCheck q.1 = true
  · by_cases hit : refutes (q,table q) = true
    · have eq : false = b := Option.some.inj ((decide_of_refutes
        ((Context.widthCheck_exact _).mp narrow) hit).symm.trans out)
      subst b
      have impossible := refutes_sound ((Context.widthCheck_exact _).mp narrow) hit
      simp [impossible]
    · rw [decide_of_clear ((Context.widthCheck_exact _).mp narrow) (Bool.eq_false_iff.mpr hit)] at out
      exact GuardQuotient.decideMerged_exact out
  · simp [decide,narrow] at out

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := Guarded.encQuery
private abbrev P := encPair G C
private abbrev V := encPair P R
private abbrev A := encPair (encPair C R) (encPair R R)

private theorem pairBlocked_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Clause Nat) × Clause Nat × Clause Nat => pairBlocked p.1.1 p.1.2 p.2.1 p.2.2)
    A encBool := by
  let I := encPair A L
  let p := fst A L
  let x := snd A L
  let a := fst I L
  let y := snd I L
  let pins := cons' (x.comp a) (cons' y a.fst'.fst'.snd')
  have lookup := BinaryAffine.blocked_poly.comp (a.fst'.fst'.fst'.prod pins)
  have inner := allWithInput
    (test := fun (u : ((CNF Nat × Clause Nat) × Clause Nat × Clause Nat) × Literal Nat) y =>
      BinaryAffine.blocked u.1.1.1 (u.2 :: y :: u.1.1.2)) p.snd'.snd' lookup
  exact allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat × Clause Nat) x =>
    p.2.2.all (fun y => BinaryAffine.blocked p.1.1 (x :: y :: p.1.2))) (snd (encPair C R) (encPair R R)).fst' inner

private theorem phaseBlocked_poly : ComputableInPolyTime (fun p : (Query × CNF Nat) × Clause Nat =>
    phaseBlocked p.1 p.2) V encBool := by
  let I := encPair V R
  let base := fst P R
  let p := fst I R
  let q := p.fst'
  let guards := base.fst'.snd'.fst'
  have direct := BinaryAffine.blocked_poly.comp (base.snd'.prod (snd P R))
  have lookup := pairBlocked_poly.comp
    ((q.fst'.snd'.prod q.snd').prod (p.snd'.prod (snd I R)))
  have inner := anyWithInput (test := fun (p : ((Query × CNF Nat) × Clause Nat) × Clause Nat) s =>
    pairBlocked p.1.1.2 p.1.2 p.2 s) (guards.comp (fst V R)) lookup
  have pairs := anyWithInput (test := fun (p : (Query × CNF Nat) × Clause Nat) r =>
    p.1.1.2.1.any (fun s => pairBlocked p.1.2 p.2 r s)) guards inner
  exact bool_or' direct pairs

theorem refutes_poly : ComputableInPolyTime refutes P encBool :=
  allWithInput (test := phaseBlocked) (ComponentFrames.terms_poly.comp (fst G C).snd'.snd') phaseBlocked_poly

theorem decide_poly (k : Nat) : ComputableInPolyTime (decide k) G (encOption encBool) := by
  let tail := refutes_poly.ite (const (some false))
    ((decideQuery_poly k).comp GuardQuotient.mergeUsing_poly)
  have start := (computableInPolyTime_all_length_le 2).comp (fst C (encPair C FourCube.encQuad))
  exact start.ite (tail.comp (id'.prod GuardQuotient.table_poly)) (const none)

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs
