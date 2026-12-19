import ResidualUniformAutarkyAttachment
import ResidualCNFPinHallNative

namespace CanonicalResidual.UniformAutarky

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def read (a : Clause Nat) (v : Nat) : Bool :=
  (a.find? fun l => l.1 == v).elim false Prod.snd

private theorem read_cons (a : Clause Nat) (v w : Nat) (b : Bool) :
    read ((w,b) :: a) v = if w = v then b else read a v := by
  by_cases eq : w = v <;> simp [read,eq]

private theorem read_prefix (a : Clause Nat) (names : List Nat) (v : Nat) (b : Bool) :
    read (names.map (fun w => (w,b)) ++ a) v = if v ∈ names then b else read a v := by
  induction names with
  | nil => simp
  | cons w ns ih =>
    by_cases eq : w = v
    · subst w
      simp [read_cons]
    · simp [read_cons,eq,Ne.symm eq,ih]

def restore (b : Bool) (p : CNF Nat × Clause Nat) : Clause Nat :=
  (greatest p.1 b).map (fun v => (v,b)) ++ p.2

theorem restore_value (b : Bool) (p : CNF Nat × Clause Nat) (v : Nat) :
    read (restore b p) v = if v ∈ greatest p.1 b then b else read p.2 v :=
  read_prefix p.2 (greatest p.1 b) v b

theorem restore_eval (b : Bool) (p : CNF Nat × Clause Nat) :
    p.1.eval (read (restore b p)) = (step p.1 b).eval (read p.2) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro valid
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r keep
    obtain ⟨original,away⟩ := mem_erase.mp keep
    obtain ⟨l,hl,trueLit⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp valid r original)
    have outside : l.1 ∉ greatest p.1 b := fun h => away l hl (List.mem_toFinset.mpr h)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval,restore_value,outside] using trueLit⟩
  · intro valid
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases hit : touches (greatest p.1 b) r = true
    · obtain ⟨l,hl,selected,sign⟩ := greatest_sound p.1 b r hr ((touches_iff ..).mp hit)
      refine ⟨l,hl,?_⟩
      rw [restore_value,ite_eq_left (List.mem_toFinset.mp selected)]
      exact sign
    · have remains : r ∈ step p.1 b := List.mem_filter.mpr ⟨hr,by simpa using hit⟩
      obtain ⟨l,hl,trueLit⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp valid r remains)
      have outside : l.1 ∉ greatest p.1 b := fun h =>
        (mem_erase.mp remains).2 l hl (List.mem_toFinset.mpr h)
      exact ⟨l,hl,by simpa [Literal.eval,restore_value,outside] using trueLit⟩

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool

theorem read_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => read p.1 p.2)
    (encPair R N) B := by
  let P := encPair R N
  have found := findWithInput (test := fun (p : Clause Nat × Nat) (l : Literal Nat) => l.1 == p.2)
    (fst R N) (beq (snd P L).fst' (fst P L).snd')
  exact optionElimWithInput (body := fun (_ : Clause Nat × Nat) l => l.2)
    found (const false) (snd P L).snd'

theorem restore_poly (b : Bool) : ComputableInPolyTime (restore b) (encPair C R) R := by
  have code : ComputableInPolyTime (fun v : Nat => (v,b)) N L := id'.prod (const b)
  exact listAppend' ((map code).comp ((greatest_poly b).comp (fst C R))) (snd C R)

def runPositive (f : CNF Nat) : Option Bool :=
  (CNFPinHall.run (step f true)).orElse (fun _ => CNFPinHall.run f)

theorem runPositive_exact {f : CNF Nat} {b : Bool} (reply : runPositive f = some b) :
    b = true ↔ f.Satisfiable := by
  cases hit : CNFPinHall.run (step f true) with
  | none => exact CNFPinHall.run_exact (by simpa [runPositive,hit] using reply)
  | some v =>
    have actual : CNFPinHall.run (step f true) = some b := by simpa [runPositive,hit] using reply
    exact (CNFPinHall.run_exact actual).trans (step_sat f true)

theorem runPositive_preserves {f : CNF Nat} {b : Bool} (old : CNFPinHall.run f = some b) :
    runPositive f = some b := by
  cases hit : CNFPinHall.run (step f true) with
  | none => simp [runPositive,hit,old]
  | some v =>
    have new : v = true ↔ f.Satisfiable := (CNFPinHall.run_exact hit).trans (step_sat f true)
    have same : v = b := Bool.eq_iff_iff.mpr (new.trans (CNFPinHall.run_exact old).symm)
    simp [runPositive,hit,same]

theorem runPositive_poly : ComputableInPolyTime runPositive C (encOption B) := by
  have h := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (CNFPinHall.run_poly.comp (step_poly true)) CNFPinHall.run_poly
    ((optionSome B).comp (snd C B))
  exact h.of_enc_eq (fun f => by cases hit : CNFPinHall.run (step f true) <;> simp [runPositive,hit])

end CanonicalResidual.UniformAutarky
