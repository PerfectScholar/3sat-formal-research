import ResidualLiteralSelectorNative

/-! A signed NAE motif yields a literal substitution through an arbitrarily wide boundary. -/
namespace CanonicalResidual.LiteralSelector.NAEMotif

open Cslib.Logic.PL

set_option maxHeartbeats 1450000

abbrev Lit := Literal Nat
abbrev Seed := Lit × Lit × Lit
abbrev Witness := Lit × Seed

def neg (l : Lit) : Lit := (l.1,!l.2)

theorem neg_eval (l : Lit) (a : Nat → Bool) : (neg l).eval a = !(l.eval a) := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [neg,Literal.eval,h]

def nae (a b c : Lit) : CNF Nat := [[a,b,c],[neg a,neg b,neg c]]

def holds (a b c : Bool) : Bool :=
  (a || b || c) && (!a || !b || !c)

theorem nae_eval (p q r : Lit) (a : Nat → Bool) :
    (nae p q r).eval a = holds (p.eval a) (q.eval a) (r.eval a) := by
  simp only [nae,holds,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,CNF.eval_nil,
    Bool.or_false,Bool.and_true,neg_eval]
  simp [Bool.or_assoc]

def motif (w : Witness) : CNF Nat :=
  nae w.1 (neg w.2.1) (neg w.2.2.1) ++
    nae w.1 (neg w.2.1) (neg w.2.2.2) ++
      nae w.2.1 (neg w.2.2.1) (neg w.2.2.2)

theorem motif_eval (w : Witness) (a : Nat → Bool) :
    (motif w).eval a = ((w.1.eval a == w.2.1.eval a) &&
      holds (w.2.1.eval a) (!(w.2.2.1.eval a)) (!(w.2.2.2.eval a))) := by
  simp only [motif,CNF.eval_append,nae_eval,neg_eval]
  cases h0 : w.1.eval a <;> cases h1 : w.2.1.eval a <;>
    cases h2 : w.2.2.1.eval a <;> cases h3 : w.2.2.2.eval a <;> rfl

def sameRow (r s : Clause Nat) : Bool := s.all r.contains && r.all s.contains

theorem sameRow_eval {r s : Clause Nat} (check : sameRow r s = true) (a : Nat → Bool) :
    r.eval a = s.eval a := by
  simp only [sameRow,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at check
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l,hl,h⟩ => ⟨l,check.2 l hl,h⟩,fun ⟨l,hl,h⟩ => ⟨l,check.1 l hl,h⟩⟩

def valid (f : CNF Nat) (w : Witness) : Bool :=
  (w.1.1 != w.2.1.1) && (motif w).all fun s => f.any fun r => sameRow r s

theorem valid_exact {f : CNF Nat} {w : Witness} :
    valid f w = true ↔ w.1.1 ≠ w.2.1.1 ∧
      ∀ s ∈ motif w,∃ r ∈ f,sameRow r s = true := by
  simp [valid,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]

theorem valid_eq {f : CNF Nat} {w : Witness} (checked : valid f w = true)
    {a : Nat → Bool} (sat : f.eval a = true) : w.1.eval a = w.2.1.eval a := by
  have hm : (motif w).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun s hs => by
    obtain ⟨r,hr,equiv⟩ := (valid_exact.mp checked).2 s hs
    exact (sameRow_eval equiv a).symm.trans ((CNF.eval_eq_true_iff ..).mp sat r hr)
  simpa only [motif_eval,Bool.and_eq_true,beq_iff_eq] using
    (show (w.1.eval a == w.2.1.eval a) = true from (Bool.and_eq_true_iff.mp ((motif_eval w a).symm ▸ hm)).1)

theorem valid_names {f : CNF Nat} {w : Witness} (validW : valid f w = true) :
    w.1.1 ∈ f.vars ∧ w.2.1.1 ∈ f.vars := by
  have used (s : Clause Nat) (hs : s ∈ motif w) (l : Lit) (hl : l ∈ s) : l.1 ∈ f.vars := by
    obtain ⟨r,hr,equiv⟩ := (valid_exact.mp validW).2 s hs
    have coverage := List.all_eq_true.mp (Bool.and_eq_true_iff.mp equiv).1 l hl
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,List.contains_iff_mem.mp coverage⟩
  exact ⟨used [w.1,neg w.2.1,neg w.2.2.1] (by simp [motif,nae]) w.1 (by simp),
    used [w.2.1,neg w.2.2.1,neg w.2.2.2] (by simp [motif,nae]) w.2.1 (by simp)⟩

def seeds : Clause Nat → List Seed
  | [a,b,c] => [(a,neg b,neg c),(b,neg c,neg a),(c,neg a,neg b)]
  | _ => []

def proposals (f : CNF Nat) : List Witness :=
  (f.flatMap seeds).flatMap fun s => (alternatives f).map fun a => (a,s)

def pick (f : CNF Nat) : Option Witness := (proposals f).find? (valid f)

theorem pick_valid {f : CNF Nat} {w : Witness} (found : pick f = some w) :
    valid f w = true := List.find?_some found

theorem pick_none {f : CNF Nat} (stable : pick f = none) {w : Witness} (used : w ∈ proposals f) :
    valid f w = false := Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp stable w used)

def replacement (w : Witness) : Lit := guard w.1 w.2.1.2

theorem replacement_eval (w : Witness) (a : Nat → Bool) :
    (replacement w).eval a = (w.1.eval a == w.2.1.2) := by
  rcases w with ⟨⟨u,x⟩,⟨v,y⟩,tail⟩
  cases x <;> cases y <;> cases hu : a u <;> simp [replacement,guard,Literal.eval,hu]

def contract (f : CNF Nat) (w : Witness) : CNF Nat := output (f,w.2.1.1) (replacement w)

theorem contract_projection {f : CNF Nat} {w : Witness} (checked : valid f w = true)
    (a : Nat → Bool) :
    (contract f w).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ w.2.1.1 → b v = a v) ∧ f.eval b = true := by
  rw [contract,output,WidthThreeProjection.clean_eval,substituted_eval]
  constructor
  · intro yes
    exact ⟨_,fun v hv => by simp [Function.update_of_ne hv],yes⟩
  · rintro ⟨b,agree,sat⟩
    have shared := valid_eq checked sat
    have apart := (valid_exact.mp checked).1
    have same : (replacement w).eval a = (replacement w).eval b := by
      simp [replacement,guard,Literal.eval,agree _ apart]
    have restore : (replacement w).eval b = b w.2.1.1 := by
      rw [replacement_eval,shared]
      obtain ⟨v,sign⟩ := w.2.1
      cases sign <;> cases h : b v <;> simp [Literal.eval,h]
    have eq : Function.update a w.2.1.1 ((replacement w).eval a) = b := by
      funext v
      by_cases h : v = w.2.1.1
      · subst v
        simp [same,restore]
      · simp [Function.update_of_ne h,agree v h]
    exact eq.symm ▸ sat

theorem contract_sat {f : CNF Nat} {w : Witness} (checked : valid f w = true) :
    (contract f w).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (contract_projection checked a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(contract_projection checked b).mpr ⟨b,fun _ _ => rfl,hb⟩⟩

theorem contract_scope {f : CNF Nat} {w : Witness} (checked : valid f w = true) :
    ∀ v ∈ (contract f w).vars,v ∈ f.vars ∧ v ≠ w.2.1.1 := by
  intro v seen
  have different : (replacement w).1 ≠ w.2.1.1 := (valid_exact.mp checked).1
  obtain ⟨was,away⟩ := output_name different seen
  exact ⟨was.elim id (fun same => same.symm ▸ (valid_names checked).1),away⟩

theorem contract_width {f : CNF Nat} {w : Witness} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ contract f w,r.length ≤ 3 := output_width width

end CanonicalResidual.LiteralSelector.NAEMotif
