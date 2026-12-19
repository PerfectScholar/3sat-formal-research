import ResidualUniformAutarky
import SignedPropagationSubstitution

/-! Coordinatewise sign changes preserve the semantics and incidence of CNFs. -/
namespace CanonicalResidual.PolarityChange

open Cslib.Logic.PL DistinctSupports AutarkyWidth
open SignedPropagationSubstitution (signedValue)

def assignment (mask : Nat → Bool) (a : Nat → Bool) (v : Nat) : Bool :=
  signedValue (a v) (mask v)

def lit (mask : Nat → Bool) (l : Literal Nat) : Literal Nat :=
  (l.1,signedValue l.2 (mask l.1))

def row (mask : Nat → Bool) (r : Clause Nat) : Clause Nat := r.map (lit mask)

def formula (mask : Nat → Bool) (f : CNF Nat) : CNF Nat := f.map (row mask)

theorem assignment_inverse (mask : Nat → Bool) (a : Nat → Bool) :
    assignment mask (assignment mask a) = a := by
  funext v
  cases h : mask v <;> simp [assignment,signedValue,h]

private theorem lit_inverse (mask : Nat → Bool) (l : Literal Nat) :
    lit mask (lit mask l) = l := by
  obtain ⟨v,b⟩ := l
  cases h : mask v <;> simp [lit,signedValue,h]

theorem row_inverse (mask : Nat → Bool) (r : Clause Nat) :
    row mask (row mask r) = r := by
  induction r with
  | nil => rfl
  | cons l rest ih => simpa [row,lit_inverse] using congrArg (l :: ·) ih

theorem formula_inverse (mask : Nat → Bool) (f : CNF Nat) :
    formula mask (formula mask f) = f := by
  unfold formula
  rw [List.map_map,show row mask ∘ row mask = id from funext (row_inverse mask),List.map_id]

theorem support_row (mask : Nat → Bool) (r : Clause Nat) :
    support (row mask r) = support r := by
  simp [support,row,lit,List.map_map,Function.comp_def]

theorem vars_formula (mask : Nat → Bool) (f : CNF Nat) :
    (formula mask f).vars = f.vars := by
  simp [formula,row,lit,CNF.vars,List.map_map,Function.comp_def]

theorem shape_formula {f : CNF Nat} (shape : DistinctThree f) (mask : Nat → Bool) :
    DistinctThree (formula mask f) := by
  constructor
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    refine ⟨by simpa [row] using (shape.1 q hq).1,?_⟩
    rw [support_row]
    exact (shape.1 q hq).2
  · intro r hr q hq same
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    rw [support_row,support_row] at same
    rw [shape.2 a ha b hb same]

private theorem lit_eval (mask : Nat → Bool) (a : Nat → Bool) (l : Literal Nat) :
    Literal.eval a (lit mask l) = Literal.eval (assignment mask a) l := by
  obtain ⟨v,b⟩ := l
  cases h : mask v <;> cases j : a v <;> cases b <;>
    simp [lit,assignment,signedValue,Literal.eval,h,j]

theorem row_eval (mask : Nat → Bool) (a : Nat → Bool) (r : Clause Nat) :
    (row mask r).eval a = r.eval (assignment mask a) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    simp only [row,List.map_cons,Clause.eval_cons,lit_eval]
    rw [show Clause.eval a (List.map (lit mask) r) = Clause.eval (assignment mask a) r from ih]

theorem formula_eval (mask : Nat → Bool) (a : Nat → Bool) (f : CNF Nat) :
    (formula mask f).eval a = f.eval (assignment mask a) := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    simp only [formula,List.map_cons,CNF.eval_cons,row_eval]
    rw [show CNF.eval a (List.map (row mask) f) = CNF.eval (assignment mask a) f from ih]

theorem formula_sat (mask : Nat → Bool) (f : CNF Nat) : (formula mask f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨assignment mask a,(formula_eval ..).symm.trans model⟩
  · rintro ⟨a,model⟩
    exact ⟨assignment mask a,by rw [formula_eval,assignment_inverse]; exact model⟩

theorem pin_eval (mask : Nat → Bool) (f : CNF Nat) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (BinaryLookahead.pin (formula mask f) v b).eval a = true ↔
      (BinaryLookahead.pin f v (signedValue b (mask v))).eval (assignment mask a) = true := by
  rw [BinaryLookahead.pin_eval,BinaryLookahead.pin_eval,formula_eval]
  have value : a v = b ↔ assignment mask a v = signedValue b (mask v) := by
    cases h : mask v <;> cases j : a v <;> cases b <;>
      simp [assignment,signedValue,h,j]
  exact and_congr_left' value

private theorem assignment_majority (mask : Nat → Bool) (a b c : Nat → Bool) :
    assignment mask (fun v => BoundaryStates.majority (a v) (b v) (c v)) =
      fun v => BoundaryStates.majority (assignment mask a v) (assignment mask b v) (assignment mask c v) := by
  funext v
  cases h : mask v <;> cases i : a v <;> cases j : b v <;> cases k : c v <;>
    simp [assignment,signedValue,BoundaryStates.majority,h,i,j,k]

theorem pin_closed_to_original {mask : Nat → Bool} {f : CNF Nat} {v : Nat} {b : Bool}
    (closed : BoundaryStates.MajorityClosed (fun a => (BinaryLookahead.pin (formula mask f) v b).eval a = true)) :
    BoundaryStates.MajorityClosed (fun a => (BinaryLookahead.pin f v (signedValue b (mask v))).eval a = true) := by
  have witness (x : Nat → Bool)
      (h : (BinaryLookahead.pin f v (signedValue b (mask v))).eval x = true) :
      (BinaryLookahead.pin (formula mask f) v b).eval (assignment mask x) = true := by
    apply (pin_eval ..).mpr
    rwa [assignment_inverse]
  intro a b c ha hb hc
  have model := closed _ _ _ (witness a ha) (witness b hb) (witness c hc)
  have image := (pin_eval ..).mp model
  rw [assignment_majority,assignment_inverse,assignment_inverse,assignment_inverse] at image
  exact image

theorem autarky_to_original {mask : Nat → Bool} {f : CNF Nat} {set : Finset Nat} {a : Nat → Bool}
    (safe : Autarky (formula mask f) set a) : Autarky f set (assignment mask a) := by
  intro r hr touched
  obtain ⟨l,hl,used⟩ := touched
  obtain ⟨k,hk,present,hit⟩ := safe (row mask r) (List.mem_map_of_mem hr)
    ⟨lit mask l,List.mem_map_of_mem hl,used⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
  have value : a q.1 = signedValue q.2 (mask q.1) := hit
  refine ⟨q,hq,present,?_⟩
  cases h : mask q.1 <;> cases j : a q.1 <;> cases k : q.2 <;>
    simp [assignment,signedValue,h,j,k] at value ⊢

theorem autarky_to_changed {mask : Nat → Bool} {f : CNF Nat} {set : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f set a) : Autarky (formula mask f) set (assignment mask a) := by
  apply autarky_to_original
  rw [formula_inverse]
  exact safe

theorem common_formula (mask : Nat → Bool) (f : CNF Nat) (v : Nat) :
    CommonPivot.common (formula mask f) v = CommonPivot.common f v := by
  simp [CommonPivot.common,CommonPivot.touches,formula,row,lit,List.all_map,List.any_map,Function.comp_def]
  rfl

theorem find_formula_none (mask : Nat → Bool) (f : CNF Nat) (notFound : CommonPivot.find f = none) :
    CommonPivot.find (formula mask f) = none := by
  cases f with
  | nil => rfl
  | cons r tail =>
    cases h : CommonPivot.find (formula mask (r :: tail)) with
    | none => rfl
    | some lit =>
      have each := CommonPivot.find_sound h
      rw [common_formula] at each
      have found := CommonPivot.find_exists each
      simp [notFound] at found

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem formula_poly {P : Type} {encP : P ↪ List Bool} {mask : P → Nat → Bool}
    (poly : ComputableInPolyTime (fun p : P × Nat => mask p.1 p.2) (encPair encP encNat) encBool) :
    ComputableInPolyTime (fun p : P × CNF Nat => formula (mask p.1) p.2) (encPair encP encCNF) encCNF := by
  let encLit := BatchBinary.encLit
  let encRow := BatchBinary.encRow
  let par := fst encP encLit
  let v := (snd encP encLit).fst'
  let b := (snd encP encLit).snd'
  have replace : ComputableInPolyTime (fun p : P × Literal Nat => lit (mask p.1) p.2)
      (encPair encP encLit) encLit :=
    v.prod ((poly.comp (par.prod v)).ite (bool_not.comp b) b)
  have rowPoly : ComputableInPolyTime (fun p : P × Clause Nat => row (mask p.1) p.2)
      (encPair encP encRow) encRow := mapWith replace (fst encP encRow) (snd encP encRow)
  change ComputableInPolyTime _ (encPair encP (encList encRow)) (encList encRow)
  exact mapWith rowPoly (fst encP (encList encRow)) (snd encP (encList encRow))

end CanonicalResidual.PolarityChange

#print axioms CanonicalResidual.PolarityChange.formula_sat
#print axioms CanonicalResidual.PolarityChange.pin_closed_to_original
