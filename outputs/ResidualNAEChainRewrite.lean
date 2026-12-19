import ResidualNAEChainExecutable
import ResidualNAEGridExecutable

/-! Discover ordered chain intervals and replace only reconstructed, isolated blocks. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL
open AuxiliaryProjection (Feasible ExtendsOff)
open Executable (fallback)

abbrev Candidate := Nat × Nat
abbrev Trial := CNF Nat × Candidate

def pairs (d : Nat) : Nat := d*d-2
def span (d : Nat) : Nat := 2*pairs d
def helpersCount (d : Nat) : Nat := d*d-3

def fragment (p : Trial) : CNF Nat := (p.1.drop p.2.1).take (span p.2.2)
def frame (p : Trial) : CNF Nat := p.1.take p.2.1 ++ p.1.drop (p.2.1 + span p.2.2)

def positiveRow (g : CNF Nat) (i : Nat) : Clause Nat := g.getD (2*i) []

def recover (g : CNF Nat) (d : Nat) : Clause Nat :=
  (positiveRow g 0).getD 0 fallback ::
    ((List.range (pairs d)).map (fun i => (positiveRow g i).getD 1 fallback) ++
      [(positiveRow g (pairs d-1)).getD 2 fallback])

def boundary (p : Trial) : Clause Nat := recover (fragment p) p.2.2
def oldBase (p : Trial) : Nat := ((positiveRow (fragment p) 0).getD 2 fallback).1
def newBase (f : CNF Nat) : Nat := f.vars.sum + 1

def gridInput (p : Trial) : NAEGrid.Executable.Input := (boundary p,newBase p.1,p.2.2)

def below (r : Clause Nat) (base : Nat) : Bool := r.all fun l => decide (l.1 < base)

def isolated (p : Trial) : Bool := (frame p).vars.all fun v =>
  decide (v < oldBase p ∨ oldBase p + helpersCount p.2.2 ≤ v)

def staysBelow (p : Trial) : Bool := (frame p).vars.all fun v => decide (v < newBase p.1)

def checks (p : Trial) : Bool := decide (14 ≤ p.2.2) &&
  (fragment p == Executable.print (boundary p,oldBase p)) &&
  below (boundary p) (oldBase p) && below (boundary p) (newBase p.1) && isolated p && staysBelow p

def valid (p : Trial) : Bool := if p.2.1+span p.2.2 ≤ p.1.length then checks p else false

theorem valid_parts {p : Trial} (yes : valid p = true) : 14 ≤ p.2.2 ∧
    (fragment p = Executable.print (boundary p,oldBase p)) ∧
    below (boundary p) (oldBase p) = true ∧ below (boundary p) (newBase p.1) = true ∧
    isolated p = true ∧ staysBelow p = true := by
  unfold valid at yes
  split at yes
  · simpa only [checks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using yes
  · contradiction

def output (p : Trial) : CNF Nat := frame p ++ NAEGrid.Executable.formula (gridInput p)

def candidates (f : CNF Nat) : List Candidate :=
  (List.range f.length).flatMap fun pos => (List.range (f.length+1)).map (pos,·)

def locate (f : CNF Nat) : Option Candidate := (candidates f).find? fun c => valid (f,c)

def rewrite (f : CNF Nat) : CNF Nat := (locate f).elim f (fun c => output (f,c))

theorem recover_length (g : CNF Nat) (d : Nat) (large : 14 ≤ d) : (recover g d).length = d^2 := by
  have count : 2*d ≤ d*d := Nat.mul_le_mul_right _ (by omega)
  simp only [recover,pairs,List.length_cons,List.length_append,List.length_map,List.length_range,List.length_nil,pow_two]
  omega

theorem apart_old (p : Trial) (yes : isolated p = true) :
    ∀ v ∈ (frame p).vars, v ∉ helpers (oldBase p) (helpersCount p.2.2) := by
  intro v hv inside
  rcases (of_decide_eq_true (List.all_eq_true.mp yes v hv)) with less | more
  · exact (Nat.not_lt_of_ge (mem_helpers.mp inside).1) less
  · exact (Nat.not_lt_of_ge more) (mem_helpers.mp inside).2

private theorem apart_new (p : Trial) (yes : staysBelow p = true) :
    ∀ v ∈ (frame p).vars, v ∉ helpers (newBase p.1) (8*p.2.2+4) := by
  intro v hv inside
  exact (Nat.not_lt_of_ge (mem_helpers.mp inside).1) (of_decide_eq_true (List.all_eq_true.mp yes v hv))

theorem split_rows (p : Trial) :
    p.1.take p.2.1 ++ (fragment p ++ p.1.drop (p.2.1+span p.2.2)) = p.1 := by
  have tail : fragment p ++ p.1.drop (p.2.1+span p.2.2) = p.1.drop p.2.1 := by
    simp [fragment]
  rw [tail,List.take_append_drop]

private theorem frame_eval (p : Trial) (a : Nat → Bool) :
    p.1.eval a = CNF.eval a (frame p ++ fragment p) := by
  calc
    _ = CNF.eval a (p.1.take p.2.1 ++ (fragment p ++ p.1.drop (p.2.1+span p.2.2))) :=
      congrArg (CNF.eval a) (split_rows p).symm
    _ = _ := by simp only [frame,CNF.eval_append]; ac_rfl

theorem frame_length (p : Trial) : p.1.length = (frame p).length + (fragment p).length := by
  have len := congrArg List.length (split_rows p)
  simp only [frame,List.length_append] at len ⊢
  omega

private theorem prev_exact (p : Trial) (large : 14 ≤ p.2.2)
    (rebuild : fragment p = Executable.print (boundary p,oldBase p))
    (fresh : ∀ l ∈ boundary p, l.1 < oldBase p) (a : Nat → Bool) :
    Feasible (helpers (oldBase p) (helpersCount p.2.2)) (encode (fragment p)) a ↔ mixed (values (boundary p) a) := by
  have sz := recover_length (fragment p) p.2.2 large
  have low : 2*p.2.2 ≤ p.2.2*p.2.2 := Nat.mul_le_mul_right _ (by omega)
  have size : (boundary p).length = helpersCount p.2.2+3 := by
    change (recover (fragment p) p.2.2).length = helpersCount p.2.2+3
    simp only [sz,helpersCount,pow_two]
    omega
  rw [rebuild,Executable.print_eq _ _ _ size]
  exact exact_projection _ _ _ size fresh a

private theorem frame_semantics (a : Nat → Bool) (g rest : CNF Nat) (aux : Finset Nat)
    (apart : ∀ v ∈ rest.vars, v ∉ aux) :
    Feasible aux (encode (rest ++ g)) a ↔ Feasible aux (encode g) a ∧ rest.eval a = true := by
  have same (b : Nat → Bool) (agrees : ExtendsOff aux a b) : rest.eval b = true ↔ rest.eval a = true := by
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    refine exists_congr fun l => and_congr_right fun used => ?_
    have active : l.1 ∈ rest.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by cases l; exact used⟩
    rw [agrees _ (apart _ active)]
  simp only [Feasible,holds_encode,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨b,ext,restYes,good⟩
    exact ⟨⟨b,ext,good⟩,(same b ext).mp restYes⟩
  · rintro ⟨⟨b,ext,good⟩,restYes⟩
    exact ⟨b,ext,(same b ext).mpr restYes,good⟩

private theorem exists_feasible (g : CNF Nat) (aux : Finset Nat) :
    g.Satisfiable ↔ ∃ a, Feasible aux (encode g) a := by
  simp only [CNF.Satisfiable,Feasible,holds_encode]
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a,a,fun _ _ => rfl,model⟩
  · rintro ⟨_,a,_,model⟩
    exact ⟨a,model⟩

theorem valid_output {p : Trial} (yes : valid p = true) : (output p).Satisfiable ↔ p.1.Satisfiable := by
  obtain ⟨large,rebuild,old,new,away,clean⟩ := valid_parts yes
  have fresh (r : Clause Nat) (b : Nat) (ok : below r b = true) : ∀ l ∈ r, l.1 < b :=
    fun l hl => of_decide_eq_true (List.all_eq_true.mp ok l hl)
  have size : (boundary p).length = p.2.2^2 := recover_length _ _ large
  have eq (a : Nat → Bool) : Feasible (helpers (newBase p.1) (8*p.2.2+4)) (encode (output p)) a ↔
      Feasible (helpers (oldBase p) (helpersCount p.2.2)) (encode (frame p ++ fragment p)) a := by
    rw [output,frame_semantics _ _ _ _ (apart_new p clean),frame_semantics _ _ _ _ (apart_old p away)]
    exact and_congr ((NAEGrid.Executable.formula_exact size (fresh _ _ new) a).trans
      (prev_exact p large rebuild (fresh _ _ old) a).symm) Iff.rfl
  apply (exists_feasible _ _).trans
  apply (exists_congr eq).trans
  apply (exists_feasible _ _).symm.trans
  exact exists_congr fun a => Iff.of_eq (congrArg (· = true) (frame_eval p a).symm)

theorem rewrite_sat (f : CNF Nat) : (rewrite f).Satisfiable ↔ f.Satisfiable := by
  cases selected : locate f with
  | none => simp only [rewrite,selected,Option.elim_none]
  | some c =>
    have yes : valid (f,c) = true := List.find?_some (p := fun x : Candidate => valid (f,x)) selected
    simpa only [rewrite,selected,Option.elim_some] using valid_output yes

theorem rewrite_row_cases {f : CNF Nat} {r : Clause Nat} (listed : r ∈ rewrite f) :
    r ∈ f ∨ r.length ≤ 3 := by
  cases selected : locate f with
  | none => exact Or.inl (by simpa only [rewrite,selected,Option.elim_none] using listed)
  | some c =>
    have found : r ∈ frame (f,c) ++ NAEGrid.Executable.formula (gridInput (f,c)) := by
      simpa only [rewrite,selected,Option.elim_some,output] using listed
    rcases List.mem_append.mp found with before | added
    · apply Or.inl
      have inherited := List.mem_append.mp before
      have same : f.take c.1 ++ (fragment (f,c) ++ f.drop (c.1+span c.2)) = f := split_rows (f,c)
      rw [← same]
      exact inherited.elim (fun prior => List.mem_append.mpr (Or.inl prior))
        (fun later => List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr later))))
    · exact Or.inr (NAEGrid.Executable.width _ _ added)

theorem rewrite_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ rewrite f, r.length ≤ 3 := fun r listed => (rewrite_row_cases listed).elim (width r) id

theorem positions_count (f : CNF Nat) : (candidates f).length = f.length*(f.length+1) := by
  have count (xs : List Nat) : (xs.flatMap fun pos => (List.range (f.length+1)).map (pos,·)).length =
      xs.length*(f.length+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  simpa only [candidates,List.length_range] using count (List.range f.length)

theorem accepted_listed {f : CNF Nat} {c : Candidate} (yes : valid (f,c) = true) : c ∈ candidates f := by
  have fits : c.1+span c.2 ≤ f.length := by
    by_contra missing
    simp [valid,missing] at yes
  have large : 14 ≤ c.2 := (valid_parts yes).1
  have count : 14*c.2 ≤ c.2*c.2 := Nat.mul_le_mul_right _ large
  have pos : c.1 < f.length := by simp only [span,pairs] at fits; omega
  have dim : c.2 < f.length+1 := by simp only [span,pairs] at fits; omega
  exact List.mem_flatMap.mpr ⟨c.1,List.mem_range.mpr pos,List.mem_map.mpr ⟨c.2,List.mem_range.mpr dim,rfl⟩⟩

theorem locate_of_valid {f : CNF Nat} {c : Candidate} (yes : valid (f,c) = true) : (locate f).isSome = true := by
  cases answer : locate f with
  | some c => rfl
  | none =>
    have all := List.find?_eq_none.mp (show (candidates f).find? (fun p => valid (f,p)) = none from answer)
    have missing := all c (accepted_listed yes)
    rw [yes] at missing
    contradiction

theorem accepted_cost {p : Trial} (yes : valid p = true) :
    (output p).length = p.1.length+4*p.2.2+12 ∧
    8*p.2.2+4 + (NAEGrid.Executable.formula (gridInput p)).length <
      helpersCount p.2.2 + (fragment p).length := by
  obtain ⟨large,rebuilt,_,_,_,_⟩ := valid_parts yes
  have more : 14*p.2.2 ≤ p.2.2*p.2.2 := Nat.mul_le_mul_right _ large
  have size : (boundary p).length = helpersCount p.2.2+3 := by
    change (recover (fragment p) p.2.2).length = helpersCount p.2.2+3
    rw [recover_length _ _ large,pow_two,helpersCount]
    omega
  have old := congrArg List.length (rebuilt.trans (Executable.print_eq _ _ _ size))
  rw [(NAEChain.shape _ _ _ size).1] at old
  have new := NAEGrid.Executable.clause_count (gridInput p)
  have full := frame_length p
  change (NAEGrid.Executable.formula (gridInput p)).length = 2*p.2.2^2+4*p.2.2+8 at new
  rw [pow_two] at new
  simp only [output,List.length_append,helpersCount] at old ⊢
  omega

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.rewrite_sat
#print axioms CanonicalResidual.NAEChain.Rewrite.rewrite_width
#print axioms CanonicalResidual.NAEChain.Rewrite.locate_of_valid
#print axioms CanonicalResidual.NAEChain.Rewrite.accepted_cost
