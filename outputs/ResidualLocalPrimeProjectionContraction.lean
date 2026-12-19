import ResidualLocalPrimeProjection

namespace CanonicalResidual.LocalClauseRepair.PrimeProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open BinaryProjection (Allowed WidthThree shape shape_exact replacement_of_exact replaceWith bits)
open HornProjection (Closed AtMostOne horn_weakening options_rows one_sign_closed)
open PhaseJoin.Cofactor.HornBlock.Orientation (checks solve_checks Renamable)

set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
attribute [local irreducible] basis BinaryProjection.shape

def SignStable (models : (Nat → Bool) → Prop) : Prop :=
  ∃ mask : Nat → Bool, Closed true (fun a => models (PolarityChange.assignment mask a))

private theorem literal_inverse (mask : Nat → Bool) (l : Literal Nat) :
    PolarityChange.lit mask (PolarityChange.lit mask l) = l := by
  obtain ⟨v,b⟩ := l
  cases hm : mask v <;> simp [PolarityChange.lit,SignedPropagationSubstitution.signedValue,hm]

private theorem in_renamed_row (mask : Nat → Bool) (r : Clause Nat) (l : Literal Nat) :
    l ∈ PolarityChange.row mask r ↔ PolarityChange.lit mask l ∈ r := by
  constructor
  · intro used
    obtain ⟨p,hp,same⟩ := List.mem_map.mp used
    rw [← same,literal_inverse]
    exact hp
  · intro used
    exact List.mem_map.mpr ⟨PolarityChange.lit mask l,used,literal_inverse mask l⟩

private theorem one_positive (r : Clause Nat) : AtMostOne true r ↔ r.IsHorn := by
  have same : HornProjection.selected true r = r.filter Prod.snd := by
    unfold HornProjection.selected
    exact List.filter_congr (fun ⟨v,b⟩ _ => by cases b <;> rfl)
  simp only [AtMostOne,Clause.IsHorn,same]

theorem prime_renames_to_horn {models : (Nat → Bool) → Prop} {r : Clause Nat} (prime : Prime models r)
    {mask : Nat → Bool} (closed : Closed true (fun a => models (PolarityChange.assignment mask a))) :
    (PolarityChange.row mask r).IsHorn := by
  have keeps : Entails (fun a => models (PolarityChange.assignment mask a)) (PolarityChange.row mask r) := by
    intro a yes
    exact (PolarityChange.row_eval ..).trans (prime.2.1 _ yes)
  obtain ⟨c,listed,implied⟩ := horn_weakening closed keeps
  have shorter := (options_rows listed).1
  have horn := (one_positive c).mp (options_rows listed).2
  have originalSub : PolarityChange.row mask c ⊆ r := by
    intro l hl
    have back := (in_renamed_row mask r _).mp (shorter ((in_renamed_row mask c l).mp hl))
    simpa only [literal_inverse] using back
  have originalProof : Entails models (PolarityChange.row mask c) := by
    intro a okay
    exact (PolarityChange.row_eval ..).trans (implied _
      (by simpa only [PolarityChange.assignment_inverse] using okay))
  have all := prime.2.2 _ originalSub originalProof
  have included : PolarityChange.row mask r ⊆ c := by
    intro l hl
    have used := (in_renamed_row mask c _).mp (all ((in_renamed_row mask r l).mp hl))
    simpa only [literal_inverse] using used
  have unique : (PolarityChange.row mask r).Nodup :=
    prime.1.map (fun _ _ equal => by simpa only [literal_inverse] using congrArg (PolarityChange.lit mask) equal)
  have sub : ((PolarityChange.row mask r).filter Prod.snd) ⊆ c.filter Prod.snd :=
    fun l hl => List.mem_filter.mpr ⟨included (List.mem_filter.mp hl).1,(List.mem_filter.mp hl).2⟩
  exact ((unique.filter _).length_le_of_subset sub).trans horn

def recognizes (q : Job) : Bool := TwoSAT.solve (checks (basis q))

theorem recognizes_exact {q : Job} (three : q.2.length = 3) (short : WidthThree q) :
    recognizes q = true ↔ SignStable (Allowed q) := by
  rw [recognizes,solve_checks]
  constructor
  · rintro ⟨mask,horn⟩
    refine ⟨mask,?_⟩
    have equivalent (a : Nat → Bool) :
        (PolarityChange.formula mask (basis q)).eval a = true ↔ Allowed q (PolarityChange.assignment mask a) := by
      rw [PolarityChange.formula_eval,basis_exact three short]
    have all : ∀ r ∈ PolarityChange.formula mask (basis q), AtMostOne true r :=
      fun r used => (one_positive r).mpr (horn r used)
    intro a b ha hb
    exact (equivalent _).mp (one_sign_closed all _ _ ((equivalent _).mpr ha) ((equivalent _).mpr hb))
  · rintro ⟨mask,closed⟩
    refine ⟨mask,fun r used => ?_⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    exact prime_renames_to_horn (basis_each_prime three short hs) closed

theorem recognizes_orientation {q : Job} (found : recognizes q = true) :
    (PolarityChange.formula (TwoSAT.assignment (checks (basis q))) (basis q)).IsHorn :=
  PhaseJoin.Cofactor.HornBlock.Orientation.oriented_horn (f := basis q) found

def compact (q : Job) : CNF Nat := HornProjection.canonical q (basis q)

theorem compact_exact {q : Job} (three : q.2.length = 3) (short : WidthThree q) (a : Nat → Bool) :
    (compact q).eval a = true ↔ Allowed q a := by
  have lives : ∀ r ∈ basis q, ∀ l ∈ r, l.1 ∈ q.1.vars := fun _ hr _ used => basis_names three hr used
  exact (HornProjection.canonical_of_scope lives a).trans (basis_exact three short a)

def replaced (q : Job) : CNF Nat := replaceWith q (compact q)

def admitReduction (q : Job) (g : CNF Nat) : Option (CNF Nat) :=
  if bits g < bits q.1 then some g else none

def project (q : Job) : Option (CNF Nat) :=
  if shape q then admitReduction q (replaced q) else none

theorem project_exact {q : Job} {g : CNF Nat} (answer : project q = some g) (a : Nat → Bool) :
    bits g < bits q.1 ∧ ((g.eval a = true) ↔
      ∃ b : Nat → Bool, q.1.eval b = true ∧ ∀ v ∉ scope q.2, b v = a v) := by
  by_cases gate : shape q = true
  · have syntactic := (shape_exact q).mp gate
    by_cases smaller : bits (replaced q) < bits q.1
    · have same : replaced q = g := by simpa [project,gate,admitReduction,smaller] using answer
      refine ⟨same ▸ smaller,?_⟩
      rw [← same,replaced]
      exact replacement_of_exact syntactic.1.length_eq (compact_exact syntactic.1.length_eq syntactic.2) a
    · simp [project,gate,admitReduction,smaller] at answer
  · simp [project,gate] at answer

theorem project_sat {q : Job} {g : CNF Nat} (answer : project q = some g) :
    g.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,complete,_⟩ := (project_exact answer a).2.mp model
    exact ⟨b,complete⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(project_exact answer a).2.mpr ⟨a,model,fun _ _ => rfl⟩⟩

def pick (f : CNF Nat) : Option (CNF Nat) := f.findSome? (fun r => project (f,r))

def step (f : CNF Nat) : CNF Nat := (pick f).getD f

def saturate (f : CNF Nat) : CNF Nat := step^[bits f] f

theorem pick_decreases {f g : CNF Nat} (chosen : pick f = some g) : bits g < bits f := by
  obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some chosen
  exact (project_exact hr (fun _ => false)).1

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some g =>
    obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some chosen
    simpa [step,chosen] using project_sat hr

theorem step_bits (f : CNF Nat) : bits (step f) ≤ bits f := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some g => simpa [step,chosen] using Nat.le_of_lt (pick_decreases chosen)

theorem iteration_bits (f : CNF Nat) (n : Nat) : bits (step^[n] f) ≤ bits f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_bits _).trans ih

theorem saturate_exact (f : CNF Nat) : (saturate f).Satisfiable ↔ f.Satisfiable := by
  have invariant (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _).trans ih
  exact invariant _

theorem saturate_fixed (f : CNF Nat) : step (saturate f) = saturate f := by
  have descend (n : Nat) (g : CNF Nat) (fuel : bits g ≤ n) : step (step^[n] g) = step^[n] g := by
    induction n generalizing g with
    | zero =>
      change step g = g
      cases chosen : pick g with
      | none => simp [step,chosen]
      | some h => have shorter := pick_decreases chosen; omega
    | succ n ih =>
      cases chosen : pick g with
      | none =>
        have stop : step g = g := by simp [step,chosen]
        rwa [Function.iterate_fixed stop]
      | some h =>
        have shorter : bits (step g) < bits g := by simpa [step,chosen] using pick_decreases chosen
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact descend (bits f) f le_rfl

end CanonicalResidual.LocalClauseRepair.PrimeProjection
