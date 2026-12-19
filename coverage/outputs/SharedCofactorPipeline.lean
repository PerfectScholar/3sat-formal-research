import SharedCofactorSearch

namespace CanonicalResidual.Coverage.SharedCofactorFold.Pipeline

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport
open ThreeGroupsOneException (Formula)

abbrev O := encOption encBool
abbrev State := Option Bool × Formula
abbrev S := encPair O F

def stage (f : Formula) : State := (ChoiceRelaxation.solve 1 f, f)
def start (f : Formula) : State := stage (ChoiceLearning.prepareThree 1 f)

def advance (s : State) : State :=
  s.1.elim ((Search.run s.2).elim s (fun out => start out.2)) (fun _ => s)

def run (f : Formula) : State := advance^[f.numVars] (start f)

private theorem stage_poly : ComputableInPolyTime stage F S :=
  (ChoiceRelaxation.solve_poly 1).prod id'

private theorem start_poly : ComputableInPolyTime start F S :=
  stage_poly.comp (ChoiceLearning.prepareThree_poly 1)

theorem advance_poly : ComputableInPolyTime advance S S := by
  have fold : ComputableInPolyTime
      (fun s : State => (Search.run s.2).elim s (fun out => start out.2)) S S :=
    optionElimWithInput (body := fun (_ : State) (out : Search.Out) => start out.2)
      (Search.run_poly.comp (snd O F)) id' (start_poly.comp ((snd S Search.EZ).snd'))
  exact optionElimWithInput (body := fun (s : State) (_ : Bool) => s)
    (fst O F) fold (fst S encBool)

private theorem in_guard {x : Nat} {p : Parts} {r : Clause Nat} {l : Literal Nat}
    (used : l ∈ r) (row : r ∈ p.1.2 ++ [p.2.1] ∨ r ∈ p.1.2 ++ [p.2.2]) :
    l.1 ∈ (source x p).vars := by
  rcases row with pos | neg
  · exact CNF.mem_vars.mpr ⟨(x,true)::r,List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := ((x,true)::·)) pos)),l.2,List.mem_cons_of_mem _ used⟩
  · exact CNF.mem_vars.mpr ⟨(x,false)::r,List.mem_append_right _ (List.mem_append_right _
      (List.mem_map_of_mem (f := ((x,false)::·)) neg)),l.2,List.mem_cons_of_mem _ used⟩

private theorem folded_vars (x : Nat) (p : Parts) : (folded p).vars ⊆ (source x p).vars := by
  intro v seen
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp seen
  simp only [folded,List.mem_append,List.mem_singleton] at hr
  rcases hr with (base | shared) | rfl
  · exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ base,b,lit⟩
  · exact in_guard (l := (v,b)) lit (Or.inl (List.mem_append_left _ shared))
  · rcases (List.mem_append.mp (List.mem_dedup.mp lit)) with left | right
    · exact in_guard (l := (v,b)) left (Or.inl (List.mem_append_right _ (by simp)))
    · exact in_guard (l := (v,b)) right (Or.inr (List.mem_append_right _ (by simp)))

theorem fold_vars {f : Formula} {x : Nat} {g : Formula}
    (hit : Search.run f = some (x,g)) : g.vars ⊆ f.vars := by
  cases chosen : Search.pick f with
  | none => simp [Search.run, chosen] at hit
  | some v =>
    have eq : (v, folded (Search.recovered (f,v))) = (x,g) := by
      simpa [Search.run, chosen] using hit
    rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
    have accepts : Search.admissible f v = true := List.find?_some chosen
    have shape : f = source v (Search.recovered (f,v)) :=
      ((passes_exact (Search.proposal (f,v))).mp accepts).1
    intro y member
    rw [shape]
    exact folded_vars v (Search.recovered (f,v)) member

private theorem fold_sat {f : Formula} {x : Nat} {g : Formula}
    (hit : Search.run f = some (x,g)) : g.Satisfiable ↔ f.Satisfiable := by
  have project := (Search.joint hit).1
  constructor
  · rintro ⟨a, yes⟩
    obtain ⟨w, _, hw⟩ := (project a).mp yes
    exact ⟨w, hw⟩
  · rintro ⟨w, yes⟩
    exact ⟨w, (project w).mpr ⟨w, fun _ _ => rfl, yes⟩⟩

structure Valid (orig : Formula) (s : State) : Prop where
  names : s.2.vars ⊆ orig.vars
  fixed : ChoiceLearning.Fixed 1 s.2
  exactSat : s.2.Satisfiable ↔ orig ∈ ThreeSAT
  correct : ∀ b, s.1 = some b → (b = true ↔ orig ∈ ThreeSAT)

theorem start_valid (f : Formula) : Valid f (start f) := by
  refine ⟨BoundaryPeel.normalized_names f, ChoiceLearning.prepareThree_fixed 1 f,
    ChoiceLearning.prepareThree_exact 1 f, ?_⟩
  intro b hit
  exact (ChoiceRelaxation.solve_sound hit).trans (ChoiceLearning.prepareThree_exact 1 f)

theorem advance_valid {f : Formula} {s : State} (valid : Valid f s) : Valid f (advance s) := by
  cases answer : s.1 with
  | some b => simpa [advance, answer] using valid
  | none =>
    cases fold : Search.run s.2 with
    | none => simpa [advance, answer, fold] using valid
    | some out =>
      rcases out with ⟨x,g⟩
      have next := start_valid g
      have reduced : g ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
        (and_iff_right (Search.joint fold).2.2.2).trans ((fold_sat fold).trans valid.exactSat)
      have preserved : Valid f (start g) :=
        ⟨fun _ hv => valid.names (fold_vars fold (next.names hv)), next.fixed,
          next.exactSat.trans reduced, fun b hit => (next.correct b hit).trans reduced⟩
      simpa [advance, answer, fold] using preserved

theorem valid_at (f : Formula) (n : Nat) : Valid f (advance^[n] (start f)) := by
  induction n with
  | zero => exact start_valid f
  | succ n ih => rw [Function.iterate_succ_apply']; exact advance_valid ih

theorem fresh_fold_decreases {s : State} {x : Nat} {g : Formula}
    (answer : s.1 = none) (fold : Search.run s.2 = some (x,g)) :
    (advance s).2.numVars < s.2.numVars := by
  have h := (SignedSaturation.vars_bound (BoundaryPeel.normalized_names g)).trans_lt
    (Search.joint fold).2.1
  simpa [advance, answer, fold, start, stage] using h

private theorem changed_decreases {s : State} (moving : advance s ≠ s) :
    (advance s).2.numVars < s.2.numVars := by
  cases answer : s.1 with
  | some b => simp [advance, answer] at moving
  | none =>
    cases fold : Search.run s.2 with
    | none => simp [advance, answer, fold] at moving
    | some out =>
      rcases out with ⟨x,g⟩
      exact fresh_fold_decreases answer fold

private theorem changed_prefix (f : Formula) (n : Nat)
    (moving : advance (advance^[n] (start f)) ≠ advance^[n] (start f)) :
    (advance^[n] (start f)).2.numVars + n ≤ (start f).2.numVars := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before : advance (advance^[n] (start f)) ≠ advance^[n] (start f) := by
      intro same
      have next : advance^[n+1] (start f) = advance^[n] (start f) := by
        rw [Function.iterate_succ_apply', same]
      exact moving (by rw [next]; exact same)
    have bound := ih before
    have drop := changed_decreases before
    rw [Function.iterate_succ_apply']
    omega

theorem run_fixed (f : Formula) : advance (run f) = run f := by
  by_contra moving
  have drop := changed_decreases moving
  have bound := changed_prefix f f.numVars moving
  have starting := SignedSaturation.vars_bound (start_valid f).names
  unfold run at drop
  omega

theorem sound {f : Formula} {b : Bool} (hit : (run f).1 = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (valid_at f f.numVars).correct b hit

private def clauseBudget (n : Nat) : Nat := 1 + 2*n * (1 + 2*n * (1 + 2*n))
private def storage (f : Formula) : Nat :=
  (12*(F f).length+7) * clauseBudget (F f).length + 5

private theorem clause_count {f g : Formula} (sub : g.vars ⊆ f.vars)
    (fixed : ChoiceLearning.Fixed 1 g) : g.length ≤ clauseBudget (F f).length := by
  let alphabet := ConsequenceClosure.signedNames f.distinctVars
  let pool := ConsequenceClosure.shortWords alphabet 3
  have contained : g.toFinset ⊆ pool.toFinset := by
    intro r hr
    have present := List.mem_toFinset.mp hr
    apply List.mem_toFinset.mpr
    apply ConsequenceClosure.row_offered (fixed.1 r present)
    intro l hl
    exact CNF.mem_distinctVars.mpr (sub (CNF.mem_vars.mpr ⟨r,present,l.2,hl⟩))
  have alphabet_bound : alphabet.length ≤ 2 * (F f).length := by
    have n : f.numVars ≤ (F f).length :=
      (CNF.numVars_le_length_vars _).trans (SAT.length_vars_le f)
    simp [alphabet, ConsequenceClosure.signedNames, List.length_flatMap, List.map_const',
      CNF.length_distinctVars]
    omega
  have count := (Finset.card_le_card contained).trans (List.toFinset_card_le pool)
  rw [List.toFinset_card_of_nodup fixed.2.1] at count
  refine count.trans ?_
  change (ConsequenceClosure.shortWords alphabet 3).length ≤ clauseBudget (F f).length
  rw [show (3 : Nat) = 2+1 from rfl, ConsequenceClosure.length_shortWords_succ,
    ConsequenceClosure.length_shortWords_succ, ConsequenceClosure.length_shortWords_succ]
  simp only [ConsequenceClosure.shortWords, List.length_singleton, Nat.mul_one, clauseBudget]
  gcongr

private theorem state_bits {f : Formula} {s : State} (valid : Valid f s) :
    (S s).length ≤ storage f := by
  have count := clause_count valid.names valid.fixed
  have literals := (CNF.length_vars_le_mul_length valid.fixed.1).trans (Nat.mul_le_mul_left 3 count)
  have data : (F s.2).length ≤ (12*(F f).length+7)*clauseBudget (F f).length := by
    calc
      (F s.2).length ≤ (4*(F f).length+2)*s.2.vars.length+s.2.length :=
        HornPair.formula_encoding_from_names valid.names
      _ ≤ (4*(F f).length+2)*(3*clauseBudget (F f).length)+clauseBudget (F f).length :=
        Nat.add_le_add (Nat.mul_le_mul_left _ literals) count
      _ = _ := by ring
  have optionSize : (O s.1).length ≤ 2 := by cases s.1 <;> simp [O]
  unfold storage
  rw [length_encPair]
  omega

private theorem storage_poly : PolyBounded (fun f : Formula => (F f).length) storage := by
  have n : PolyBounded (fun f : Formula => (F f).length) (fun f => (F f).length) :=
    PolyBounded.self
  have twice := (PolyBounded.const 2).mul n
  have clauses := (PolyBounded.const 1).add (twice.mul
    ((PolyBounded.const 1).add (twice.mul ((PolyBounded.const 1).add twice))))
  exact ((((PolyBounded.const 12).mul n).add (.const 7)).mul clauses).add (.const 5)

theorem run_poly : ComputableInPolyTime run F S :=
  ComputableInPolyTime.iterate SignedSaturation.count_poly start_poly advance_poly storage_poly
    (fun f n _ => state_bits (valid_at f n))

end CanonicalResidual.Coverage.SharedCofactorFold.Pipeline

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.Pipeline.sound
#print axioms CanonicalResidual.Coverage.SharedCofactorFold.Pipeline.run_poly
