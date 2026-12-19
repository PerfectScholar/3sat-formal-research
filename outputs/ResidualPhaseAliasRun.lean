import ResidualPhaseAliasNative

/-! Discover pivots from the current residual, using the original alphabet to bound every round. -/
namespace CanonicalResidual.PhaseJoin.Alias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Bucket (names encQuery)

def Sat (net : Network) : Prop := ∃ a : Nat → Bool, eval net a = true

def pick (k : Nat) (net : Network) : Option Nat :=
  (names net).find? fun v => (step k (net,v)).isSome

def next (k : Nat) (net : Network) : Option Network :=
  if (names net).isEmpty then some net else (pick k net).bind fun v => step k (net,v)

def advance (k : Nat) (state : Option Network) : Option Network := state.bind (next k)

def run (k : Nat) (net : Network) : Option Network :=
  (advance k)^[(names net).length] (some net)

def solve (k : Nat) (net : Network) : Option Bool :=
  (run k net).map fun out => eval out (fun _ => false)

theorem step_sat {k : Nat} {net out : Network} {v : Nat} (cut : step k (net,v) = some out) :
    Sat out ↔ Sat net := by
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨bit,model⟩ := (step_exact cut a).mp valid
    exact ⟨_,model⟩
  · rintro ⟨a,model⟩
    refine ⟨a,(step_exact cut a).mpr ⟨a v,?_⟩⟩
    rwa [Function.update_eq_self]

private theorem names_lt {k : Nat} {net out : Network} {v : Nat} (cut : step k (net,v) = some out)
    (active : v ∈ names net) : (names out).length < (names net).length := by
  have incl : (names out).toFinset ⊆ (names net).toFinset := by
    intro w kept
    exact List.mem_toFinset.mpr (step_names cut (List.mem_toFinset.mp kept)).1
  have diff : (names out).toFinset ≠ (names net).toFinset := by
    intro same
    have present : v ∈ (names out).toFinset := same.symm ▸ List.mem_toFinset.mpr active
    exact (step_names cut (List.mem_toFinset.mp present)).2 rfl
  have small := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,diff⟩)
  have unique (f : Network) : (names f).Nodup := List.nodup_dedup _
  rwa [List.toFinset_card_of_nodup (unique out),List.toFinset_card_of_nodup (unique net)] at small

private theorem next_spec {k : Nat} {net out : Network} (found : next k net = some out) :
    (names net = [] ∧ out = net) ∨ ∃ v ∈ names net, step k (net,v) = some out := by
  unfold next at found
  split at found
  · rename_i empty
    exact .inl ⟨List.isEmpty_iff.mp empty,(Option.some.inj found).symm⟩
  · cases h : pick k net with
    | none => simp [h] at found
    | some v => exact .inr ⟨v,List.mem_of_find?_eq_some h,by simpa [h] using found⟩

private abbrev encNames := encList encNat
private abbrev encState := encOption encNetwork

private theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) encNetwork (encOption encNat) :=
  findWithInput Bucket.names_poly (optionIsSome (step_poly k))

private theorem next_poly (k : Nat) : ComputableInPolyTime (next k) encNetwork encState := by
  have hasNone := (listIsEmpty' encNat).comp Bucket.names_poly
  have reducing := optionElimWithInput (body := fun net v => step k (net,v))
    (pick_poly k) (const none) (step_poly k)
  refine (hasNone.ite (optionSome encNetwork) reducing).of_enc_eq ?_
  intro net
  change encState (next k net) = encState (if (names net).isEmpty then some net else
    (pick k net).elim none (fun v => step k (net,v)))
  unfold next
  cases pick k net <;> rfl

private theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) encState encState := by
  refine (optionElimWithInput (body := fun _ => next k) id' (const none)
    ((next_poly k).comp (snd encState encNetwork))).of_enc_eq ?_
  intro state
  cases state <;> rfl

private def Invariant (k : Nat) (seed : Network) (i : Nat) (state : Option Network) : Prop :=
  ∀ net, state = some net → names net ⊆ names seed ∧ (Sat net ↔ Sat seed) ∧
    (names net).length ≤ (names seed).length - i ∧
    (encNetwork net).length ≤ (encNetwork seed).length + i * Bucket.growth k (Bucket.alphabetSize seed)

private theorem preserve {k : Nat} {seed : Network} {i : Nat} {state : Option Network}
    (inv : Invariant k seed i state) : Invariant k seed (i+1) (advance k state) := by
  intro out found
  cases state with
  | none => simp [advance] at found
  | some net =>
    obtain ⟨inc,same,count,size⟩ := inv net rfl
    have cut : next k net = some out := found
    rcases next_spec cut with ⟨empty,rfl⟩ | ⟨v,active,cut⟩
    · refine ⟨inc,same,by simp [empty],size.trans ?_⟩
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _
    · have smaller := names_lt cut active
      have bits := (step_growth cut inc).trans (Nat.add_le_add_right size _)
      exact ⟨fun w hw => inc (step_names cut hw).1, (step_sat cut).trans same,by omega,
        by simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using bits⟩

set_option maxHeartbeats 700000 in
private theorem certified (k : Nat) : ComputableInPolyTime (run k) encNetwork encState ∧
    ∀ net, Invariant k net (names net).length (run k net) := by
  have count := (length_list encNat).comp Bucket.names_poly
  have rounds : PolyBounded (fun net => (encNetwork net).length) (fun net => (names net).length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using count.polyBounded_length
  have size : PolyBounded (fun net => (encNetwork net).length) (fun net => Bucket.growth k (Bucket.alphabetSize net)) := by
    simpa only [Bucket.growth_affine] using ((PolyBounded.const (32 * 2^k * k)).mul
      Bucket.alphabetSize_polyBounded).add (PolyBounded.const (4*2^k*(10*k+1)+5))
  have bound := (PolyBounded.self.add (rounds.mul size)).add (PolyBounded.const 1)
  refine iterate_spec (step := advance k) count (optionSome encNetwork) (advance_poly k)
    (Invariant k) ?_ (fun _ _ _ _ h => preserve h) bound ?_
  · intro seed net found
    obtain rfl := Option.some.inj found
    exact ⟨fun _ h => h,Iff.rfl,by simp,by simp⟩
  · intro seed i state limited inv
    cases state with
    | none => simp
    | some net =>
      have used := (inv net rfl).2.2.2
      change i ≤ (names seed).length at limited
      have n := Nat.mul_le_mul_right (Bucket.growth k (Bucket.alphabetSize seed)) limited
      simp only [encOption_some,List.length_cons]
      omega

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) encNetwork encState := (certified k).1

theorem run_empty {k : Nat} {net out : Network} (found : run k net = some out) :
    names out = [] ∧ (Sat out ↔ Sat net) := by
  obtain ⟨_,same,len,_⟩ := (certified k).2 net out found
  exact ⟨List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by simpa using len)),same⟩

theorem solve_exact {k : Nat} {net : Network} {answer : Bool} (found : solve k net = some answer) :
    answer = true ↔ Sat net := by
  cases h : run k net with
  | none => simp [solve,h] at found
  | some out =>
    have eq : eval out (fun _ => false) = answer := by simpa [solve,h] using found
    obtain ⟨empty,same⟩ := run_empty h
    rw [← eq,← same]
    constructor
    · exact fun yes => ⟨_,yes⟩
    · rintro ⟨a,model⟩
      have agree : eval out (fun _ => false) = eval out a :=
        Bucket.eval_congr (fun v active => by simp [empty] at active)
      exact agree.trans model

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encNetwork (encOption encBool) := by
  have model : ComputableInPolyTime (fun net => eval net (fun _ => false)) encNetwork encBool :=
    (eval_poly.comp' (id'.prod (const ([] : List Nat)))).of_enc_eq (fun _ => rfl)
  have done := optionElimWithInput (body := fun (_ : Network) out => some (eval out (fun _ => false)))
    (run_poly k) (const none) (((optionSome encBool).comp model).comp (snd encNetwork encNetwork))
  exact done.of_enc_eq (fun net => by unfold solve; cases run k net <;> rfl)

def frameOfRow (r : Clause Nat) : Factor := ([r],[[]])

def ofCNF (f : CNF Nat) : Network := f.map frameOfRow

theorem ofCNF_eval (f : CNF Nat) (a : Nat → Bool) :
    eval (ofCNF f) a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  simp [ofCNF,frameOfRow,eval,evalFactor,CNF.eval_cons]

theorem ofCNF_poly : ComputableInPolyTime ofCNF encCNF encNetwork := by
  have frame : ComputableInPolyTime frameOfRow BatchBinary.encRow encFactor :=
    (cons' (id' (encIn := BatchBinary.encRow)) (const ([] : CNF Nat))).prod (const ([[]] : List (CNF Nat)))
  exact map frame

def solveCNF (k : Nat) (f : CNF Nat) : Option Bool := solve k (ofCNF f)

theorem solveCNF_exact {k : Nat} {f : CNF Nat} {answer : Bool} (found : solveCNF k f = some answer) :
    answer = true ↔ ∃ a : Nat → Bool, f.eval a = true :=
  (solve_exact found).trans (exists_congr (ofCNF_eval f))

theorem solveCNF_poly (k : Nat) : ComputableInPolyTime (solveCNF k) encCNF (encOption encBool) :=
  (solve_poly k).comp ofCNF_poly

end CanonicalResidual.PhaseJoin.Alias

#print axioms CanonicalResidual.PhaseJoin.Alias.run_empty
#print axioms CanonicalResidual.PhaseJoin.Alias.solve_exact
#print axioms CanonicalResidual.PhaseJoin.Alias.solve_poly
#print axioms CanonicalResidual.PhaseJoin.Alias.solveCNF_exact
#print axioms CanonicalResidual.PhaseJoin.Alias.solveCNF_poly
