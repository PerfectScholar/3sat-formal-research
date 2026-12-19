import ResidualTwoTerminalControlPeel

/-! Identify the remaining obligations one source clause at a time. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity

def inputName (v : Nat) : Nat := PhaseHardness.reserve (splitVarToNat (.inl (Nat.succ v)))
def splitName (i : Nat) : Nat := PhaseHardness.reserve (splitVarToNat (.inr (i,0)))

private def translated (l : Literal Nat) : Literal Nat := (inputName l.1,l.2)

def activatedBlock (q : Clause Nat × Nat) : CNF Nat :=
  match q.1 with
  | [l,m,n] => [[translated l,(splitName q.2,true)],[(splitName q.2,false),translated m,translated n]]
  | r => [r.relabel inputName]

private def compileBlock (q : Clause Nat × Nat) : CNF Nat :=
  (((Clause.split3 (fun j => Sum.inr (q.2,j)) 0
      (Clause.relabel Sum.inl ((0,false) :: q.1.relabel Nat.succ))).relabel
      splitVarToNat).relabel PhaseHardness.reserve).restrict PhaseHardness.trigger true

private theorem input_away (v : Nat) : inputName v ≠ PhaseHardness.trigger := by
  unfold inputName PhaseHardness.reserve splitVarToNat PhaseHardness.trigger
  simp

private theorem split_away (i : Nat) : splitName i ≠ PhaseHardness.trigger := by
  unfold splitName PhaseHardness.reserve splitVarToNat PhaseHardness.trigger
  simp

private theorem compileBlock_eq (q : Clause Nat × Nat) (wide : q.1.length ≤ 3) :
    compileBlock q = activatedBlock q := by
  obtain ⟨r,i⟩ := q
  cases r with
  | nil => rfl
  | cons l rest =>
    cases rest with
    | nil =>
      change CNF.restrict [[(PhaseHardness.trigger,false),translated l]] PhaseHardness.trigger true =
        [[translated l]]
      simp [CNF.restrict,translated,input_away,fun v => (input_away v).symm]
    | cons m tail => cases tail with
      | nil =>
        change CNF.restrict [[(PhaseHardness.trigger,false),translated l,translated m]]
          PhaseHardness.trigger true = [[translated l,translated m]]
        simp [CNF.restrict,translated,input_away,fun v => (input_away v).symm]
      | cons n more => cases more with
        | nil =>
          change CNF.restrict [[(PhaseHardness.trigger,false),translated l,(splitName i,true)],
            [(splitName i,false),translated m,translated n]] PhaseHardness.trigger true =
              [[translated l,(splitName i,true)],[(splitName i,false),translated m,translated n]]
          simp [CNF.restrict,translated,input_away,split_away,
            fun v => (input_away v).symm,fun j => (split_away j).symm]
        | cons w ws => simp at wide; omega

private theorem restrict_flatMap {A : Type} (xs : List A) (emit : A → CNF Nat) (v : Nat) (b : Bool) :
    CNF.restrict (xs.flatMap emit) v b = xs.flatMap fun x => (emit x).restrict v b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, CNF.restrict,List.filter_append,List.map_append] at ih ⊢
    rw [ih]

theorem activatedBody_blocks (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) :
    activatedBody f = f.zipIdx.flatMap activatedBlock := by
  unfold activatedBody PhaseHardness.body toThreeSAT CNF.to3CNF PhaseHardness.guarded
  simp only [CNF.relabel,List.zipIdx_map,List.flatMap_map,List.map_flatMap,restrict_flatMap]
  apply List.flatMap_congr
  intro q hq
  exact compileBlock_eq q (wide q.1 (List.fst_mem_of_mem_zipIdx hq))

private theorem activatedBlock_count (q : Clause Nat × Nat) :
    (activatedBlock q).length = 1 + if q.1.length = 3 then 1 else 0 := by
  obtain ⟨r,i⟩ := q
  cases r with
  | nil => rfl
  | cons l rest => cases rest with
    | nil => rfl
    | cons m tail => cases tail with
      | nil => rfl
      | cons n more => cases more <;> simp [activatedBlock]

theorem activatedBody_clause_count (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (activatedBody f).length = f.length + (f.filter fun r => r.length == 3).length := by
  have sum (xs : List (Clause Nat × Nat)) :
      (xs.flatMap activatedBlock).length = xs.length + (xs.filter fun q => q.1.length == 3).length := by
    induction xs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons,List.length_append,activatedBlock_count,ih]
      by_cases eq : q.1.length = 3
      · simp [eq,Nat.add_assoc,Nat.add_left_comm]
        omega
      · simp [eq,Nat.add_assoc,Nat.add_left_comm]
  have same : (f.zipIdx.filter fun q => q.1.length == 3).length = (f.filter fun r => r.length == 3).length := by
    have formula : f.filter (fun r => r.length == 3) =
        (f.zipIdx.filter fun q => q.1.length == 3).map Prod.fst := by
      calc
        _ = (f.zipIdx.map Prod.fst).filter (fun r => r.length == 3) := by rw [List.zipIdx_map_fst]
        _ = _ := by rw [List.filter_map]; rfl
    rw [formula,List.length_map]
  rw [activatedBody_blocks f wide,sum,List.length_zipIdx,same]

theorem splitName_injective : Function.Injective splitName := by
  intro i j same
  have coded : splitVarToNat (.inr (i,0)) = splitVarToNat (.inr (j,0)) := Nat.add_right_cancel same
  exact (Prod.mk.inj (Sum.inr.inj (splitVarToNat_injective coded))).1

theorem inputName_ne_split (v i : Nat) : inputName v ≠ splitName i := by
  intro same
  have coded : splitVarToNat (.inl (Nat.succ v)) = splitVarToNat (.inr (i,0)) := Nat.add_right_cancel same
  have collision := splitVarToNat_injective coded
  contradiction

theorem block_can_extend (l m n : Literal Nat) (i : Nat) (a : Nat → Bool) :
    (∃ bit : Bool, (activatedBlock ([l,m,n],i)).eval (Function.update a (splitName i) bit) = true) ↔
      Clause.eval (a ∘ inputName) [l,m,n] = true := by
  have original (p : Literal Nat) (bit : Bool) :
      (translated p).eval (Function.update a (splitName i) bit) = p.eval (a ∘ inputName) := by
    simp [translated,Literal.eval,Function.update_of_ne (inputName_ne_split p.1 i)]
  have atSplit (choice sign : Bool) :
      Literal.eval (Function.update a (splitName i) choice) (splitName i,sign) = (choice == sign) := by
    simp [Literal.eval]
  simp only [activatedBlock,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    original,atSplit,Bool.and_true,Bool.or_false,Bool.exists_bool]
  simp [Bool.or_eq_true]

theorem activatedBody_exact (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool, (∀ v, w (inputName v) = a v) ∧ (activatedBody f).eval w = true) ↔
      f.eval a = true := by
  constructor
  · rintro ⟨w,agrees,model⟩
    let u := Function.update w PhaseHardness.trigger true
    have original : (PhaseHardness.body f).eval u = true := by
      simpa only [activatedBody,CNF.eval_restrict,u] using model
    rw [PhaseHardness.body_eval] at original
    let root := (u ∘ PhaseHardness.code) ∘ Sum.inl
    have guarded : (PhaseHardness.guarded f).eval root = true := CNF.eval_comp_inl_of_eval_to3CNF original
    have live : root 0 = true := by
      change Function.update w PhaseHardness.trigger true PhaseHardness.trigger = true
      simp
    have copied : root ∘ Nat.succ = a := by
      funext v
      change Function.update w PhaseHardness.trigger true (inputName v) = a v
      rw [Function.update_of_ne (input_away v),agrees]
    rcases (PhaseHardness.guarded_eval f root).mp guarded with no | yes
    · simp [live] at no
    · simpa only [copied] using yes
  · intro model
    let root : Nat → Bool := fun
      | 0 => true
      | n+1 => a n
    have guarded : (PhaseHardness.guarded f).eval root = true :=
      (PhaseHardness.guarded_eval f root).mpr (.inr model)
    let τ := (PhaseHardness.guarded f).to3CNFAssignment root
    let w := Function.extend PhaseHardness.code τ (fun _ => false)
    have restore : w ∘ PhaseHardness.code = τ := Function.extend_comp PhaseHardness.code_injective _ _
    have pin : w PhaseHardness.trigger = true := congrFun restore (.inl 0)
    have body : (PhaseHardness.body f).eval w = true := by
      rw [PhaseHardness.body_eval,restore]
      exact CNF.eval_to3CNF_to3CNFAssignment guarded
    exact ⟨w,fun v => congrFun restore (.inl (Nat.succ v)),(CNF.eval_restrict_of_eq pin).trans body⟩

theorem reveal_eval_blocks (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) (σ : Nat → Bool)
    (noEmpty : [] ∉ reveal f) : (reveal f).eval σ = true ↔
      ∀ q ∈ f.zipIdx, (activatedBlock q).eval
        (CNF.applyAssignList (PairedUnits.augment (residual f)).unitTrail σ ∘ sourceName) = true := by
  rw [reveal_eval f σ noEmpty,activatedBody_blocks f wide,CNF.eval_flatMap_eq_true_iff]

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.activatedBody_blocks
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.activatedBody_clause_count
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.block_can_extend
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.activatedBody_exact
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_eval_blocks
