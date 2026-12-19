import ResidualSemanticSupportPrivateWitnessFusionFamilyDoubledInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2900000
set_option maxRecDepth 23000

theorem block_models (n : Nat) (a : Nat → Bool) :
    (input n).eval a = true ↔ ∀ i < n, template.eval (a ∘ name n i) = true := by
  constructor
  · intro accepted i hi
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    have jLt := List.mem_range.mp hj
    have seen : clause n (40*i+j) ∈ input n := List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have yes := (CNF.eval_eq_true_iff ..).mp accepted _ seen
    rw [clause_at n i j jLt] at yes
    obtain ⟨_,inImage,holds⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inImage
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,holds⟩
  · intro accepted
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    have jLt := List.mem_range.mp hj
    have small : templateRow (j%40) ∈ template := List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have yes := (CNF.eval_eq_true_iff ..).mp (accepted (j/40) (by omega)) _ small
    obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨literal n (j/40) l,List.mem_map_of_mem hl,holds⟩

def coordinate (n v : Nat) : Nat :=
  let raw := v - label (5*n+1) 0
  if raw < 2 then raw else 2+(raw-2)%25

theorem coordinate_name {n i v : Nat} (bound : v < 27) :
    coordinate n (name n i v) = v := by
  have sub : name n i v - label (5*n+1) 0 = address i v := by simp [name,label]
  simp only [coordinate,sub]
  unfold address
  by_cases hub : v < 2
  · simp [hub]
  · simp only [hub,ite_false]
    have high : ¬25*i+v < 2 := by omega
    rw [ite_eq_right high]
    omega

theorem quotient_exact {n : Nat} (positive : 0 < n) : (input n).Satisfiable ↔ template.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a ∘ name n 0,(block_models n a).mp model 0 positive⟩
  · rintro ⟨a,model⟩
    refine ⟨a ∘ coordinate n,(block_models _ _).mpr ?_⟩
    intro i _
    have agree : template.eval ((a ∘ coordinate n) ∘ name n i) = template.eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨r,hr,b,literalHere⟩ := CNF.mem_vars.mp hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      exact congrArg a (coordinate_name (row_name_bound (List.mem_range.mp hj)
        (List.mem_map_of_mem (f := Prod.fst) literalHere)))
    exact agree.trans model

private theorem pattern_address {n offset : Nat} (aligned : (label (5*n+1) 0+offset)%5 = 0)
    (i v : Nat) : pattern offset (name n i v) = pattern 0 v := by
  have eq : (name n i v+offset)%5 = v%5 := by
    unfold name label address at *
    by_cases hub : v < 2 <;> simp only [hub,ite_true,ite_false,Nat.add_zero] at * <;> omega
  simp [pattern,eq]

theorem pattern_on_input (n : Nat) :
    ∃ offset < 5, (input n).eval (pattern offset) = true := by
  let base := label (5*n+1) 0
  let offset := (5-base%5)%5
  have aligned : (base+offset)%5 = 0 := by
    unfold offset
    omega
  have small : offset < 5 := Nat.mod_lt _ (by decide)
  refine ⟨offset,small,(block_models _ _).mpr ?_⟩
  intro i hi
  have same : pattern offset ∘ name n i = pattern 0 := by
    funext v
    exact pattern_address aligned i v
  rw [same]
  exact template_model

def recognizeModel (f : CNF Nat) : Option Bool :=
  if (List.range 5).any (fun offset => f.eval (pattern offset)) then some true else none

theorem recognize_model_sound {f : CNF Nat} {b : Bool} (hit : recognizeModel f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold recognizeModel at hit
  split at hit
  · rename_i found
    obtain ⟨offset,_,accepted⟩ := List.any_eq_true.mp found
    have yes : f.Satisfiable := ⟨pattern offset,accepted⟩
    have bit : b = true := (Option.some.inj hit).symm
    simp [yes,bit]
  · contradiction

theorem recognize_model_input (n : Nat) : recognizeModel (input n) = some true := by
  obtain ⟨offset,small,good⟩ := pattern_on_input n
  rw [recognizeModel,ite_eq_left (List.any_eq_true.mpr ⟨offset,List.mem_range.mpr small,good⟩)]

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev evalInput := encPair encCNF encNat

private theorem pattern_poly : ComputableInPolyTime (fun p : Nat × Nat => pattern p.1 p.2)
    (encPair encNat encNat) encBool := by
  let added := binary_add' (snd encNat encNat) (fst encNat encNat)
  let residue := binary_mod' added (const 5)
  exact bool_or' (beq residue (const 2)) (beq residue (const 0))

private theorem eval_pattern_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.eval (pattern p.2))
    evalInput encBool := by
  let lit := snd (encPair evalInput R) L
  let context := fst (encPair evalInput R) L
  let value := pattern_poly.comp (context.fst'.snd'.prod lit.fst')
  have row : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => p.2.eval (pattern p.1.2))
      (encPair evalInput R) encBool :=
    anyWithInput (test := fun (p : (CNF Nat × Nat) × Clause Nat) (l : Literal Nat) => l.eval (pattern p.1.2))
      (snd evalInput R) (beq value lit.snd')
  exact allWithInput (test := fun (p : CNF Nat × Nat) r => r.eval (pattern p.2)) (fst encCNF encNat) row

theorem recognize_model_poly : ComputableInPolyTime recognizeModel encCNF (encOption encBool) := by
  let scans := anyWithInput (test := fun (f : CNF Nat) offset => f.eval (pattern offset))
    (const (encOut := encList encNat) (List.range 5)) eval_pattern_poly
  exact scans.ite (const (some true)) (const none)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled
