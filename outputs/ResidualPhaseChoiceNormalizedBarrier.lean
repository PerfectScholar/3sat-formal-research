import ResidualPhaseChoiceExistenceBarrierProjection
import SupportBlindNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier

open Cslib.Logic.PL
open ExistenceBarrier (binary pivot shift extend)
open SupportBlindReduction (native nativeSource native_exact native_shape distinct_relabel)
open BinaryAffine (Lit)

def coupled (f : CNF Nat) : CNF Nat := AffinePeriodHardness.query f ++ [[(0,false),(1,true)]]

theorem coupled_width (f : CNF Nat) : ∀ r ∈ coupled f, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact AffinePeriodHardness.query_width f r old
  · obtain rfl := List.mem_singleton.mp new
    decide

private theorem coupled_eval (f : CNF Nat) (a : Nat → Bool) :
    (coupled f).eval a = true ↔ (AffinePeriodHardness.query f).eval a = true ∧
      (a 0 = false ∨ a 1 = true) := by
  simp [coupled,CNF.eval_append,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem coupled_lift {f : CNF Nat} {a : Nat → Bool} (model : (AffinePeriodHardness.query f).eval a = true) :
    ∃ b : Nat → Bool, (coupled f).eval b = true ∧ b 0 = a 1 ∧ b 1 = a 1 := by
  let b (n : Nat) := if n = 0 then a 1 else a n
  have g0 : b 0 = a 1 := rfl
  have g1 : b 1 = a 1 := rfl
  have composition : b ∘ Nat.succ = a ∘ Nat.succ := by
    funext n
    simp [b]
  have same : (AffinePeriodHardness.core f).eval b = (AffinePeriodHardness.core f).eval a := by
    simp only [AffinePeriodHardness.core,CNF.eval_relabel,composition]
  have old : (AffinePeriodHardness.core f).eval a = true := by
    have bits := Bool.and_eq_true_iff.mp (show
      ((AffinePeriodHardness.core f).eval a && CNF.eval a [[(1,false),(0,true)]]) = true by
      simpa only [AffinePeriodHardness.query,CNF.eval_append] using model)
    exact bits.1
  have row : a 1 = false ∨ a 1 = true := by cases a 1 <;> simp
  have guarded : (AffinePeriodHardness.query f).eval b = true := by
    simp [AffinePeriodHardness.query,CNF.eval_append,same,old,Clause.eval_cons,Clause.eval_nil,Literal.eval,g0,g1]
  exact ⟨b,(coupled_eval f b).mpr ⟨guarded,by simpa only [g0,g1] using row⟩,g0,g1⟩

theorem coupled_active {f : CNF Nat} {a : Nat → Bool} (model : (coupled f).eval a = true)
    (on : a 0 = true ∨ a 1 = true) : f.Satisfiable := by
  have h := (coupled_eval f a).mp model
  have g : a 1 = true := by
    rcases on with h0 | h1
    · simpa [h0] using h.2
    · exact h1
  exact (AffinePeriodHardness.query_guard_true_iff f).mp ⟨a,h.1,g⟩

def body (f : CNF Nat) : CNF Nat := (native (coupled f)).relabel shift

theorem body_shape (f : CNF Nat) : DistinctSupports.DistinctThree (body f) :=
  distinct_relabel shift (by
    intro x y eq
    change x+6 = y+6 at eq
    omega) _ (native_shape _)

theorem body_scope {f : CNF Nat} {r : Clause Nat} (used : r ∈ body f) {l : Lit} (hl : l ∈ r) :
    6 ≤ l.1 := by
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
  change 6 ≤ k.1 + 6
  omega

theorem body_active {f : CNF Nat} {a : Nat → Bool} (model : (body f).eval a = true)
    (on : a 14 = true ∨ a 16 = true) : f.Satisfiable := by
  let decoded := (a ∘ shift) ∘ nativeSource
  have internal : (native (coupled f)).eval (a ∘ shift) = true := by
    simpa only [body,CNF.eval_relabel] using model
  have projected := (native_exact (coupled f) (coupled_width f) decoded).mpr ⟨_,internal,rfl⟩
  exact coupled_active projected on

private theorem lift_body {f : CNF Nat} {a : Nat → Bool} (model : (coupled f).eval a = true) :
    ∃ b : Nat → Bool, (native (coupled f)).eval b = true ∧ b 8 = a 0 ∧ b 10 = a 1 := by
  obtain ⟨b,holds,eq⟩ := (native_exact (coupled f) (coupled_width f) a).mp model
  exact ⟨b,holds,congrFun eq 0,congrFun eq 1⟩

def links : CNF Nat :=
  [[(3,false),(14,true),(16,true)],[(4,false),(14,true),(16,true)],[(5,false),(14,true),(16,true)]]

theorem links_eval (a : Nat → Bool) :
    links.eval a = true ↔ ∀ i : Fin 3, a (i.val+3) = true → a 14 = true ∨ a 16 = true := by
  have form : links.eval a = true ↔
      (a 3 = false ∨ a 14 = true ∨ a 16 = true) ∧ (a 4 = false ∨ a 14 = true ∨ a 16 = true) ∧
      (a 5 = false ∨ a 14 = true ∨ a 16 = true) := by
    simp [links,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  rw [form]
  constructor
  · intro all i pass
    have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases slots with h | h | h
    · simpa [show a 3 = true by simpa [h] using pass] using all.1
    · simpa [show a 4 = true by simpa [h] using pass] using all.2.1
    · simpa [show a 5 = true by simpa [h] using pass] using all.2.2
  · intro all
    refine ⟨?_,?_,?_⟩
    · cases h : a 3
      · exact Or.inl rfl
      · exact Or.inr (all 0 h)
    · cases h : a 4
      · exact Or.inl rfl
      · exact Or.inr (all 1 h)
    · cases h : a 5
      · exact Or.inl rfl
      · exact Or.inr (all 2 h)

def rest (f : CNF Nat) := links ++ body f
def packet (tail : CNF Nat) : CNF Nat := binary ++ (pivot.1 :: tail)
def formula (f : CNF Nat) : CNF Nat := packet (rest f)

theorem formula_sat_iff (f : CNF Nat) : (formula f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    simp only [formula,packet,rest,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true_iff] at model
    obtain ⟨i,picked⟩ := (ExistenceBarrier.pivot_eval a).mp model.2.1
    have controls := (ExistenceBarrier.binary_eval a).mp model.1 i picked
    exact body_active model.2.2.2 ((links_eval a).mp model.2.2.1 i controls)
  · intro sat
    obtain ⟨a,model,g⟩ := (AffinePeriodHardness.query_guard_true_iff f).mpr sat
    obtain ⟨b,coupledModel,_,g1⟩ := coupled_lift model
    obtain ⟨inner,inside,_,gate⟩ := lift_body coupledModel
    let a := extend true true inner
    have active : a 16 = true := gate.trans (g1.trans g)
    refine ⟨a,?_⟩
    simp only [formula,packet,rest,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true_iff]
    refine ⟨(ExistenceBarrier.binary_eval a).mpr (fun i _ => ExistenceBarrier.extend_guard true true inner i),
      (ExistenceBarrier.pivot_eval a).mpr ⟨0,ExistenceBarrier.extend_pivot true true inner 0⟩,
      (links_eval a).mpr (fun _ _ => Or.inr active),?_⟩
    rwa [body,CNF.eval_relabel,ExistenceBarrier.extend_shift]

theorem off_model (f : CNF Nat) : ChoiceLeaf.Models binary (rest f) := by
  obtain ⟨a,h⟩ := AffinePeriodHardness.query_sat f
  obtain ⟨b,model,_,_⟩ := coupled_lift h
  obtain ⟨inner,inside,_,_⟩ := lift_body model
  let value := extend false false inner
  refine ⟨value,(ExistenceBarrier.binary_eval value).mpr (fun i on => ?_),?_⟩
  · rw [show value i.val = false from ExistenceBarrier.extend_pivot ..] at on
    contradiction
  · rw [rest,CNF.eval_append,Bool.and_eq_true_iff]
    refine ⟨(links_eval value).mpr (fun i on => ?_),?_⟩
    · rw [show value (i.val+3) = false from ExistenceBarrier.extend_guard ..] at on
      contradiction
    · rwa [body,CNF.eval_relabel,ExistenceBarrier.extend_shift]

theorem rest_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ rest f) : r.length = 3 := by
  rcases List.mem_append.mp used with fromLink | fromBody
  · simp only [links,List.mem_cons,List.not_mem_nil,or_false] at fromLink
    rcases fromLink with rfl | rfl | rfl <;> rfl
  · exact ((body_shape f).1 r fromBody).1

theorem rest_scope {f : CNF Nat} {r : Clause Nat} (used : r ∈ rest f) {l : Lit} (hl : l ∈ r) : 3 ≤ l.1 := by
  rcases List.mem_append.mp used with fromLink | fromBody
  · simp only [links,List.mem_cons,List.not_mem_nil,or_false] at fromLink
    rcases fromLink with rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;> decide
  · exact (by decide : 3 ≤ 6).trans (body_scope fromBody hl)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.formula_sat_iff
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.NormalizedBarrier.off_model
