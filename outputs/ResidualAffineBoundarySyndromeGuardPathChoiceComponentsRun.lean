import ResidualAffineBoundarySyndromeGuardPathChoiceComponents

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain (Fits)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK pinOK_exact)
open BypassRegions (table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

private theorem pinOK_compose {o : Oracle} {pins : Clause Nat} (ready : pinOK (o,[]) = true)
    (pairs : ∀ l ∈ pins, ∀ k ∈ pins, pinOK (o,[l,k]) = true) :
    pinOK (o,pins) = true := by
  simp only [pinOK,Bool.and_eq_true,List.all_eq_true] at ready ⊢
  refine ⟨ready.1,?_⟩
  intro l hl k hk
  have fits := pairs l hl k hk
  simp only [pinOK,Bool.and_eq_true,List.all_eq_true] at fits
  exact fits.2 l (by simp) k (by simp)

theorem plan_exact {base f : CNF Nat} (binary : ∀ r ∈ base, r.length ≤ 2)
    (consistent : ∃ a : Assignment, base.eval a = true) :
    (∀ g ∈ plan (build base) f, ∃ a : Assignment, base.eval a = true ∧ g.eval a = true) ↔
      ∃ a : Assignment, base.eval a = true ∧ f.eval a = true := by
  classical
  constructor
  · intro all
    let o := build base
    let slots := f.zipIdx
    let key (i : Nat) := bucket (table (skeleton o slots)) slots i
    have listed (p : Slot) (hp : p ∈ slots) : key p.2 ∈ plan o f :=
      List.mem_dedup.mpr (List.mem_map_of_mem hp)
    let witness (g : CNF Nat) : Assignment :=
      if hg : g ∈ plan o f then Classical.choose (all g hg) else fun _ => false
    have witnessed (g : CNF Nat) (hg : g ∈ plan o f) :
        base.eval (witness g) = true ∧ g.eval (witness g) = true := by
      simp only [witness,dite_eq_left hg]
      exact Classical.choose_spec (all g hg)
    have offered (p : Slot) (hp : p ∈ slots) :
        ∃ l ∈ p.1, l.eval (witness (key p.2)) = true := by
      have row := (CNF.eval_eq_true_iff ..).mp (witnessed _ (listed p hp)).2
        p.1 (bucket_has_self hp)
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp row
      exact ⟨l,hl,(Literal.eval_eq_true_iff _ _).mpr yes⟩
    let select (p : Slot) : Literal Nat :=
      if hp : p ∈ slots then Classical.choose (offered p hp) else (0,false)
    have selected (p : Slot) (hp : p ∈ slots) :
        select p ∈ p.1 ∧ (select p).eval (witness (key p.2)) = true := by
      simp only [select,dite_eq_left hp]
      exact Classical.choose_spec (offered p hp)
    let pins := slots.map select
    have ready : pinOK (o,[]) = true := by
      obtain ⟨a,yes⟩ := consistent
      exact (pinOK_exact binary _).mpr ⟨a,yes,by simp [Fits]⟩
    have safePair : ∀ l ∈ pins, ∀ k ∈ pins, pinOK (o,[l,k]) = true := by
      intro l hl k hk
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
      by_cases same : key p.2 = key q.2
      · apply (pinOK_exact binary _).mpr
        refine ⟨witness (key p.2),(witnessed _ (listed p hp)).1,?_⟩
        intro l mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact (selected p hp).2
        · rw [same]
          exact (selected q hq).2
      · apply Bool.eq_true_of_not_eq_false
        intro incompatible
        have crosses : clashes o p.1 q.1 = true :=
          List.any_eq_true.mpr ⟨select p,(selected p hp).1,List.any_eq_true.mpr
            ⟨select q,(selected q hq).1,by simp [incompatible]⟩⟩
        exact same (same_bucket (Relation.ReflTransGen.single (clash_edge hp hq crosses)))
    obtain ⟨a,model,fit⟩ := (pinOK_exact binary pins).mp (pinOK_compose ready safePair)
    refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨i,atIdx⟩ := List.mem_iff_getElem?.mp hr
    have used : (r,i) ∈ slots := List.mk_mem_zipIdx_iff_getElem?.mpr atIdx
    exact (Clause.eval_eq_true_iff ..).mpr ⟨select (r,i),(selected (r,i) used).1,
      (Literal.eval_eq_true_iff _ _).mp (fit _ (List.mem_map_of_mem used))⟩
  · rintro ⟨a,model,sat⟩ g hg
    refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp sat r (bucket_subset hg hr)

def sizesOK (cap : Nat) (parts : List (CNF Nat)) : Bool :=
  parts.all fun g => decide (g.length ≤ cap)

def decidePlan (cap : Nat) (o : Oracle) (parts : List (CNF Nat)) : Option Bool :=
  if sizesOK cap parts then some (parts.all (BypassPairs.solveBlock cap o [])) else none

def run (cap : Nat) (o : Oracle) (f : CNF Nat) : Option Bool :=
  if o.1 then some false else decidePlan cap o (plan o (domains o f))

theorem run_exact {cap : Nat} {base f : CNF Nat} {b : Bool}
    (binary : ∀ r ∈ base, r.length ≤ 2) (found : run cap (build base) f = some b) :
    b = true ↔ ∃ a : Assignment, base.eval a = true ∧ f.eval a = true := by
  unfold run at found
  split at found
  · rename_i inconsistent
    obtain rfl := Option.some.inj found
    refine ⟨by simp,fun ⟨a,yes,_⟩ => ?_⟩
    exact ((conflict_exact binary).mp inconsistent ⟨a,yes⟩).elim
  · rename_i live
    have consistent : ∃ a : Assignment, base.eval a = true := by
      by_contra empty
      exact live ((conflict_exact binary).mpr empty)
    unfold decidePlan at found
    split at found
    · rename_i fits
      obtain rfl := Option.some.inj found
      rw [List.all_eq_true]
      have blockExact (g : CNF Nat) (hg : g ∈ plan (build base) (domains (build base) f)) :
          BypassPairs.solveBlock cap (build base) [] g = true ↔
            ∃ a : Assignment, base.eval a = true ∧ g.eval a = true := by
        have h := List.all_eq_true.mp fits g hg
        rw [BypassPairs.solveBlock_exact binary (of_decide_eq_true h)]
        simp [Fits]
      have agreement :
          (∀ g ∈ plan (build base) (domains (build base) f),
            BypassPairs.solveBlock cap (build base) [] g = true) ↔
          (∀ g ∈ plan (build base) (domains (build base) f),
            ∃ a : Assignment, base.eval a = true ∧ g.eval a = true) :=
        ⟨fun h g hg => (blockExact g hg).mp (h g hg),fun h g hg => (blockExact g hg).mpr (h g hg)⟩
      exact agreement.trans ((plan_exact binary consistent).trans
        (exists_congr fun a => and_congr_right fun model => domains_exact binary model))
    · contradiction

theorem run_total {cap : Nat} {o : Oracle} {f : CNF Nat}
    (fits : sizesOK cap (plan o (domains o f)) = true) : (run cap o f).isSome = true := by
  unfold run
  split
  · rfl
  · simp [decidePlan,fits]

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
