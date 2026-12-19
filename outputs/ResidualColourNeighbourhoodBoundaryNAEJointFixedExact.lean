import ResidualColourNeighbourhoodBoundaryNAEJointFixedGuard

namespace CanonicalResidual.NAE.LowOccurrence.JointFixed

open Cslib.Logic.PL

set_option maxRecDepth 17500
set_option maxHeartbeats 1700000

def extend (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 9 = 0 then a (v / 9) else decide (4 ≤ v % 9)

theorem extend_site (a : Nat → Bool) (x k : Nat) (small : k < 9) :
    extend a (atSite x k) = (if k = 0 then a x else decide (4 ≤ k)) := by
  have rem : atSite x k % 9 = k := by unfold atSite; omega
  have div : atSite x k / 9 = x := by unfold atSite; omega
  simp [extend,rem,div]

theorem extend_home (a : Nat → Bool) (x : Nat) : extend a (home x) = a x := by
  rw [home,extend_site a x 0 (by decide)]
  rfl

private theorem relabel_nae (f : Formula) (name : Nat → Nat) (b : Nat → Bool) :
    (f.relabel name).evalNAE b = f.evalNAE (b ∘ name) := by
  simp [CNF.evalNAE,CNF.eval_relabel,Function.comp_def]

private theorem patch_eval (a : Nat → Bool) (x : Nat) : (patch x).evalNAE (extend a) = true := by
  rw [patch,relabel_nae]
  have first (k : Nat) (h : k ∈ [1,2,3]) : extend a (atSite x k) = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rw [extend_site a x _ (by decide)] <;> rfl
  have second (k : Nat) (h : k ∈ [4,5,6]) : extend a (atSite x k) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rw [extend_site a x _ (by decide)] <;> rfl
  have sides : ∀ r ∈ pattern, ∃ i ∈ [1,2,3], ∃ j ∈ [4,5,6], (i,true) ∈ r ∧ (j,true) ∈ r := by
    unfold pattern
    decide +kernel
  apply (models_iff ..).mpr
  intro r rows
  obtain ⟨i,li,j,rj,hi,hj⟩ := sides r rows
  exact ⟨(Clause.eval_eq_true_iff ..).mpr ⟨(j,true),hj,by simpa [Literal.eval] using second j rj⟩,
    (Clause.eval_eq_true_iff ..).mpr ⟨(i,true),hi,by simp [first i li]⟩⟩

theorem padded_project (f : Formula) (a : Nat → Bool) :
    (∃ b : Nat → Bool, b ∘ home = a ∧ (padded f).evalNAE b = true) ↔ f.evalNAE a = true := by
  constructor
  · rintro ⟨b,registered,all⟩
    have main : (f.relabel home).evalNAE b = true :=
      (models_iff ..).mpr (fun r used => (models_iff ..).mp all r (List.mem_append_left _ used))
    rwa [relabel_nae,registered] at main
  · intro good
    have same : extend a ∘ home = a := funext (extend_home a)
    have main : (f.relabel home).evalNAE (extend a) = true := by rwa [relabel_nae,same]
    refine ⟨extend a,same,(models_iff ..).mpr ?_⟩
    intro r used
    rcases List.mem_append.mp used with before | extra
    · exact (models_iff ..).mp main r before
    · obtain ⟨x,_,block⟩ := List.mem_flatMap.mp extra
      exact (models_iff ..).mp (patch_eval a x) r block

theorem padded_sat (f : Formula) : (padded f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨b,good⟩
    exact ⟨b ∘ home,(padded_project f _).mp ⟨b,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,yes⟩ := (padded_project f a).mpr good
    exact ⟨b,yes⟩

def sourceRow (r : Row) : Bool := r.all (fun l => l.1 % 9 == 0)

def strip (f : Formula) : Formula := CNF.relabel (· / 9) (f.filter sourceRow)

private theorem home_mod (x : Nat) : home x % 9 = 0 := by unfold home atSite; omega
private theorem home_div (x : Nat) : home x / 9 = x := by unfold home atSite; omega

private theorem source_rows (f : Formula) : ((f.relabel home).filter sourceRow) = f.relabel home := by
  apply List.filter_eq_self.mpr
  intro r listed
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp listed
  apply List.all_eq_true.mpr
  intro l used
  obtain ⟨before,_,rfl⟩ := List.mem_map.mp used
  change (home before.1 % 9 == 0) = true
  simp [home_mod]

private theorem patch_private (x : Nat) {r : Row} (used : r ∈ patch x) : sourceRow r = false := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  have somePrivate : ∀ row ∈ pattern, ∃ k ∈ [1,2,3], (k,true) ∈ row := by
    unfold pattern
    decide +kernel
  obtain ⟨k,small,belongs⟩ := somePrivate q hq
  have bound : 0 < k ∧ k < 9 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl | rfl | rfl <;> decide
  have rem : atSite x k % 9 = k := by unfold atSite; omega
  by_cases mark : sourceRow (q.relabel (atSite x)) = true
  · have mapped : (atSite x k,true) ∈ q.relabel (atSite x) :=
      List.mem_map_of_mem (f := Prod.map (atSite x) id) belongs
    have zero := List.all_eq_true.mp mark _ mapped
    change (atSite x k % 9 == 0) = true at zero
    rw [rem,beq_iff_eq] at zero
    omega
  · exact Bool.eq_false_iff.mpr mark

theorem strip_padded (f : Formula) : strip (padded f) = f := by
  have fresh : (extra f.distinctVars).filter sourceRow = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r listed
    obtain ⟨x,_,part⟩ := List.mem_flatMap.mp listed
    exact Bool.eq_false_iff.mp (patch_private x part)
  rw [strip,padded,List.filter_append,source_rows,fresh,List.append_nil]
  clear fresh
  induction f with
  | nil => rfl
  | cons row rest ih =>
    change List.cons ((row.relabel home).relabel (· / 9)) (CNF.relabel (· / 9) (CNF.relabel home rest)) = _
    rw [ih]
    congr 1
    have same : Prod.map (· / 9) (id : Bool → Bool) ∘ Prod.map home id = (id : Lit → Lit) := by
      funext l
      rcases l with ⟨n,b⟩
      change (home n / 9,b) = (n,b)
      rw [home_div]
    simp only [Clause.relabel,List.map_map,same,List.map_id]

def checkedStrip (f : Formula) : Option Formula :=
  let result := strip f
  if padded result == f then some result else none

theorem checked_strip_padded (f : Formula) : checkedStrip (padded f) = some f := by
  simp [checkedStrip,strip_padded]

theorem checked_strip_exact {f g : Formula} (out : checkedStrip f = some g) :
    g.NAESatisfiable ↔ f.NAESatisfiable := by
  change (if padded (strip f) == f then some (strip f) else none) = some g at out
  split at out
  · rename_i same
    have result := Option.some.inj out
    subst g
    exact (padded_sat (strip f)).symm.trans (by rw [beq_iff_eq.mp same])
  · contradiction

#print axioms padded_project
#print axioms checked_strip_padded
#print axioms checked_strip_exact

end CanonicalResidual.NAE.LowOccurrence.JointFixed
