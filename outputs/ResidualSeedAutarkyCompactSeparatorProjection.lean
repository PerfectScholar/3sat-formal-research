import ResidualBinaryTorsoArticulation
import ResidualSeedAutarkyCompactGuardedRegionsQuery

namespace CanonicalResidual.SeedAutarky.Compact.SeparatorProjection

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open CanonicalResidual.BinaryTorsoPath.Articulation (Query regions guard regions_cover region_excludes
  regions_agree region_closed mem_guard)
open ConditionalHornPairs.Regional (partition partition_eval partition_binary partition_body)
open Paired.RegionalProjection (Prepared buildBank live live_phase_query)

set_option maxRecDepth 23500
set_option maxHeartbeats 6500000

def Fits (q : Query) (b : Bool) (a : Nat → Bool) : Prop :=
  q.1.eval a = true ∧ a q.2 = b

/-- One incidence decomposition serves both root values and every observed rail. -/
theorem observed_iff (q : Query) (b : Bool) (observed : Names) (value : Nat → Bool) :
    (∃ a : Nat → Bool,Fits q b a ∧ ∀ v ∈ observed,a v = value v) ↔
      (guard q).eval (fun _ => b) = true ∧ (q.2 ∈ observed → b = value q.2) ∧
      ∀ s ∈ regions q,∃ a : Nat → Bool,Fits (localRows q.1 s,q.2) b a ∧
        ∀ v ∈ observed,v ∈ s → a v = value v := by
  constructor
  · rintro ⟨a,⟨model,pin⟩,agrees⟩
    have rows := (CNF.eval_eq_true_iff ..).mp model
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,fun h => pin.symm.trans (agrees _ h),?_⟩
    · intro r hr
      obtain ⟨source,only⟩ := mem_guard.mp hr
      obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp (rows r source)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [only l hl,pin] using lit⟩
    · intro s _
      exact ⟨a,⟨(CNF.eval_eq_true_iff ..).mpr
        (fun r hr => rows r (mem_local.mp hr).1),pin⟩,fun v hv _ => agrees v hv⟩
  · rintro ⟨guardWorks,pinValue,locals⟩
    classical
    let choice (s : Names) (hs : s ∈ regions q) := (locals s hs).choose
    let located (v : Nat) := ∃ s ∈ regions q,v ∈ s
    let merged (v : Nat) : Bool :=
      if h : located v then choice h.choose h.choose_spec.1 v
      else if v = q.2 then b else value v
    have pin : merged q.2 = b := by
      have outside : ¬ located q.2 := fun ⟨s,hs,used⟩ => region_excludes hs used
      simp [merged,outside]
    have agrees {s : Names} (hs : s ∈ regions q) {v : Nat} (used : v ∈ s) :
        merged v = choice s hs v := by
      have found : located v := ⟨s,hs,used⟩
      have same : found.choose = s := regions_agree found.choose_spec.1 hs found.choose_spec.2 used
      change (if h : located v then choice h.choose h.choose_spec.1 v
        else if v = q.2 then b else value v) = _
      rw [dite_eq_left found]
      simp only [same]
    refine ⟨merged,⟨(CNF.eval_eq_true_iff ..).mpr ?_,pin⟩,?_⟩
    · intro r hr
      by_cases only : ∀ l ∈ r,l.1 = q.2
      · have yes := (CNF.eval_eq_true_iff ..).mp guardWorks r (mem_guard.mpr ⟨hr,only⟩)
        obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp yes
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [only l hl,pin] using sign⟩
      · push Not at only
        obtain ⟨l,hl,off⟩ := only
        have var := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
        obtain ⟨s,hs,space⟩ := regions_cover var off
        have localR := mem_local.mpr ⟨hr,l,hl,space⟩
        obtain ⟨a',found⟩ := (locals s hs).choose_spec
        obtain ⟨w,hw,sign⟩ := (Clause.eval_eq_true_iff ..).mp
          ((CNF.eval_eq_true_iff ..).mp a'.1 r localR)
        have evals : merged w.1 = choice s hs w.1 := by
          by_cases e : w.1 = q.2
          · simpa only [e,pin] using a'.2.symm
          · exact agrees hs (region_closed hs localR hw e)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨w,hw,evals.trans sign⟩
    · intro v hv
      by_cases inside : located v
      · obtain ⟨s,hs,used⟩ := inside
        exact (agrees hs used).trans ((locals s hs).choose_spec.2 v hv used)
      · by_cases root : v = q.2
        · subst v
          exact pin.trans (pinValue hv)
        · simp [merged,inside,root]

theorem restrict_width {f : CNF Nat} {n : Nat} (width : ∀ r ∈ f,r.length ≤ n)
    (root : Nat) (b : Bool) : ∀ r ∈ f.restrict root b,r.length ≤ n := by
  intro r hr
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (width s hs)

def leaf (f : CNF Nat) : Option (List Prepared) :=
  if Paired.CoverSearch.widthThree f then
    if f.all (fun r => decide (r.length ≤ 2)) then some [(f,[])]
    else GuardedRegions.attempt (partition f)
  else none

theorem leaf_exact {f : CNF Nat} {qs : List Prepared} (chosen : leaf f = some qs) (v : Nat) :
    GuardedRegions.hit qs v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  unfold leaf at chosen
  split at chosen
  · rename_i within
    split at chosen
    · rename_i small
      cases chosen
      have binary : ∀ r ∈ f,r.length ≤ 2 :=
        fun r hr => of_decide_eq_true (List.all_eq_true.mp small r hr)
      have query := live_phase_query (q := (f,[])) binary
        (fun z hz => (List.not_mem_nil hz).elim) (fun z hz => (List.not_mem_nil hz).elim) v
      simpa [GuardedRegions.hit,Paired.RegionalProjection.QueryPhases] using query
    · have width : ∀ r ∈ f,r.length ≤ 3 :=
        fun r hr => of_decide_eq_true (List.all_eq_true.mp within r hr)
      apply (GuardedRegions.attempt_exact (partition_binary f) (fun r hr => (partition_body f r hr).1)
        chosen v).trans
      apply exists_congr
      intro a
      rw [CNF.eval_append,Bool.and_eq_true,← partition_eval width]
  · contradiction

theorem leaf_size {f : CNF Nat} {qs : List Prepared} (chosen : leaf f = some qs) : qs.length ≤ 2 := by
  unfold leaf at chosen
  split at chosen
  · split at chosen
    · cases chosen
      simp
    · exact GuardedRegions.attempt_size chosen
  · contradiction

theorem restrict_live_iff {f : CNF Nat} {root v : Nat} (b : Bool) (away : v ≠ root) :
    (∃ a : Nat → Bool,(f.restrict root b).eval a = true ∧ a v = true) ↔
      ∃ a : Nat → Bool,Fits (f,root) b a ∧ a v = true := by
  constructor
  · rintro ⟨a,model,on⟩
    exact ⟨Function.update a root b,⟨(CNF.eval_restrict ..).symm.trans model,by simp⟩,by simpa [away] using on⟩
  · rintro ⟨a,⟨model,atRoot⟩,on⟩
    exact ⟨a,(CNF.eval_restrict_of_eq atRoot).trans model,on⟩

/-- The eliminated port is a fresh positive feasibility query for the conditioned arm. -/
theorem restrict_feasible_iff (f : CNF Nat) (root : Nat) (b : Bool) :
    (∃ a : Nat → Bool,(f.restrict root b).eval a = true ∧ a root = true) ↔
      ∃ a : Nat → Bool,Fits (f,root) b a := by
  constructor
  · rintro ⟨a,model,_⟩
    exact ⟨Function.update a root b,(CNF.eval_restrict ..).symm.trans model,by simp⟩
  · rintro ⟨a,model,atRoot⟩
    have h : (f.restrict root b).eval a = true := (CNF.eval_restrict_of_eq atRoot).trans model
    have agree : (f.restrict root b).eval (Function.update a root true) = (f.restrict root b).eval a := by
      apply CNF.eval_congr
      intro v hv
      have off : v ≠ root := fun e => CNF.notMem_vars_restrict f root b (e ▸ hv)
      exact Function.update_of_ne off _ _
    exact ⟨Function.update a root true,agree.trans h,by simp⟩

#print axioms observed_iff
#print axioms restrict_width
#print axioms leaf_exact
#print axioms leaf_size
#print axioms restrict_live_iff
#print axioms restrict_feasible_iff

end CanonicalResidual.SeedAutarky.Compact.SeparatorProjection
