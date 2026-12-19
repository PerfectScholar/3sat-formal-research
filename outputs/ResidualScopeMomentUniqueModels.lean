import ResidualScopeMomentModelDensity

/-! A sparse connected binary-clause family remains after the known auxiliary recovery. -/
namespace CanonicalResidual.PinSummary.MomentCofactor.UniqueModels

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open MomentBall.Connected (recover hubPlan)

private def row (i : Nat) (b c : Bool) : Clause Nat := [(0,b),(i+1,c)]

private def petal (i : Nat) : CNF Nat := [row i true true,row i true false,row i false true]

def family (k : Nat) : CNF Nat := (List.range (k+2)).flatMap petal

private theorem row_origin (k : Nat) {r : Clause Nat} (used : r ∈ family k) :
    ∃ i < k+2, ∃ b c : Bool, (b || c) = true ∧ r = row i b c := by
  obtain ⟨i,seen,test⟩ := List.mem_flatMap.mp used
  refine ⟨i,List.mem_range.mp seen,?_⟩
  simp only [petal,List.mem_cons,List.not_mem_nil,or_false] at test
  rcases test with rfl | rfl | rfl
  · exact ⟨true,true,rfl,rfl⟩
  · exact ⟨true,false,rfl,rfl⟩
  · exact ⟨false,true,rfl,rfl⟩

private theorem row_used {k i : Nat} (offered : i < k+2) {b c : Bool} (good : (b || c) = true) :
    row i b c ∈ family k := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr offered,?_⟩
  cases b <;> cases c <;> simp_all [petal]

private theorem row_support (i : Nat) (b c : Bool) : support (row i b c) = {0,i+1} := by
  simp [row,DistinctSupports.support]

theorem family_rows (k : Nat) :
    ∀ r ∈ family k, r.length = 2 ∧ (support r).card = 2 ∧ 0 ∈ support r := by
  intro r used
  obtain ⟨i,_,b,c,_,rfl⟩ := row_origin k used
  refine ⟨rfl,?_,?_⟩ <;> rw [row_support] <;> simp

theorem family_size (k : Nat) : (family k).length = 3*(k+2) := by
  have count (is : List Nat) : (is.flatMap petal).length = 3*is.length := by
    induction is with
    | nil => rfl
    | cons i rest ih =>
      simp [petal,ih,Nat.mul_succ,Nat.add_comm]
      omega
  simpa [family] using count (List.range (k+2))

theorem family_names (k v : Nat) : v ∈ (family k).vars ↔ v ≤ k+2 := by
  constructor
  · intro used
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
    have has : v ∈ support r := support_mem.mpr ⟨(v,b),hb,rfl⟩
    obtain ⟨i,hi,p,q,_,rfl⟩ := row_origin k hr
    rw [row_support] at has
    simp only [Finset.mem_insert,Finset.mem_singleton] at has
    omega
  · intro valid
    by_cases zero : v = 0
    · subst v
      exact CNF.mem_vars.mpr ⟨row 0 true true,row_used (by omega) rfl,true,by simp [row]⟩
    · let i := v-1
      have hv : i+1 = v := by dsimp [i]; omega
      exact CNF.mem_vars.mpr ⟨row i true true,row_used (by dsimp [i]; omega) rfl,true,by simp [row,hv]⟩

theorem family_numVars (k : Nat) : (family k).numVars = k+3 := by
  have names : (family k).vars.toFinset = Finset.range (k+3) := by
    ext v
    simp only [List.mem_toFinset,family_names,Finset.mem_range]
    omega
  change (family k).vars.toFinset.card = k+3
  rw [names,Finset.card_range]

theorem family_both_signs (k : Nat) : PureSweep.BothSigns (family k) := by
  intro v live sign
  have bound := (family_names k v).mp live
  by_cases hub : v = 0
  · subst v
    have emits : row 0 sign true ∈ family k := row_used (by omega) (by cases sign <;> rfl)
    exact ⟨_,emits,by simp [row]⟩
  · let i := v-1
    have boundI : i < k+2 := by dsimp [i]; omega
    have same : i+1 = v := by dsimp [i]; omega
    exact ⟨_,row_used boundI (b := true) (c := sign) rfl,by simp [row,same]⟩

theorem family_pure_fixed (k : Nat) : PureSweep.prepare (family k) = family k :=
  PureSweep.prepare_of_both (family_both_signs k)

theorem family_models (k : Nat) (a : Nat → Bool) :
    (family k).eval a = true ↔ ∀ v ≤ k+2, a v = true := by
  constructor
  · intro yes
    have t := (CNF.eval_eq_true_iff ..).mp yes _ (row_used (k := k) (i := 0) (b := true) (c := true) (by omega) rfl)
    have f := (CNF.eval_eq_true_iff ..).mp yes _ (row_used (k := k) (i := 0) (b := true) (c := false) (by omega) rfl)
    have root : a 0 = true := by
      by_contra no
      have zero := Bool.eq_false_of_not_eq_true no
      cases value : a 1 <;> simp [row,Clause.eval_cons,Literal.eval,zero,value] at t f
    intro v bound
    by_cases zero : v = 0
    · exact zero.symm ▸ root
    · have iBound : v-1 < k+2 := by omega
      have same : v-1+1 = v := by omega
      have child := (CNF.eval_eq_true_iff ..).mp yes _ (row_used iBound (b := false) (c := true) rfl)
      simpa [row,Clause.eval_cons,Literal.eval,root,same] using child
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,hi,b,c,sign,rfl⟩ := row_origin k used
    have hub := all 0 (by omega)
    have leaf := all (i+1) (by omega)
    cases b <;> cases c <;> simp_all [row,Clause.eval_cons,Literal.eval]

theorem family_unique (k : Nat) : (family k).modelCount = 1 := by
  apply CNF.modelCount_eq_one_iff.mpr
  refine ⟨fun _ => true,(family_models k _).mpr (fun _ _ => rfl),?_⟩
  exact fun a yes v live => (family_models k a).mp yes _ ((family_names k v).mp live)

private theorem no_link (k : Nat) {v w : Nat} (v0 : v ≠ 0) (w0 : w ≠ 0) (vw : v ≠ w) :
    FenceLinks.linked (family k) 0 v w ≠ true := by
  intro edge
  obtain ⟨r,used,_,atV,atW⟩ := (FenceLinks.linked_iff ..).mp edge
  obtain ⟨i,_,b,c,_,rfl⟩ := row_origin k used
  have equalV : v = i+1 := by simpa [row_support,v0] using atV
  have equalW : w = i+1 := by simpa [row_support,w0] using atW
  exact vw (equalV.trans equalW.symm)

theorem family_candidate (k v : Nat) :
    v ∈ FenceLinks.candidate (family k) 0 ↔ v = 0 := by
  rw [FenceLinks.mem_candidate]
  constructor
  · rintro ⟨_, h | every⟩
    · exact h
    · by_contra v0
      let w := if v = 1 then 2 else 1
      have w0 : w ≠ 0 := by unfold w; split <;> decide
      have vw : v ≠ w := by unfold w; split <;> omega
      have inForm : w ∈ (family k).vars := (family_names k w).mpr (by unfold w; split <;> omega)
      rcases every w inForm with bad | bad | edge
      · exact w0 bad
      · exact vw bad.symm
      · exact no_link k v0 w0 vw edge
  · rintro rfl
    exact ⟨(family_names k 0).mpr (by omega),Or.inl rfl⟩

theorem family_recovery_fixed (k : Nat) : recover (family k) = family k := by
  have rejected : FenceLinks.check (family k) (hubPlan (family k)) ≠ true := by
    intro passed
    have safe := (FenceLinks.check_iff ..).mp passed
    have hub : 0 ∈ (hubPlan (family k)).1.toFinset :=
      List.mem_toFinset.mpr ((family_candidate k 0).mpr rfl)
    have present : row 0 true true ∈ family k := row_used (by omega) rfl
    obtain ⟨l,used,chosen,hit⟩ := safe _ present ⟨(0,true),List.mem_cons_self,hub⟩
    have atHub : l.1 = 0 := (family_candidate k _).mp (List.mem_toFinset.mp chosen)
    have polarity : l.2 = true := by
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl <;> rfl
    rw [atHub,polarity] at hit
    simp [FenceLinks.value,GuardDiscovery.offer,hubPlan] at hit
  simp [recover,rejected]

private theorem leaf_pays {k i : Nat} {assigned : Finset Nat} {value : Nat → Bool} {b c : Bool}
    (safe : AutarkyWidth.Autarky (family k) assigned value) (emits : row i b c ∈ family k)
    (touch : 0 ∈ assigned ∨ i+1 ∈ assigned)
    (noHub : 0 ∉ assigned ∨ value 0 ≠ b) : i+1 ∈ assigned ∧ value (i+1) = c := by
  have seen : ∃ l ∈ row i b c, l.1 ∈ assigned := by
    rcases touch with h | h
    · exact ⟨(0,b),by simp [row],h⟩
    · exact ⟨(i+1,c),by simp [row],h⟩
  obtain ⟨l,used,marked,hit⟩ := safe _ emits seen
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact (noHub.elim (fun h => h marked) (fun h => h hit)).elim
  · exact ⟨marked,hit⟩

theorem family_autarky_is_full (k : Nat) {assigned : Finset Nat} {value : Nat → Bool}
    (inside : assigned ⊆ (family k).vars.toFinset)
    (nonempty : assigned.Nonempty) (safe : AutarkyWidth.Autarky (family k) assigned value) :
    assigned = (family k).vars.toFinset := by
  have hub : 0 ∈ assigned := by
    by_contra absent
    obtain ⟨v,used⟩ := nonempty
    have notRoot : v ≠ 0 := fun eq => absent (eq ▸ used)
    have bound := (family_names k v).mp (List.mem_toFinset.mp (inside used))
    let i := v-1
    have same : i+1 = v := by dsimp [i]; omega
    have small : i < k+2 := by dsimp [i]; omega
    have touch : 0 ∈ assigned ∨ i+1 ∈ assigned := Or.inr (same.symm ▸ used)
    have hi := leaf_pays safe (row_used small (b := true) (c := true) rfl) touch (Or.inl absent)
    have lo := leaf_pays safe (row_used small (b := true) (c := false) rfl) touch (Or.inl absent)
    exact Bool.false_ne_true (lo.2.symm.trans hi.2)
  have root : value 0 = true := by
    by_contra no
    have hi := leaf_pays safe (row_used (i := 0) (by omega) (b := true) (c := true) rfl)
      (Or.inl hub) (Or.inr no)
    have lo := leaf_pays safe (row_used (i := 0) (by omega) (b := true) (c := false) rfl)
      (Or.inl hub) (Or.inr no)
    exact Bool.false_ne_true (lo.2.symm.trans hi.2)
  apply Finset.Subset.antisymm inside
  intro v live
  by_cases zero : v = 0
  · exact zero.symm ▸ hub
  · have bound := (family_names k v).mp (List.mem_toFinset.mp live)
    have size : v-1 < k+2 := by omega
    have same : v-1+1 = v := by omega
    have forced := leaf_pays safe (row_used size (b := false) (c := true) rfl)
      (Or.inl hub) (Or.inr (fun wrong => Bool.false_ne_true (wrong.symm.trans root)))
    exact same ▸ forced.1

theorem family_uniform_true_erases (k : Nat) : UniformAutarky.step (family k) true = [] := by
  have safe : AutarkyWidth.Autarky (family k) (family k).vars.toFinset (fun _ => true) := by
    intro r used _
    have model := (family_models k (fun _ => true)).mpr (fun _ _ => rfl)
    obtain ⟨l,seen,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ used)
    exact ⟨l,seen,List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_,used,l.2,seen⟩),hit⟩
  have selected := UniformAutarky.greatest_contains safe (fun _ inside => inside)
  unfold UniformAutarky.step UniformAutarky.erase
  apply List.filter_eq_nil_iff.mpr
  intro r used kept
  obtain ⟨l,seen,_⟩ := support_mem.mp (family_rows k r used).2.2
  have marked := selected (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_,used,l.2,seen⟩))
  have touches := (UniformAutarky.touches_iff ..).mpr ⟨l,seen,marked⟩
  simp [touches] at kept

theorem family_recovery_degree (k : Nat) :
    (∀ d < k+3, MomentBall.degreeHull d (recover (family k)) = ⊤) ∧
      MomentBall.degreeHull (k+3) (recover (family k)) ≠ ⊤ := by
  rw [family_recovery_fixed]
  have exactDegree := unique_model_full_degree (family k) (family_unique k)
  refine ⟨fun d low => exactDegree.1 d (by rwa [family_numVars]),?_⟩
  exact (congrArg (fun d => MomentBall.degreeHull d (family k) ≠ ⊤) (family_numVars k)).mp exactDegree.2

end CanonicalResidual.PinSummary.MomentCofactor.UniqueModels
