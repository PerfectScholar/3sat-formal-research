import ResidualPhaseChoiceLiftReduction

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

open Cslib.Logic.PL
open ChoicePair (Domain Choice State offer allowed others)
open BinaryAffine (Lit)

private theorem root_touches {f : CNF Nat} {d : Domain} (hd : d ∈ survivors (body f))
    {z a : Lit} (hz : z ∈ pivot.1) (ha : a ∈ d.1) (deduct : penalty (offer d a) = some z.1) :
    ChoicePair.touches (query f).2 pivot d = true := by
  have no : allowed (query f).2 (offer pivot z) (offer d a) = false :=
    Bool.eq_false_iff.mpr (fun h => (pivot_rule hd ha hz).mp h deduct)
  exact List.any_eq_true.mpr ⟨z,hz,List.any_eq_true.mpr ⟨a,ha,by simp [no]⟩⟩

def ConnectedThroughHub (s : State) : Prop :=
  pivot ∈ s.1 ∧ hub ∈ s.1 ∧ ChoicePair.touches s.2 pivot hub = true ∧
  ∀ d ∈ s.1, d = pivot ∨ d = hub ∨
    ChoicePair.touches s.2 pivot d = true ∨ ChoicePair.touches s.2 hub d = true

theorem query_connected (f : CNF Nat) : ConnectedThroughHub (query f) := by
  have home : hub ∈ survivors (body f) := by simp [survivors]
  have guardIn : guardRow ∈ survivors (body f) := by simp [survivors]
  have bIn : firstTest ∈ survivors (body f) := by simp [survivors]
  have cIn : secondTest ∈ survivors (body f) := by simp [survivors]
  refine ⟨pivot_member _,survivor_orig home,
    root_touches home (by decide : (0,true) ∈ pivot.1) (by decide : (5,false) ∈ hub.1) rfl,?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with eq | rest
  · exact Or.inl eq
  rcases is_survivor.mp rest with rfl | rfl | rfl | rfl | source
  · exact Or.inr (Or.inr (Or.inl (root_touches guardIn (by decide : (1,true) ∈ pivot.1)
      (by decide : (9,true) ∈ guardRow.1) rfl)))
  · exact Or.inr (Or.inr (Or.inl (root_touches bIn (by decide : (0,true) ∈ pivot.1)
      (by decide : (3,false) ∈ firstTest.1) rfl)))
  · exact Or.inr (Or.inr (Or.inl (root_touches cIn (by decide : (2,true) ∈ pivot.1)
      (by decide : (4,false) ∈ secondTest.1) rfl)))
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr (Or.inr ?_))
    have at_ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp source
    let l := d.1.headD (0,false)
    have seen : l ∈ d.1 := by
      have actual := body_nonempty (data_clause source)
      rcases h : d.1 with _ | ⟨a,tail⟩
      · exact (actual h).elim
      · simp [l,h]
    have homeLit : (5,false) ∈ hub.1 := by decide
    have no : allowed (query f).2 (offer hub (5,false)) (offer d l) = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      have both := (allowed_rule (survivor_orig home) hd homeLit seen).mp ok
      have oriented := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).2).1
      simp [LiftHardness.oriented,offer,hub,hubBlocks,l,at_.1,at_.2] at oriented
    exact List.any_eq_true.mpr ⟨(5,false),homeLit,List.any_eq_true.mpr ⟨l,seen,by simp [no]⟩⟩

theorem query_width (f : CNF Nat) : ∀ d ∈ (query f).1, d.1.length ≤ 3 := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | covered
  · decide
  rcases is_survivor.mp covered with rfl | rfl | rfl | rfl | fromBody
  · decide
  · decide
  · decide
  · decide
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp (data_clause fromBody)
    rw [← eq]
    simpa [Clause.relabel] using AffinePeriodHardness.query_width f _ hr

theorem fixed_pivot_neighbors (f : CNF Nat) :
    ChoicePair.neighbors (query f).2 pivot (ChoicePair.others (query f).1 pivot) =
      [guardRow,firstTest,secondTest,hub] := by
  rw [show ChoicePair.others (query f).1 pivot = survivors (body f) from others_eq _]
  have hg : guardRow ∈ survivors (body f) := by simp [survivors]
  have hb : firstTest ∈ survivors (body f) := by simp [survivors]
  have hc : secondTest ∈ survivors (body f) := by simp [survivors]
  have hh : hub ∈ survivors (body f) := by simp [survivors]
  have g := root_touches hg
    (by decide : (1,true) ∈ pivot.1) (by decide : (9,true) ∈ guardRow.1) rfl
  have b := root_touches hb
    (by decide : (0,true) ∈ pivot.1) (by decide : (3,false) ∈ firstTest.1) rfl
  have c := root_touches hc
    (by decide : (2,true) ∈ pivot.1) (by decide : (4,false) ∈ secondTest.1) rfl
  have h := root_touches hh
    (by decide : (0,true) ∈ pivot.1) (by decide : (5,false) ∈ hub.1) rfl
  have tail : ((body f).zipIdx 5).filter (ChoicePair.touches (query f).2 pivot) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d entered clash
    obtain ⟨z,hz,hit⟩ := List.any_eq_true.mp clash
    obtain ⟨a,ha,hit'⟩ := List.any_eq_true.mp hit
    have hd : d ∈ survivors (body f) := is_survivor.mpr (Or.inr (Or.inr (Or.inr (Or.inr entered))))
    have index := List.le_snd_of_mem_zipIdx entered
    have p : penalty (offer d a) = none := by
      have n1 : d.2 ≠ 1 := by omega
      have n2 : d.2 ≠ 2 := by omega
      have n3 : d.2 ≠ 3 := by omega
      have n4 : d.2 ≠ 4 := by omega
      simp [penalty,offer,n1,n2,n3,n4]
    have yes := (pivot_rule hd ha hz).mpr (by simp [p])
    simp [yes] at hit'
  simp only [ChoicePair.neighbors,survivors,List.filter_cons,g,b,c,h,ite_true,tail]

theorem always_obstruction_flag (f : CNF Nat) : bad (query f).2 pivot (project (query f) pivot) = true := by
  let t := project (query f) pivot
  have g : guardRow ∈ survivors (body f) := by simp [survivors]
  have b : firstTest ∈ survivors (body f) := by simp [survivors]
  have c : secondTest ∈ survivors (body f) := by simp [survivors]
  let aChoice := offer guardRow (9,true)
  let bChoice := offer firstTest (3,false)
  let cChoice := offer secondTest (4,false)
  have projected {d : Domain} (hd : d ∈ survivors (body f)) :
      ChoicePair.restrict (query f).2 pivot d ∈ t.1 := by
    apply List.mem_map_of_mem
    change d ∈ others (build (body f)).1 pivot
    rw [others_eq]
    exact hd
  have inPool {d : Domain} (hd : d ∈ survivors (body f)) {l : Lit} (hl : l ∈ d.1) : offer d l ∈ ChoicePair.options t.1 := by
    apply ChoicePair.offer_mem (projected hd)
    obtain ⟨i,ok,_⟩ := avoid_two (penalty (offer d l)) none
    have yes := (pivot_rule hd hl (pivot_lit i)).mpr ok
    exact List.mem_filter.mpr ⟨hl,List.any_eq_true.mpr ⟨_,pivot_lit i,yes⟩⟩
  have havePair {d e : Domain} (hd : d ∈ survivors (body f)) (he : e ∈ survivors (body f))
      {l k : Lit} (hl : l ∈ d.1) (hk : k ∈ e.1) (diff : d.2 ≠ e.2)
      (agreed : permits (body f) (offer d l) (offer e k) = true) :
      coherent t.2 (offer d l) (offer e k) = true := by
    have yes := (allowed_rule (survivor_orig hd) (survivor_orig he) hl hk).mpr agreed
    obtain ⟨i,one,two⟩ := avoid_two (penalty (offer d l)) (penalty (offer e k))
    have joint : ChoicePair.joint (query f).2 pivot (offer d l) (offer e k) = true :=
      List.any_eq_true.mpr ⟨_,pivot_lit i,Bool.and_eq_true_iff.mpr
        ⟨(pivot_rule hd hl (pivot_lit i)).mpr one,(pivot_rule he hk (pivot_lit i)).mpr two⟩⟩
    have done := (allowed_constrain (query f).2 pivot (offer d l) (offer e k)).mpr ⟨yes,joint⟩
    change (if d.2 == e.2 then l == k else allowed t.2 (offer d l) (offer e k)) = true
    rwa [ite_eq_right (by simp [diff])]
  have l1 : (9,true) ∈ guardRow.1 := by decide
  have l2 : (3,false) ∈ firstTest.1 := by decide
  have l3 : (4,false) ∈ secondTest.1 := by decide
  have pairAB : coherent t.2 aChoice bChoice = true := havePair g b l1 l2 (by decide) (by rfl)
  have pairAC : coherent t.2 aChoice cChoice = true := havePair g c l1 l3 (by decide) (by rfl)
  have pairBC : coherent t.2 bChoice cChoice = true := havePair b c l2 l3 (by decide) (by rfl)
  have miss : commonThree (query f).2 pivot aChoice bChoice cChoice = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨v,mem,checks⟩ := List.any_eq_true.mp yes
    have flags := Bool.and_eq_true_iff.mp checks
    have first := Bool.and_eq_true_iff.mp flags.1
    have noOne := (pivot_rule g l1 mem).mp first.1
    have noZero := (pivot_rule b l2 mem).mp first.2
    have noTwo := (pivot_rule c l3 mem).mp flags.2
    simp only [pivot,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact noZero rfl
    · exact noOne rfl
    · exact noTwo rfl
  exact List.any_eq_true.mpr ⟨aChoice,inPool g l1,List.any_eq_true.mpr ⟨bChoice,inPool b l2,
    Bool.and_eq_true_iff.mpr ⟨pairAB,List.any_eq_true.mpr ⟨cChoice,inPool c l3,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pairAC,pairBC⟩,by simp [miss]⟩⟩⟩⟩⟩

theorem same_local_flag_different_exactness :
    bad (query [[]]).2 pivot (project (query [[]]) pivot) = true ∧
    bad (query []).2 pivot (project (query []) pivot) = true ∧
    ExtensionExact (query [[]]) pivot ∧ ¬ ExtensionExact (query []) pivot := by
  refine ⟨always_obstruction_flag _,always_obstruction_flag _,
    (extension_exact_iff_unsat _).mpr ?_,fun yes => (extension_exact_iff_unsat _).mp yes ⟨fun _ => false,rfl⟩⟩
  intro wrong
  obtain ⟨_,h⟩ := wrong
  exact Bool.false_ne_true h

end CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.query_connected
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.always_obstruction_flag
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.LiftHardness.same_local_flag_different_exactness
