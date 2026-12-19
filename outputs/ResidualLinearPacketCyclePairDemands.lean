import ResidualLinearPacketCyclePair

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2300000

abbrev Demand := List Nat

def common (a b : List Nat) : List Nat := a.filter b.contains

def difference (a b : List Nat) : List Nat := a.filter fun v => !b.contains v

def splitDemands (a b : List Nat) : List Demand :=
  let both := common a b
  if 2 ≤ both.length then [both.take 2] else [(difference a b).take 2,(difference b a).take 2]

def failed (keys : List Nat) (block : Block) : Equations := (tests block).filter (fails keys)

def smallDemands (fs : Equations) : List Demand :=
  match fs with
  | [] => []
  | [r] => [r.vars.take 2]
  | r :: s :: _ => splitDemands r.vars s.vars

def demands (keys : List Nat) (bs : List Block) : List Demand :=
  bs.flatMap fun b => smallDemands (failed keys b)

structure DemandSpec (available : List Nat) (bad : Equations) (ds : List Demand) : Prop where
  small : ∀ s ∈ ds, s.Nodup ∧ s.length = 2 ∧ s ⊆ available
  apart : ds.Pairwise (fun a b => a.Disjoint b)
  hits : ∀ r ∈ bad, ∃ s ∈ ds, s ⊆ r.vars

private theorem common_exact {a b : List Nat} {v : Nat} : v ∈ common a b ↔ v ∈ a ∧ v ∈ b := by
  simp [common]

private theorem difference_exact {a b : List Nat} {v : Nat} : v ∈ difference a b ↔ v ∈ a ∧ v ∉ b := by
  simp [difference]

private theorem two_from {xs : List Nat} (nd : xs.Nodup) (sz : 2 ≤ xs.length) :
    (xs.take 2).Nodup ∧ (xs.take 2).length = 2 :=
  ⟨nd.sublist (List.take_sublist _ _),by rw [List.length_take,Nat.min_eq_left sz]⟩

private theorem left_count (a b : List Nat) : a.length = (common a b).length + (difference a b).length :=
  List.length_eq_length_filter_add b.contains

private theorem common_count {a b : List Nat} (ndA : a.Nodup) (ndB : b.Nodup) :
    (common a b).length = (common b a).length := by
  have same : (common a b).Perm (common b a) := by
    apply (List.perm_ext_iff_of_nodup (ndA.filter _) (ndB.filter _)).mpr
    intro v
    exact common_exact.trans (and_comm.trans common_exact.symm)
  exact same.length_eq

theorem split_spec {r s : Eqn} (rd : r.vars.Nodup) (sd : s.vars.Nodup)
    (widthR : 3 ≤ r.vars.length) (widthS : 3 ≤ s.vars.length) :
    DemandSpec (r.vars ++ s.vars) [r,s] (splitDemands r.vars s.vars) := by
  dsimp only [splitDemands]
  split
  · next many =>
    let sub := (common r.vars s.vars).take 2
    have hit {v : Nat} (hv : v ∈ sub) : v ∈ r.vars ∧ v ∈ s.vars :=
      common_exact.mp (List.mem_of_mem_take hv)
    have sizing := two_from (rd.filter _) many
    refine ⟨?_,by simp,?_⟩
    · intro a ha
      have eq : a = sub := by simpa using ha
      subst a
      exact ⟨sizing.1,sizing.2,fun _ h => List.mem_append_left _ (hit h).1⟩
    · intro q hq
      rcases (show q = r ∨ q = s by simpa using hq) with rfl | rfl
      · exact ⟨sub,List.mem_cons_self,fun _ h => (hit h).1⟩
      · exact ⟨sub,List.mem_cons_self,fun _ h => (hit h).2⟩
  · next fewer =>
    let a := (difference r.vars s.vars).take 2
    let b := (difference s.vars r.vars).take 2
    have aHit {v : Nat} (hv : v ∈ a) : v ∈ r.vars ∧ v ∉ s.vars := difference_exact.mp (List.mem_of_mem_take hv)
    have bHit {v : Nat} (hv : v ∈ b) : v ∈ s.vars ∧ v ∉ r.vars := difference_exact.mp (List.mem_of_mem_take hv)
    have left := left_count r.vars s.vars
    have right := left_count s.vars r.vars
    have same := common_count rd sd
    have goodA := two_from (rd.filter (fun x => !s.vars.contains x)) (by omega : 2 ≤ (difference r.vars s.vars).length)
    have goodB := two_from (sd.filter (fun x => !r.vars.contains x)) (by omega : 2 ≤ (difference s.vars r.vars).length)
    have apart : a.Disjoint b := List.disjoint_left.mpr (fun v ha hb => (aHit ha).2 (bHit hb).1)
    refine ⟨?_,by simpa using apart,?_⟩
    · intro req used
      rcases (show req = a ∨ req = b by simpa using used) with rfl | rfl
      · exact ⟨goodA.1,goodA.2,fun _ h => List.mem_append_left _ (aHit h).1⟩
      · exact ⟨goodB.1,goodB.2,fun _ h => List.mem_append_right _ (bHit h).1⟩
    · intro q hq
      rcases (show q = r ∨ q = s by simpa using hq) with rfl | rfl
      · exact ⟨a,List.mem_cons_self,fun _ h => (aHit h).1⟩
      · exact ⟨b,List.mem_cons_of_mem _ List.mem_cons_self,fun _ h => (bHit h).1⟩

theorem small_spec {available : List Nat} {bad : Equations} (cap : bad.length ≤ 2)
    (live : ∀ r ∈ bad, r.vars.Nodup ∧ 3 ≤ r.vars.length ∧ r.vars ⊆ available) :
    DemandSpec available bad (smallDemands bad) := by
  rcases bad with _ | ⟨r,_ | ⟨s,_ | ⟨t,rest⟩⟩⟩
  · exact ⟨by simp [smallDemands],by simp [smallDemands],by simp⟩
  · have hr := live r List.mem_cons_self
    have size := two_from hr.1 (by omega : 2 ≤ r.vars.length)
    have sub : r.vars.take 2 ⊆ r.vars := (List.take_sublist _ _).subset
    refine ⟨?_,by simp [smallDemands],?_⟩
    · intro d hd
      have eq : d = r.vars.take 2 := by simpa [smallDemands] using hd
      subst d
      exact ⟨size.1,size.2,fun _ h => hr.2.2 (sub h)⟩
    · intro s hs
      have eq : s = r := by simpa using hs
      subst s
      exact ⟨_,List.mem_cons_self,sub⟩
  · have hr := live r (by simp)
    have hs := live s (by simp)
    have model := split_spec hr.1 hs.1 hr.2.1 hs.2.1
    refine ⟨?_,model.apart,model.hits⟩
    intro req hreq
    have info := model.small req hreq
    exact ⟨info.1,info.2.1,fun _ h => (List.mem_append.mp (info.2.2 h)).elim
      (fun use => hr.2.2 use) (fun use => hs.2.2 use)⟩
  · simp at cap

theorem demands_apart {keys : List Nat} {bs : List Block}
    (apart : bs.Pairwise (fun b c => (scope b).Disjoint (scope c)))
    (each : ∀ b ∈ bs, DemandSpec (scope b) (failed keys b) (smallDemands (failed keys b))) :
    (demands keys bs).Pairwise (fun a b => a.Disjoint b) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b hb => (each b hb).apart,?_⟩
  apply apart.imp_of_mem
  intro b c hb hc disj a ha d hd
  apply List.disjoint_left.mpr
  intro v hv hw
  exact List.disjoint_left.mp disj (((each b hb).small a ha).2.2 hv)
    (((each c hc).small d hd).2.2 hw)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple
