import ResidualLinearTwoPinBinaryFrame
import ResidualScopeGuardDistributedNative

/-! One denial query suffices for at most three guarded matchings on a private region. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)

set_option maxHeartbeats 650000

abbrev Packet := Literal Nat × Clause Nat

def guards (ps : List Packet) : Clause Nat := (ps.map Prod.fst).dedup
def payload (ps : List Packet) : CNF Nat := ps.map Prod.snd
def render (ps : List Packet) : CNF Nat := ps.map (fun p => p.1 :: p.2)
def group (ps : List Packet) (l : Literal Nat) : CNF Nat := payload (ps.filter (fun p => p.1 == l))
def active (ps : List Packet) (a : Nat → Bool) : CNF Nat := payload (ps.filter (fun p => !p.1.eval a))

def Matching (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ s ∈ f, r ≠ s → Disjoint (support r) (support s)

def PairScope (ps : List Packet) : Prop :=
  (∀ p ∈ ps,p.2.length = 2 ∧ (support p.2).card = 2) ∧
    ∀ p ∈ ps, ∀ q ∈ ps,p.1 = q.1 → p.2 ≠ q.2 → Disjoint (support p.2) (support q.2)

private theorem model_subset {f g : CNF Nat} (sub : g ⊆ f) {a : Nat → Bool}
    (yes : f.eval a = true) : g.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r h => (CNF.eval_eq_true_iff ..).mp yes r (sub h))

private theorem matching_capacity {s : Rows} {f : CNF Nat} (matchRows : Matching f)
    (sub : ∀ r ∈ s,r ∈ f) (pairs : ∀ r ∈ s,(support r).card = 2) :
    2 * s.card = (alphabet s).card := by
  have pairwise : (s : Set (Clause Nat)).PairwiseDisjoint support :=
    fun r hr t ht apart => matchRows r (sub r hr) t (sub t ht) apart
  rw [alphabet,Finset.card_biUnion pairwise,Finset.sum_congr rfl pairs]
  simp [Nat.mul_comm]

theorem two_matchings_sat {f g : CNF Nat} (left : Matching f) (right : Matching g)
    (pairs : ∀ r ∈ f ++ g,(support r).card = 2) : (f ++ g).Satisfiable := by
  apply (sat_toFinset (f ++ g)).mp
  by_contra no
  obtain ⟨s,within,_,deficit⟩ := maximum_deficit_conflict no
  let u := s.filter (· ∈ f)
  let v := s.filter (· ∉ f)
  have sum : u.card + v.card = s.card := Finset.card_filter_add_card_filter_not ..
  have inclU : u ⊆ s := Finset.filter_subset _ _
  have inclV : v ⊆ s := Finset.filter_subset _ _
  have inSource (r : Clause Nat) (hr : r ∈ s) : r ∈ f ++ g := List.mem_toFinset.mp (within hr)
  have pairU := matching_capacity left (fun r (used : r ∈ u) => (Finset.mem_filter.mp used).2)
    (fun r h => pairs r (inSource r (inclU h)))
  have pairV := matching_capacity right (fun r (used : r ∈ v) =>
      (List.mem_append.mp (inSource r (inclV used))).resolve_left (Finset.mem_filter.mp used).2)
    (fun r h => pairs r (inSource r (inclV h)))
  have alpha_mono {t : Rows} (sub : t ⊆ s) : alphabet t ⊆ alphabet s := by
    intro name found
    obtain ⟨r,hr,used⟩ := Finset.mem_biUnion.mp found
    exact Finset.mem_biUnion.mpr ⟨r,sub hr,used⟩
  have uBound := Finset.card_le_card (alpha_mono inclU)
  have vBound := Finset.card_le_card (alpha_mono inclV)
  omega

private theorem group_mem {ps : List Packet} {l : Literal Nat} {r : Clause Nat} :
    r ∈ group ps l ↔ (l,r) ∈ ps := by
  constructor
  · intro used
    obtain ⟨⟨t,c⟩,h,rfl⟩ := List.mem_map.mp used
    obtain ⟨p,eq⟩ := List.mem_filter.mp h
    exact (beq_iff_eq.mp eq) ▸ p
  · intro used
    exact List.mem_map.mpr ⟨(l,r),List.mem_filter.mpr ⟨used,beq_self_eq_true _⟩,rfl⟩

theorem active_sat_of_two {ps : List Packet} (shape : PairScope ps) (a : Nat → Bool)
    (small : ((guards ps).filter (fun l => !l.eval a)).length ≤ 2) : (active ps a).Satisfiable := by
  let live := (guards ps).filter (fun l => !l.eval a)
  obtain ⟨l,t,cover⟩ : ∃ l t : Literal Nat, ∀ p ∈ live, p = l ∨ p = t := by
    change live.length ≤ 2 at small
    generalize same : live = xs at small ⊢
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
    · exact ⟨(0,false),(0,false),by simp⟩
    · exact ⟨x,x,by simp⟩
    · exact ⟨x,y,by simp⟩
    · simp at small
  have sameGuard (u : Literal Nat) : Matching (group ps u) := by
    intro r hr s hs apart
    exact shape.2 (u,r) (group_mem.mp hr) (u,s) (group_mem.mp hs) rfl apart
  have narrow (r : Clause Nat) (used : r ∈ group ps l ++ group ps t) : (support r).card = 2 := by
    rcases List.mem_append.mp used with left | right
    · exact (shape.1 (l,r) (group_mem.mp left)).2
    · exact (shape.1 (t,r) (group_mem.mp right)).2
  obtain ⟨b,model⟩ := two_matchings_sat (sameGuard l) (sameGuard t) narrow
  refine ⟨b,model_subset ?_ model⟩
  intro r used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,off⟩ := List.mem_filter.mp hp
  have guard : p.1 ∈ guards ps := List.mem_dedup.mpr (List.mem_map_of_mem listed)
  obtain eq | eq := cover p.1 (List.mem_filter.mpr ⟨guard,off⟩)
  · exact List.mem_append_left _ (group_mem.mpr (eq ▸ listed))
  · exact List.mem_append_right _ (group_mem.mpr (eq ▸ listed))

private theorem payload_binary {ps : List Packet} (shape : PairScope ps) : LocalBinary.Binary (payload ps) := by
  intro r used
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
  exact (shape.1 p h).1.le

def summary (ps : List Packet) : CNF Nat :=
  if TwoSAT.solve (payload ps) then [] else [guards ps]

theorem summary_exact {ps : List Packet} {boundary : List Nat} (shape : PairScope ps)
    (few : (guards ps).length ≤ 3)
    (head : ∀ p ∈ ps,p.1.1 ∈ boundary)
    (outside : ∀ p ∈ ps,∀ l ∈ p.2,l.1 ∉ boundary) (a : Nat → Bool) :
    (summary ps).eval a = true ↔ Projects (render ps) boundary a := by
  have extend (b : Nat → Bool) (model : (active ps a).eval b = true) :
      Projects (render ps) boundary a := by
    let c (v : Nat) := if v ∈ boundary then a v else b v
    refine ⟨c,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ h => by simp [c,h]⟩
    intro r used
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
    have agrees : c p.1.1 = a p.1.1 := ite_eq_left (head p h)
    cases on : p.1.eval a
    · have member : p.2 ∈ active ps a := List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨h,by simp [on]⟩,rfl⟩
      have yes := (CNF.eval_eq_true_iff ..).mp model p.2 member
      have eq : p.2.eval c = p.2.eval b := Clause.eval_congr (fun l used => ite_eq_right (outside p h l used))
      simp [Clause.eval_cons,eq,yes]
    · have hit : p.1.eval c = true :=
        (Literal.eval_eq_true_iff ..).mpr (agrees.trans ((Literal.eval_eq_true_iff ..).mp on))
      simp [Clause.eval_cons,hit]
  cases solve : TwoSAT.solve (payload ps)
  · have dead : ¬ (payload ps).Satisfiable := by
      intro live
      exact Bool.false_ne_true (solve.symm.trans ((TwoSAT.solve_eq_true_iff _).mpr ⟨payload_binary shape,live⟩))
    have showGuard : (summary ps).eval a = true ↔ (guards ps).eval a = true := by
      simp [summary,solve,CNF.eval_cons]
    rw [showGuard]
    constructor
    · intro good
      obtain ⟨l,h,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
      have flag : l.eval a = true := (Literal.eval_eq_true_iff ..).mpr yes
      have strict : ((guards ps).filter (fun l => !l.eval a)).length < (guards ps).length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨l,h,by simp [flag]⟩
      obtain ⟨b,model⟩ := active_sat_of_two shape a (by omega)
      exact extend b model
    · rintro ⟨b,model,agree⟩
      apply Bool.eq_true_of_not_eq_false
      intro off
      apply dead
      refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r used
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp used
      have here : p.1 ∈ guards ps := List.mem_dedup.mpr (List.mem_map_of_mem h)
      have no : a p.1.1 ≠ p.1.2 := by
        intro yes
        exact Bool.false_ne_true (off.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨p.1,here,yes⟩))
      have offB : p.1.eval b = false := Bool.eq_false_iff.mpr (fun yes =>
        no ((agree p.1.1 (head p h)).symm.trans ((Literal.eval_eq_true_iff ..).mp yes)))
      have row := (CNF.eval_eq_true_iff ..).mp model (p.1 :: p.2) (List.mem_map_of_mem h)
      simpa [Clause.eval_cons,offB] using row
  · obtain ⟨b,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp solve).2
    have activePart : active ps a ⊆ payload ps := fun _ h => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (List.mem_filter.mp hp).1
    exact ⟨fun _ => extend b (model_subset activePart model),fun _ => by simp [summary,solve]⟩

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
