import ResidualUnitBankAdaptiveSharedGateTripartitePadding
import ResidualUnitBankAdaptiveSharedGateLinearFork

/-! Two rows of either sign survive removing a pivot's other selected names.
Their disjoint tails give the two signed witnesses for every block. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open LocalWitness (Fork HasDisjointForks fork_of_homogeneous_pair fixed_of_disjoint_forks)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear)

set_option maxHeartbeats 2100000

private theorem name_of_literal {r : Clause Nat} {l : Lit} (used : l ∈ r) : l.1 ∈ support r :=
  support_mem.mpr ⟨l,used,rfl⟩

private theorem shared_only_pivot {f : CNF Nat} (linear : HornPair.LinearThree f)
    {p q : Clause Nat} (hp : p ∈ f) (hq : q ∈ f) (different : p ≠ q) {v w : Nat}
    (vp : v ∈ support p) (vq : v ∈ support q) (wp : w ∈ support p) (wq : w ∈ support q) : w = v :=
  Finset.card_le_one.mp (linear.2 p hp q hq different) w (Finset.mem_inter.mpr ⟨wp,wq⟩)
    v (Finset.mem_inter.mpr ⟨vp,vq⟩)

private theorem two_avoiding_rows {f : CNF Nat} (linear : HornPair.LinearThree f)
    {v : Nat} {b : Bool} (enough : 4 ≤ (incident f v b).card) {off : Finset Nat} (small : off.card ≤ 2)
    (pivotOut : v ∉ off) :
    ∃ p ∈ incident f v b, ∃ q ∈ incident f v b, p ≠ q ∧ Disjoint (support p) off ∧ Disjoint (support q) off := by
  classical
  let stays (r : Clause Nat) : Prop := Disjoint (support r) off
  let good := (incident f v b).filter stays
  let bad := (incident f v b).filter fun r => ¬ stays r
  have blocked (r : Clause Nat) (hr : r ∈ bad) : ∃ w ∈ support r, w ∈ off := by
    by_contra no
    exact (Finset.mem_filter.mp hr).2 (Finset.disjoint_left.mpr fun w hw hb => no ⟨w,hw,hb⟩)
  let pickName (r : Clause Nat) : Nat := if hr : r ∈ bad then (blocked r hr).choose else v
  have picked (r : Clause Nat) (hr : r ∈ bad) : pickName r ∈ support r ∧ pickName r ∈ off := by
    simpa [pickName,hr] using (blocked r hr).choose_spec
  have badSmall : bad.card ≤ off.card := by
    apply Finset.card_le_card_of_injOn pickName (fun r hr => (picked r hr).2)
    intro p hp q hq same
    by_contra different
    obtain ⟨pl,pp⟩ := mem_incident.mp (Finset.mem_filter.mp hp).1
    obtain ⟨ql,qp⟩ := mem_incident.mp (Finset.mem_filter.mp hq).1
    have atPivot := shared_only_pivot linear pl ql different (name_of_literal pp) (name_of_literal qp)
      (picked p hp).1 (same.symm ▸ (picked q hq).1)
    change pickName p = v at atPivot
    apply pivotOut
    rw [← atPivot]
    exact (picked p hp).2
  have part : good.card + bad.card = (incident f v b).card :=
    Finset.card_filter_add_card_filter_not stays
  have two : 1 < good.card := by omega
  obtain ⟨p,hp,q,hq,apart⟩ := Finset.one_lt_card.mp two
  exact ⟨p,(Finset.mem_filter.mp hp).1,q,(Finset.mem_filter.mp hq).1,apart,
    (Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hq).2⟩

private structure Petal (v : Nat) (s : List Nat) (x : Nat) (b : Bool) where
  parent : Clause Nat
  tail : Clause Nat
  listed : parent ∈ gadget v
  perm : parent.Perm ((x,b) :: tail)
  avoids : ∀ l ∈ tail, l.1 ∉ s

private theorem gadget_linear (v : Nat) : HornPair.LinearThree (gadget v) :=
  relabel_linear table_linear (address_injective v)

private theorem unique_names {f : CNF Nat} (linear : HornPair.LinearThree f) {r : Clause Nat} (hr : r ∈ f) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨len,size⟩ := linear.1 r hr
  have equal : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    change (support r).card = (r.map Prod.fst).length
    simpa only [List.length_map,len] using size
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp equal

private theorem Petal.in_parent {v : Nat} {s : List Nat} {x : Nat} {b : Bool} (p : Petal v s x b)
    {l : Lit} (hl : l ∈ p.tail) : l ∈ p.parent :=
  p.perm.mem_iff.mpr (List.mem_cons_of_mem _ hl)

private theorem Petal.pivot {v : Nat} {s : List Nat} {x : Nat} {b : Bool} (p : Petal v s x b) :
    (x,b) ∈ p.parent := p.perm.mem_iff.mpr List.mem_cons_self

private theorem Petal.width {v : Nat} {s : List Nat} {x : Nat} {b : Bool} (p : Petal v s x b) :
    p.tail.length = 2 := by
  have len := (gadget_linear v).1 p.parent p.listed |>.1
  have perm := p.perm.length_eq
  simp only [List.length_cons] at perm
  omega

private theorem Petal.sign {v : Nat} {s : List Nat} {x : Nat} {b : Bool} (p : Petal v s x b)
    {l : Lit} (hl : l ∈ p.tail) : l.2 = b := by
  obtain ⟨color,all⟩ := gadget_homogeneous p.listed
  exact (all l (p.in_parent hl)).trans (all (x,b) p.pivot).symm

private theorem Petal.owned {v : Nat} {s : List Nat} {x : Nat} {b : Bool} (p : Petal v s x b)
    {l : Lit} (hl : l ∈ p.tail) : InBlock v l.1 := gadget_lits p.listed (p.in_parent hl)

private theorem Petal.nodup {v : Nat} {s : List Nat} {x : Nat} {b : Bool} (p : Petal v s x b) :
    (p.tail.map Prod.fst).Nodup := by
  have unique := (p.perm.map Prod.fst).nodup_iff.mp (unique_names (gadget_linear v) p.listed)
  exact (List.nodup_cons.mp unique).2

private theorem Petal.ne_of_opposite {v : Nat} {s : List Nat} {x : Nat} (p : Petal v s x true)
    (n : Petal v s x false) : p.parent ≠ n.parent := by
  intro eq
  obtain ⟨color,all⟩ := gadget_homogeneous p.listed
  exact Bool.noConfusion ((all (x,false) (eq.symm ▸ n.pivot)).trans (all (x,true) p.pivot).symm)

private theorem Petal.disjoint_names {v : Nat} {s : List Nat} {x : Nat} {a b : Bool} (p : Petal v s x a)
    (q : Petal v s x b) (inside : x ∈ s) (different : p.parent ≠ q.parent) :
    List.Disjoint (p.tail.map Prod.fst) (q.tail.map Prod.fst) := by
  intro w hw hq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
  obtain ⟨k,hk,same⟩ := List.mem_map.mp hq
  have only := shared_only_pivot (gadget_linear v) p.listed q.listed different (v := x) (w := l.1)
    (name_of_literal (l := (x,a)) p.pivot) (name_of_literal (l := (x,b)) q.pivot)
    (name_of_literal (p.in_parent hl)) (same ▸ name_of_literal (q.in_parent hk))
  exact p.avoids l hl (only.symm ▸ inside)

private def makePetal {v : Nat} {s : List Nat} {x : Nat} {b : Bool} {r : Clause Nat}
    (listed : r ∈ incident (gadget v) x b) (avoid : Disjoint (support r) (s.toFinset.erase x)) : Petal v s x b := by
  obtain ⟨hr,hx⟩ := mem_incident.mp listed
  let tail := r.erase (x,b)
  have perm : r.Perm ((x,b)::tail) := List.perm_cons_erase hx
  have unique := (perm.map Prod.fst).nodup_iff.mp (unique_names (gadget_linear v) hr)
  refine ⟨r,tail,hr,perm,?_⟩
  intro l hl hs
  have key : l.1 ∈ tail.map Prod.fst := List.mem_map_of_mem hl
  have apart : l.1 ≠ x := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ key)
  have fromRow := name_of_literal (perm.mem_iff.mpr (List.mem_cons_of_mem _ hl))
  exact Finset.disjoint_left.mp avoid fromRow (Finset.mem_erase.mpr ⟨apart,List.mem_toFinset.mpr hs⟩)

private theorem two_petals {v k : Nat} (cap : k < 27) {s : List Nat} (small : s.length ≤ 3)
    (inside : address v k ∈ s) (b : Bool) :
    ∃ p q : Petal v s (address v k) b, p.parent ≠ q.parent := by
  let x := address v k
  let off := s.toFinset.erase x
  have fewer : off.card ≤ 2 := by
    have bound := (List.toFinset_card_le s).trans small
    have erased := Finset.card_erase_add_one (List.mem_toFinset.mpr inside)
    change off.card + 1 = s.toFinset.card at erased
    omega
  have enough : 4 ≤ (incident (gadget v) x b).card := by simpa [x,gadget_degree cap b] using (show 4 ≤ if b then 4 else 5 by cases b <;> decide)
  obtain ⟨p,hp,q,hq,apart,offP,offQ⟩ := two_avoiding_rows (gadget_linear v) enough fewer
    (show x ∉ off from Finset.notMem_erase _ _)
  exact ⟨makePetal hp offP,makePetal hq offQ,apart⟩

private theorem pair_fork {f : CNF Nat} (linear : HornPair.LinearThree f) {v : Nat} (live : v ∈ f.distinctVars)
    {s : List Nat} (small : s.length ≤ 3) {x : Nat} (inside : x ∈ s)
    (p : Petal v s x true) (n : Petal v s x false) : Fork (pad f) s x p.tail n.tail := by
  have away (l : Lit) (used : l ∈ p.tail ++ n.tail) : l.1 ∉ s :=
    (List.mem_append.mp used).elim (p.avoids l) (n.avoids l)
  have unique : ((p.tail ++ n.tail).map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨p.nodup,n.nodup,?_⟩
    intro u hu w hw eq
    subst w
    exact p.disjoint_names n inside (p.ne_of_opposite n) hu hw
  have atBlock (l : Lit) (used : l ∈ p.tail ++ n.tail) : InBlock v l.1 :=
    (List.mem_append.mp used).elim p.owned n.owned
  exact fork_of_homogeneous_pair (pad_linear linear) small inside away unique (gadget_in_pad live p.listed) p.perm
    (gadget_in_pad live n.listed) n.perm (fun _ h => p.sign h) (fun _ h => n.sign h)
    (fun _ hq _ hl _ hk h₁ h₂ => same_sign_in_block linear hq hl hk (atBlock _ h₁) (atBlock _ h₂))

theorem pad_forks {f : CNF Nat} (linear : HornPair.LinearThree f) {s : List Nat}
    (listed : s ∈ ScopeWindow.catalogue (pad f)) : HasDisjointForks (pad f) s := by
  obtain ⟨nonempty,small,_,live⟩ := ScopeWindow.candidate_shape listed
  obtain ⟨x,inside⟩ := List.exists_mem_of_ne_nil s nonempty
  obtain ⟨v,hv,k,bound,rfl⟩ := owner (CNF.mem_distinctVars.mp (live inside))
  obtain ⟨p,q,posApart⟩ := two_petals bound small inside true
  obtain ⟨n,m,negApart⟩ := two_petals bound small inside false
  have disjoint : List.Disjoint (p.tail ++ n.tail) (q.tail ++ m.tail) := by
    intro l hl hk
    rcases List.mem_append.mp hl with pos | neg <;> rcases List.mem_append.mp hk with alsoPos | alsoNeg
    · exact p.disjoint_names q inside posApart (List.mem_map_of_mem pos) (List.mem_map_of_mem alsoPos)
    · exact Bool.noConfusion ((m.sign alsoNeg).symm.trans (p.sign pos))
    · exact Bool.noConfusion ((n.sign neg).symm.trans (q.sign alsoPos))
    · exact n.disjoint_names m inside negApart (List.mem_map_of_mem neg) (List.mem_map_of_mem alsoNeg)
  have wide₁ : 3 < (p.tail ++ n.tail).length := by simp [p.width,n.width]
  have wide₂ : 3 < (q.tail ++ m.tail).length := by simp [q.width,m.width]
  exact ⟨address v k,address v k,p.tail,n.tail,q.tail,m.tail,wide₁,wide₂,disjoint,
    pair_fork linear hv small inside p n,pair_fork linear hv small inside q m⟩

theorem padded_width {f : CNF Nat} (linear : HornPair.LinearThree f) : ∀ r ∈ pad f,r.length ≤ 3 :=
  fun r hr => ((pad_linear linear).1 r hr).1.le

theorem step_fixed {f : CNF Nat} (linear : HornPair.LinearThree f) : step (pad f) = pad f :=
  fixed_of_disjoint_forks (padded_width linear) (fun _ => pad_forks linear)

theorem padded_residual {f : CNF Nat} (linear : HornPair.LinearThree f) :
    ScopeWindow.NoWindow (pad f) ∧ SymbolicBlock.NoShortBlock (pad f) ∧ NoPackedBlock (pad f) :=
  (step_fixed_iff (padded_width linear)).mp (step_fixed linear)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite
