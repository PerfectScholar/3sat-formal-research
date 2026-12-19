import ResidualPhaseRelativeBorderGuardObstruction

/-! A binary core entails the dense links, although each link has three distinct variables. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction

open Cslib.Logic.PL Cslib.Complexity
open HullSplit (row repeated)
open Obstruction (mem_repeated row_group binary_width absorb_keeps)

def guards (n : Nat) : List Nat := [3*n,3*n+1,3*n+2,3*n+3,3*n+4,3*n+5]

def witness (n : Nat) : Nat := 3*n+6

def labelCount (n : Nat) : Nat := 3*n+7

theorem mem_guards {n v : Nat} : v ∈ guards n ↔ 3*n ≤ v ∧ v < 3*n+6 := by
  simp only [guards,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem guardsNodup (n : Nat) : (guards n).Nodup := by
  simp [guards]

theorem guard_away {n h i : Nat} (guard : h ∈ guards n) (hi : i < n) : h/3 ≠ i := by
  have gl := (mem_guards.mp guard).1
  omega

theorem fresh_guard (n : Nat) (stops : List Nat) (small : stops.length ≤ 5) : ∃ h ∈ guards n, h ∉ stops := by
  by_contra! all
  have sub : (guards n).toFinset ⊆ stops.toFinset := fun h hh =>
    List.mem_toFinset.mpr (all _ (List.mem_toFinset.mp hh))
  have count := (Finset.card_le_card sub).trans (List.toFinset_card_le stops)
  rw [List.toFinset_card_of_nodup (guardsNodup n)] at count
  change 6 ≤ stops.length at count
  omega

def gateRow (n h : Nat) (b : Bool) : Clause Nat := [(h,true),(witness n,b)]

def gates (n : Nat) : CNF Nat := (guards n).flatMap fun h => [gateRow n h true,gateRow n h false]

def link (h u v : Nat) : Clause Nat := [(h,true),(u,true),(v,true)]

def links (n : Nat) : CNF Nat := (guards n).flatMap fun h =>
  (List.range (labelCount n)).flatMap fun u =>
    ((List.range (labelCount n)).filter fun v => (u != h) && (v != h) && (v != u)).map (link h u)

def base (n : Nat) : CNF Nat := repeated n ++ gates n

def padded (n : Nat) : CNF Nat := base n ++ links n

theorem mem_gates {n : Nat} {r : Clause Nat} : r ∈ gates n ↔ ∃ h ∈ guards n, ∃ b : Bool, r = gateRow n h b := by
  constructor
  · intro found
    obtain ⟨h,hh,entry⟩ := List.mem_flatMap.mp found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at entry
    exact entry.elim (fun eq => ⟨h,hh,true,eq⟩) (fun eq => ⟨h,hh,false,eq⟩)
  · rintro ⟨h,hh,b,rfl⟩
    exact List.mem_flatMap.mpr ⟨h,hh,by cases b <;> simp⟩

theorem mem_links {n : Nat} {r : Clause Nat} : r ∈ links n ↔
    ∃ h ∈ guards n, ∃ u < labelCount n, ∃ v < labelCount n, u ≠ h ∧ v ≠ h ∧ v ≠ u ∧ r = link h u v := by
  simp only [links,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨h,hh,u,hu,v,⟨hv,⟨uh,vh⟩,vu⟩,eq⟩
    exact ⟨h,hh,u,hu,v,hv,uh,vh,vu,eq.symm⟩
  · rintro ⟨h,hh,u,hu,v,hv,uh,vh,vu,eq⟩
    exact ⟨h,hh,u,hu,v,⟨hv,⟨uh,vh⟩,vu⟩,eq.symm⟩

theorem padded_gate {n h : Nat} (inGuard : h ∈ guards n) (b : Bool) : gateRow n h b ∈ padded n :=
  List.mem_append_left _ (List.mem_append_right _ (mem_gates.mpr ⟨h,inGuard,b,rfl⟩))

theorem padded_link {n h u v : Nat} (inGuard : h ∈ guards n) (uLive : u < labelCount n) (vLive : v < labelCount n)
    (uh : u ≠ h) (vh : v ≠ h) (vu : v ≠ u) : link h u v ∈ padded n :=
  List.mem_append_right _ (mem_links.mpr ⟨h,inGuard,u,uLive,v,vLive,uh,vh,vu,rfl⟩)

private theorem row_under {n i : Nat} (hi : i < n) {b : Bool} {l : Literal Nat} (seen : l ∈ row i b) : l.1 < 3*n := by
  have grp := row_group seen
  omega

theorem positive_guards (n : Nat) : ∀ r ∈ padded n, ∀ l ∈ r, l.1 ∈ guards n → l.2 = true := by
  intro r hr l hl h
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,hi,b,rfl⟩ := mem_repeated.mp old
      have small := row_under hi hl
      have wide := (mem_guards.mp h).1
      omega
    · obtain ⟨v,hv,b,rfl⟩ := mem_gates.mp gate
      simp only [gateRow,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · rfl
      · have wide := (mem_guards.mp h).2
        simp [witness] at wide
  · obtain ⟨v,_,u,_,w,_,_,_,_,rfl⟩ := mem_links.mp outer
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl

theorem gates_force {n h : Nat} {f : CNF Nat} {a : Nat → Bool}
    (left : gateRow n h true ∈ f) (right : gateRow n h false ∈ f) (model : f.eval a = true) : a h = true := by
  have yes := (CNF.eval_eq_true_iff ..).mp model _ left
  have no := (CNF.eval_eq_true_iff ..).mp model _ right
  cases bh : a h <;> simp_all [gateRow,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem model_guards {n : Nat} {a : Nat → Bool} (model : (padded n).eval a = true) (h : Nat) (on : h ∈ guards n) : a h = true :=
  gates_force (padded_gate on true) (padded_gate on false) model

theorem padded_sat (n : Nat) : (padded n).Satisfiable := by
  obtain ⟨a,yes⟩ := (HullSplit.solve_exact (HullSplit.repeated_solved n)).mp rfl
  let extended (v : Nat) := if v ∈ guards n then true else a v
  refine ⟨extended,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨l,hl,hs⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r old)
      obtain ⟨i,hi,_,rfl⟩ := mem_repeated.mp old
      have off : l.1 ∉ guards n := fun h => (Nat.not_le_of_gt (row_under hi hl)) (mem_guards.mp h).1
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [extended,off] using hs⟩
    · obtain ⟨h,hh,b,rfl⟩ := mem_gates.mp gate
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(h,true),List.mem_cons_self,by simp [extended,hh]⟩
  · obtain ⟨h,hh,u,_,v,_,_,_,_,rfl⟩ := mem_links.mp outer
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(h,true),List.mem_cons_self,by simp [extended,hh]⟩

theorem padded_scope {n v : Nat} (live : v ∈ (padded n).distinctVars) : v < labelCount n := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,hi,s,rfl⟩ := mem_repeated.mp old
      have h := row_under hi lit
      unfold labelCount
      omega
    · obtain ⟨h,hh,s,rfl⟩ := mem_gates.mp gate
      have small := (mem_guards.mp hh).2
      simp only [gateRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
      rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> dsimp [labelCount,witness] <;> omega
  · obtain ⟨h,hh,u,hu,v',hv,_,_,_,rfl⟩ := mem_links.mp outer
    have guardBound : h < labelCount n := by
      have small := (mem_guards.mp hh).2
      unfold labelCount
      omega
    simp only [link,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
    rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption

theorem padded_active {n v : Nat} (live : v < labelCount n) : v ∈ (padded n).distinctVars := by
  let u := if v = 0 then 1 else 0
  have hdiff : v ≠ u := by
    unfold u
    split <;> omega
  have small : u < labelCount n := by unfold u labelCount; split <;> omega
  obtain ⟨h,hg,fresh⟩ := fresh_guard n [u,v] (by change 2 ≤ 5; decide)
  have uoff : u ≠ h := fun eq => fresh (by simp [eq])
  have voff : v ≠ h := fun eq => fresh (by simp [eq])
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,padded_link hg small live uoff voff hdiff,true,by simp [link]⟩)

theorem padded_protected {n i : Nat} (hi : i < n) : Protected (guards n) i (padded n) := by
  have member (b : Bool) : row i b ∈ padded n :=
    List.mem_append_left _ (List.mem_append_left _ (mem_repeated.mpr ⟨i,hi,b,rfl⟩))
  refine ⟨member true,member false,fun _ h => guard_away h hi,positive_guards n,?_⟩
  intro r hr
  rintro ⟨l,hl,inGroup⟩
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨j,_,b,rfl⟩ := mem_repeated.mp old
      have eq := (row_group hl).symm.trans inGroup
      subst j
      cases b <;> simp
    · obtain ⟨h,hg,b,rfl⟩ := mem_gates.mp gate
      have lower := (mem_guards.mp hg).1
      simp only [gateRow,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> dsimp [witness] at inGroup <;> omega
  · obtain ⟨h,hg,u,_,v,_,_,_,_,rfl⟩ := mem_links.mp outer
    exact Or.inr (Or.inr ⟨h,hg,List.mem_cons_self⟩)

theorem unique_width (n : Nat) : ∀ r ∈ padded n, r.length ≤ 3 ∧ (r.map Prod.fst).Nodup := by
  intro r hr
  rcases List.mem_append.mp hr with core | outer
  · rcases List.mem_append.mp core with old | gate
    · obtain ⟨i,_,b,rfl⟩ := mem_repeated.mp old
      simp [row]
    · obtain ⟨h,hg,b,rfl⟩ := mem_gates.mp gate
      have diff : h ≠ witness n := fun eq => by
        have lt := (mem_guards.mp hg).2
        rw [eq] at lt
        simp [witness] at lt
      simp [gateRow,diff]
  · obtain ⟨h,_,u,_,v,_,uh,vh,vu,rfl⟩ := mem_links.mp outer
    simp [link,Ne.symm uh,Ne.symm vh,Ne.symm vu]

theorem strip_fixed (n : Nat) : Obstruction.strip (padded n) = padded n := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply (Unate.consistent_spec r).mpr
  intro l hl flip
  have unique := (unique_width n r hr).2
  have equal : l = Unate.flip l := List.inj_on_of_nodup_map unique hl flip rfl
  rcases l with ⟨v,b⟩
  cases b <;> cases equal

end CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction
