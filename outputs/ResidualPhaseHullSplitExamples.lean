import ResidualPhaseHullSplitProjection
import ResidualPhaseHornHullExamples

namespace CanonicalResidual.ProjectionWidth.HullSplit

open Cslib.Logic.PL

private theorem true_of_total {f : CNF Nat} (ok : (solve f).isSome = true)
    (sat : f.Satisfiable) : solve f = some true := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok
  have yes := (solve_exact hb).mpr sat
  simpa only [yes] using hb

theorem all_rows_share_total {f : CNF Nat} {v : Nat} (wide : ∀ r ∈ f, r.length ≤ 3)
    (anchor : ∀ r ∈ f, ∃ l ∈ r, l.1 = v) : (solve f).isSome = true := by
  apply solve_total_of_hits wide
  intro p hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hu)
  obtain ⟨l,hl,name⟩ := anchor r hr
  have inZone := Component.zone_holds_row hr used hl (Component.zone_seed hu)
  exact ⟨v,name ▸ inZone,fun c hc _ => anchor c (TwoTerminal.mem_local.mp hc).1⟩

def previousResidual : CNF Nat :=
  [[(1,true),(7,true),(8,true)],[(1,false),(7,false),(8,false)],[(1,true),(7,true),(2,true)]]

theorem complementary_residual_solved : solve previousResidual = some true := by
  apply true_of_total
  · apply all_rows_share_total (v := 1)
    · intro r hr
      simp only [previousResidual,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    · intro r hr
      simp only [previousResidual,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨(1,true),List.mem_cons_self,rfl⟩
      · exact ⟨(1,false),List.mem_cons_self,rfl⟩
      · exact ⟨(1,true),List.mem_cons_self,rfl⟩
  · exact ⟨fun x => x == 1,rfl⟩

def row (i : Nat) (b : Bool) : Clause Nat := [(3*i,b),(3*i+1,b),(3*i+2,b)]

def repeated (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i => [row i true,row i false]

private theorem repeated_rows {n : Nat} {r : Clause Nat} :
    r ∈ repeated n ↔ ∃ i < n, ∃ b : Bool, r = row i b := by
  constructor
  · intro hr
    obtain ⟨i,hi,seen⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp seen with rfl | other
    · exact ⟨i,List.mem_range.mp hi,true,rfl⟩
    · obtain rfl := List.mem_singleton.mp other
      exact ⟨i,List.mem_range.mp hi,false,rfl⟩
  · rintro ⟨i,hi,b,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp⟩

private theorem row_group {i : Nat} {b : Bool} {l : Literal Nat} (used : l ∈ row i b) :
    l.1 / 3 = i := by
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> omega

private theorem group_link_model (n j : Nat) :
    (Component.links (repeated n)).eval (fun v => decide (v / 3 = j)) = true := by
  let a (v : Nat) := decide (v / 3 = j)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hc
  obtain ⟨l,hl,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨i,_,b,rfl⟩ := repeated_rows.mp hr
  have inRow : l ∈ row i b := List.mem_cons_of_mem (3*i,b) hl
  have head : ((row i b).headD (0,false)).1 / 3 = i := by
    change 3*i/3 = i
    omega
  have yes : (Component.equalityRows ((row i b).headD (0,false)).1 l.1).eval a = true :=
    (Component.equalityRows_eval ..).mpr (by simp only [a,head,row_group inRow])
  exact (CNF.eval_eq_true_iff ..).mp yes c seen

private theorem zone_group {n u v : Nat} (hv : v ∈ Component.zone (repeated n) (Component.links (repeated n)) u) :
    v / 3 = u / 3 := by
  have same := (Component.zone_mem.mp hv).2 _ (group_link_model n (u / 3))
  have one : decide (u / 3 = u / 3) = true := by simp
  exact of_decide_eq_true (same.symm.trans one)

private theorem repeated_piece_has_hit {n : Nat} {p : Piece} (hp : p ∈ pieces (repeated n)) :
    ∃ v ∈ p.1, HitsWide p.2 v := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  obtain ⟨r,hr,bit,seen⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hu)
  obtain ⟨i,_,b,rfl⟩ := repeated_rows.mp hr
  have uGroup : u / 3 = i := row_group seen
  have front : (3*i,b) ∈ row i b := List.mem_cons_self
  have here := Component.zone_holds_row hr seen front (Component.zone_seed hu)
  refine ⟨3*i,here,?_⟩
  intro c hc _
  obtain ⟨src,m,hm,hzone⟩ := TwoTerminal.mem_local.mp hc
  obtain ⟨j,_,s,rfl⟩ := repeated_rows.mp src
  have same : j = i := (row_group hm).symm.trans ((zone_group hzone).trans uGroup)
  subst j
  exact ⟨(3*i,s),List.mem_cons_self,rfl⟩

theorem repeated_solved (n : Nat) : solve (repeated n) = some true := by
  apply true_of_total
  · apply solve_total_of_hits _ (fun _ hp => repeated_piece_has_hit hp)
    intro r hr
    obtain ⟨i,_,b,rfl⟩ := repeated_rows.mp hr
    rfl
  · let a (v : Nat) : Bool := decide (v % 3 = 0)
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨i,_,b,rfl⟩ := repeated_rows.mp hr
    cases b
    · have residue : (3*i+1)%3 = 1 := by omega
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(3*i+1,false),by simp [row],by simp [a,residue]⟩
    · have residue : (3*i)%3 = 0 := by omega
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(3*i,true),by simp [row],by simp [a,residue]⟩

theorem repeated_no_Horn {n : Nat} (nonempty : 0 < n) :
    ¬ PhaseJoin.Cofactor.HornBlock.Orientation.Renamable (repeated n) := by
  exact HornHull.complementary_triples_obstruct_horn
    (show row 0 true ∈ repeated n from repeated_rows.mpr ⟨0,nonempty,true,rfl⟩)
    (show row 0 false ∈ repeated n from repeated_rows.mpr ⟨0,nonempty,false,rfl⟩)

theorem repeated_global_hits {n : Nat} {names : Finset Nat}
    (hits : ∀ r ∈ repeated n, ∃ l ∈ r, l.1 ∈ names) : n ≤ names.card := by
  have sub : Finset.range n ⊆ names.image (· / 3) := by
    intro i hi
    have listed : row i true ∈ repeated n := repeated_rows.mpr ⟨i,Finset.mem_range.mp hi,true,rfl⟩
    obtain ⟨l,hl,chosen⟩ := hits (row i true) listed
    exact Finset.mem_image.mpr ⟨l.1,chosen,row_group hl⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa using bound

theorem repeated_global_assignments {n : Nat} {names : Finset Nat}
    (hits : ∀ r ∈ repeated n, ∃ l ∈ r, l.1 ∈ names) : 2^n ≤ Fintype.card (↥names → Bool) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (repeated_global_hits hits)

theorem repeated_branch_bound (n : Nat) :
    2 * (((pieces (repeated n)).map (fun p => p.1.length)).sum) ≤ 6*n := by
  rw [branch_count]
  have sub : (repeated n).distinctVars ⊆ List.range (3*n) := by
    intro v hv
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    obtain ⟨i,hi,s,rfl⟩ := repeated_rows.mp hr
    have grp : v/3 = i := row_group seen
    exact List.mem_range.mpr (by omega)
  have len := (repeated n).nodup_distinctVars.length_le_of_subset sub
  rw [List.length_range] at len
  omega

end CanonicalResidual.ProjectionWidth.HullSplit
