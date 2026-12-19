import ResidualNeighborhoodSingletonBarrier
import ResidualThreeBoundaryNeutralPadding

/-! Signed vertex stars of a cubic bipartite incidence graph on fourteen vertices. -/
namespace CanonicalResidual.TwoTerminal.IncidenceCell

open Cslib.Logic.PL AutarkyWidth
open DistinctSupports (support)

def table : CNF Nat :=
  [[(0,true),(1,true),(3,true)],
   [(2,true),(4,true),(5,true)],
   [(8,true),(7,true),(6,true)],
   [(9,true),(10,true),(11,true)],
   [(12,true),(13,true),(14,true)],
   [(15,true),(16,true),(17,true)],
   [(18,true),(19,true),(20,true)],
   [(0,false),(19,false),(14,false)],
   [(2,false),(1,false),(17,false)],
   [(8,false),(4,false),(20,false)],
   [(9,false),(7,false),(3,false)],
   [(12,false),(10,false),(5,false)],
   [(15,false),(13,false),(6,false)],
   [(18,false),(16,false),(11,false)]]

theorem table_linear : HornPair.LinearThree table := by
  unfold HornPair.LinearThree
  decide +kernel

theorem range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (hl : l ∈ r) : l.1 < 21 := by
  have check : table.all (fun row => row.all (fun lit => decide (lit.1 < 21))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check r hr) l hl)

theorem active {k : Nat} (hk : k < 21) : k ∈ table.vars := by
  have check : (List.range 21).all (fun k => table.vars.contains k) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp check k (List.mem_range.mpr hk))

theorem extends_ports (first middle last : Bool) : table.eval (fun v =>
    if v = 0 then first else if v = 2 then middle else if v = 8 then last else v % 3 == 1) = true := by
  cases first <;> cases middle <;> cases last <;> decide +kernel

def containsName (r : Clause Nat) (x : Nat) : Bool := r.any (fun l => l.1 == x)

theorem containsName_exact {r : Clause Nat} {x : Nat} :
    containsName r x = true ↔ ∃ bit : Bool,(x,bit) ∈ r := by
  unfold containsName
  constructor
  · intro result
    obtain ⟨⟨v,b⟩,used,same⟩ := List.any_eq_true.mp result
    change (v == x) = true at same
    have eq := beq_iff_eq.mp same
    subst v
    exact ⟨b,used⟩
  · rintro ⟨b,hb⟩
    exact List.any_eq_true.mpr ⟨(x,b),hb,by simp⟩

def adjacent (u v : Nat) : Bool := table.any (fun r => containsName r u && containsName r v)

theorem adjacent_exact {u v : Nat} : adjacent u v = true ↔
    ∃ r ∈ table,(∃ a : Bool,(u,a) ∈ r) ∧ (∃ b : Bool,(v,b) ∈ r) := by
  simp only [adjacent,List.any_eq_true,Bool.and_eq_true,containsName_exact]

theorem escapes {u v : Nat} (hu : u < 21) (hv : v < 21)
    (near : adjacent u v = true) (ne : u ≠ v) :
    ∃ row ∈ table,(∃ bit : Bool,(v,bit) ∈ row) ∧ ∃ l ∈ row,adjacent u l.1 = false := by
  have check : (List.range 21).all (fun x => (List.range 21).all (fun y =>
      (x == y) || !(adjacent x y) || table.any
        (fun row => containsName row y && row.any (fun l => !(adjacent x l.1))))) = true := by
    decide +kernel
  have checked := List.all_eq_true.mp (List.all_eq_true.mp check u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
  have found : table.any (fun row => containsName row v && row.any (fun l => !(adjacent u l.1))) = true := by
    simpa [ne,near] using checked
  obtain ⟨row,hr,both⟩ := List.any_eq_true.mp found
  obtain ⟨has,off⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨l,hl,no⟩ := List.any_eq_true.mp off
  exact ⟨row,hr,containsName_exact.mp has,l,hl,by simpa only [Bool.not_eq_true'] using no⟩

theorem private_neighbor {v : Nat} (hv : v < 21) :
    ∃ row ∈ table,(∃ bit : Bool,(v,bit) ∈ row) ∧
      ∃ l ∈ row, ¬ ThreeBoundaryPadding.exposed l.1 := by
  have check : (List.range 21).all (fun v => table.any (fun r => containsName r v &&
      r.any (fun l => decide (¬ ThreeBoundaryPadding.exposed l.1)))) = true := by decide +kernel
  obtain ⟨row,used,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp check v (List.mem_range.mpr hv))
  obtain ⟨near,somePrivate⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨l,hl,priv⟩ := List.any_eq_true.mp somePrivate
  exact ⟨row,used,containsName_exact.mp near,l,hl,of_decide_eq_true priv⟩

private def offer (x : Nat) (sign : Bool) : Clause Nat :=
  (table.find? (fun r => r.contains (x,sign))).getD []

private def tail (x : Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => l.1 != x)

theorem opposite_rows {k : Nat} (hk : k < 21) :
    ∃ p ∈ table,∃ q ∈ table,∃ r s : Clause Nat,
      p.Perm ((k,true) :: r) ∧ q.Perm ((k,false) :: s) ∧
      (∀ l ∈ r ++ s,l.1 ≠ k) ∧
      (∀ l ∈ r ++ s,∀ m ∈ r ++ s,l.1 = m.1 → l.2 = m.2) := by
  have check : (List.range 21).all (fun v =>
      let p := offer v true
      let q := offer v false
      let r := tail v p
      let s := tail v q
      decide (p ∈ table ∧ q ∈ table ∧ p.Perm ((v,true) :: r) ∧ q.Perm ((v,false) :: s)) &&
        (r ++ s).all (fun l => (l.1 != v) && (r ++ s).all (fun m => (l.1 != m.1) || (l.2 == m.2)))) = true := by
    decide +kernel
  obtain ⟨rows,signs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check k (List.mem_range.mpr hk))
  obtain ⟨pos,neg,hp,hq⟩ := of_decide_eq_true rows
  refine ⟨offer k true,pos,offer k false,neg,_,_,hp,hq,?_,?_⟩
  · intro l hl
    simpa using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp signs l hl)).1
  · intro l hl m hm eq
    have second := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp signs l hl)).2
    simpa [eq] using List.all_eq_true.mp second m hm

theorem balanced {v : Nat} (hv : v < 21) (b : Bool) :
    AutarkyProfile.occurrences table (v,b) = 1 := by
  have check : (List.range 21).all (fun k => (AutarkyProfile.occurrences table (k,false) == 1) &&
      (AutarkyProfile.occurrences table (k,true) == 1)) = true := by decide +kernel
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check v (List.mem_range.mpr hv))
  cases b
  · exact beq_iff_eq.mp pair.1
  · exact beq_iff_eq.mp pair.2

theorem uniform_empty (b : Bool) : UniformAutarky.greatest table b = [] := by
  cases b <;> decide +kernel

end CanonicalResidual.TwoTerminal.IncidenceCell
