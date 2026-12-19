import ResidualNeighborhoodFreeBatch

/-! A fixed point for every boundary width and interior capacity under single-neighborhood discovery. -/
namespace CanonicalResidual.TwoTerminal.NeighborhoodBatch

open Cslib.Logic.PL
open OneTerminalBatch (Free)

theorem opposite_forcing_rows {f : CNF Nat} {x : Nat} {p q r s : Clause Nat}
    (pos : p ∈ f) (neg : q ∈ f) (pLayout : p.Perm ((x,true) :: r))
    (qLayout : q.Perm ((x,false) :: s))
    (away : ∀ l ∈ r ++ s,l.1 ≠ x)
    (consistent : ∀ l ∈ r ++ s,∀ m ∈ r ++ s,l.1 = m.1 → l.2 = m.2) :
    ¬ Free f [x] := by
  let ext (v : Nat) := (r ++ s).any (fun l => l.1 == v && !l.2)
  intro free
  obtain ⟨b,agrees,model⟩ := free ext
  have noExternal (l : Literal Nat) (hl : l ∈ r ++ s) : l.eval b = false := by
    have eq : b l.1 = ext l.1 := agrees _ (by simpa using away l hl)
    have selected : ext l.1 = !l.2 := by
      obtain ⟨v,bit⟩ := l
      cases bit
      · apply List.any_eq_true.mpr
        exact ⟨(v,false),hl,by simp⟩
      · apply Bool.eq_false_iff.mpr
        intro found
        obtain ⟨m,hm,flags⟩ := List.any_eq_true.mp found
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp flags
        have eq := consistent _ hl _ hm (beq_iff_eq.mp a).symm
        simp [← eq] at b
    rw [Literal.eval,eq,selected]
    cases l.2 <;> decide
  have forces (bit : Bool) (row tail : Clause Nat) (used : row ∈ f)
      (layout : row.Perm ((x,bit) :: tail)) (included : tail ⊆ r ++ s) : b x = bit := by
    have localRow : row ∈ localRows f [x] :=
      mem_local.mpr ⟨used,(x,bit),layout.mem_iff.mpr (by simp),by simp⟩
    have accepted := (CNF.eval_eq_true_iff ..).mp model _ localRow
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp accepted
    rcases List.mem_cons.mp (layout.mem_iff.mp hl) with rfl | side
    · simpa [Literal.eval] using value
    · have litTrue : l.eval b = true := by simp [Literal.eval,value]
      rw [noExternal l (included side)] at litTrue
      contradiction
  have a := forces true p r pos pLayout (fun _ h => List.mem_append_left _ h)
  have b := forces false q s neg qLayout (fun _ h => List.mem_append_right _ h)
  rw [a] at b
  contradiction

theorem candidate_singleton {f : CNF Nat} {x : Nat}
    (active : x ∈ f.distinctVars)
    (escapes : ∀ v ∈ footprint f x, v ≠ x → v ∈ leaving f (footprint f x)) :
    (region f (footprint f x)).2 = [x] := by
  have seen : x ∈ footprint f x := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨hr,_,hl,by simp⟩,b,hl⟩)
  have keeps : x ∉ leaving f (footprint f x) := by
    intro outside
    obtain ⟨r,hr,⟨b,hit⟩,l,hl,no⟩ := mem_leaving.mp outside
    have localRow : r ∈ localRows f [x] := mem_local.mpr ⟨hr,(x,b),hit,by simp⟩
    exact no (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,localRow,l.2,by simpa using hl⟩))
  have on : x ∈ (region f (footprint f x)).2 := by simp [region,seen,keeps]
  have all {v : Nat} (hv : v ∈ (region f (footprint f x)).2) : v = x := by
    have site : v ∈ footprint f x := (List.mem_filter.mp hv).1
    have no : v ∉ leaving f (footprint f x) := by simpa [region] using (List.mem_filter.mp hv).2
    exact Classical.byContradiction (fun h => no (escapes v site h))
  have nd : (region f (footprint f x)).2.Nodup := (CNF.nodup_distinctVars _).filter _
  obtain ⟨v,rest,eq⟩ := List.exists_cons_of_ne_nil (l := (region f (footprint f x)).2)
    (fun h => by simp [h] at on)
  have value : v = x := all (by rw [eq]; simp)
  subst v
  rw [eq] at nd
  have outside := (List.nodup_cons.mp nd).1
  have empty : rest = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy => by
    have atY := all (by rw [eq]; exact List.mem_cons_of_mem _ hy)
    exact outside (atY ▸ hy))
  rw [eq,empty]

theorem neighborhood_fixed_all_widths (f : CNF Nat)
    (escapes : ∀ x ∈ f.distinctVars,∀ v ∈ footprint f x,v ≠ x → v ∈ leaving f (footprint f x))
    (obstruction : ∀ x ∈ f.distinctVars, ¬ Free f [x]) (width cap : Nat) :
    run width cap f = f := by
  have empty : selected width cap f = [] := List.eq_nil_iff_forall_not_mem.mpr (fun q h => by
    obtain ⟨found,yes⟩ := List.mem_filter.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
    have free := check_free (region_closed f (footprint f x)) yes
    rw [candidate_singleton hx (escapes x hx)] at free
    exact obstruction x hx free)
  rw [run,empty]
  simp [outsideRows,touches]

def grid : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)],[(6,true),(7,true),(8,true)],
    [(0,false),(3,false),(6,false)],[(1,false),(4,false),(7,false)],[(2,false),(5,false),(8,false)]]

private def positive (x : Nat) : Clause Nat := grid[x / 3]!
private def negative (x : Nat) : Clause Nat := grid[3 + x % 3]!
private def rest (x : Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => l.1 != x)

private theorem grid_active {x : Nat} (hx : x ∈ grid.distinctVars) : x < 9 := by
  have eq : grid.distinctVars.toFinset = Finset.range 9 := by decide +kernel
  exact Finset.mem_range.mp (eq ▸ List.mem_toFinset.mpr hx)

private theorem grid_obstructs {x : Nat} (hx : x ∈ grid.distinctVars) : ¬ Free grid [x] := by
  have fit := grid_active hx
  have localCheck : (List.range 9).all (fun v =>
      let p := positive v
      let q := negative v
      let r := rest v p
      let s := rest v q
      decide (p ∈ grid ∧ q ∈ grid ∧ p.Perm ((v,true) :: r) ∧ q.Perm ((v,false) :: s)) &&
        (r ++ s).all (fun l => (l.1 != v) && (r ++ s).all (fun m => (l.1 != m.1) || (l.2 == m.2)))) = true := by
    decide +kernel
  obtain ⟨rows,signs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp localCheck x (List.mem_range.mpr fit))
  obtain ⟨pos,neg,hp,hq⟩ := of_decide_eq_true rows
  apply opposite_forcing_rows pos neg hp hq
  · intro l hl
    have first := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp signs l hl)).1
    simpa using first
  · intro l hl m hm eq
    have second := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp signs l hl)).2
    simpa [eq] using List.all_eq_true.mp second m hm

theorem grid_fixed (width cap : Nat) : run width cap grid = grid := by
  apply neighborhood_fixed_all_widths grid _ (fun _ hx => grid_obstructs hx)
  intro x hx v hv ne
  have leads : (List.range 9).all (fun u => (footprint grid u).all (fun y =>
      (y == u) || (leaving grid (footprint grid u)).contains y)) = true := by decide +kernel
  have selected := List.all_eq_true.mp (List.all_eq_true.mp leads x (List.mem_range.mpr (grid_active hx))) v hv
  simpa [ne] using selected

theorem grid_satisfiable : grid.Satisfiable := by
  refine ⟨fun v => v == 0 || v == 4 || v == 8,?_⟩
  decide +kernel

theorem grid_three_extends (first middle last : Bool) : grid.eval (fun v =>
    if v = 0 then first else if v = 4 then middle else if v = 8 then last else
      (v == 1) || (v == 5) || (v == 6)) = true := by
  cases first <;> cases middle <;> cases last <;> decide +kernel

end CanonicalResidual.TwoTerminal.NeighborhoodBatch
