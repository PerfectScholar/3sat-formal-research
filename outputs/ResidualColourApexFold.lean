import ResidualAffineDemandGroundingNative

/-! An independent apex neighbourhood can lower a colour budget by one. -/
namespace CanonicalResidual.ColourApexFold

open Cslib.Logic.PL Cslib.Complexity

abbrev Edge := Nat × Nat
abbrev Graph := List Nat × List Edge

def adjacent (g : Graph) (x y : Nat) : Bool :=
  g.2.contains (x,y) || g.2.contains (y,x)

def shadows (g : Graph) (apex : Nat) : List Nat := g.1.filter (adjacent g apex)

def base (g : Graph) (apex : Nat) : List Nat :=
  g.1.filter (fun v => (v != apex) && !adjacent g apex v)

def containsLinks (g : Graph) (scope : List Nat) (u t : Nat) : Bool :=
  scope.all fun v => !adjacent g u v || adjacent g t v

def eligible (g : Graph) (apex : Nat) : Bool :=
  let inner := base g apex
  let copies := shadows g apex
  g.1.contains apex && !adjacent g apex apex &&
    (copies.all fun x => copies.all fun y => !adjacent g x y) &&
    (inner.all fun u => copies.any (containsLinks g inner u))

def induce (g : Graph) (kept : List Nat) : Graph :=
  (kept,g.2.filter fun e => kept.contains e.1 && kept.contains e.2)

def reduced (g : Graph) (apex : Nat) : Graph := induce g (base g apex)

def Proper {α : Type} (g : Graph) (a : Nat → α) : Prop :=
  ∀ u ∈ g.1,∀ v ∈ g.1,adjacent g u v = true → a u ≠ a v

def Colourable (g : Graph) (k : Nat) : Prop := ∃ a : Nat → Fin k,Proper g a

theorem adjacent_symm (g : Graph) (u v : Nat) : adjacent g u v = adjacent g v u := by
  simp only [adjacent,Bool.or_comm]

theorem adjacent_iff {g : Graph} {u v : Nat} : adjacent g u v = true ↔ (u,v) ∈ g.2 ∨ (v,u) ∈ g.2 := by
  simp only [adjacent,Bool.or_eq_true_iff,List.contains_iff_mem]

theorem mem_base {g : Graph} {apex v : Nat} :
    v ∈ base g apex ↔ v ∈ g.1 ∧ v ≠ apex ∧ adjacent g apex v = false := by
  simp only [base,List.mem_filter,Bool.and_eq_true_iff,bne_iff_ne,Bool.not_eq_true']

theorem mem_shadows {g : Graph} {apex v : Nat} :
    v ∈ shadows g apex ↔ v ∈ g.1 ∧ adjacent g apex v = true := List.mem_filter

theorem induced_adjacent {g : Graph} {kept : List Nat} {u v : Nat} (hu : u ∈ kept) (hv : v ∈ kept) :
    adjacent (induce g kept) u v = adjacent g u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent_iff,induce,List.mem_filter,Bool.and_eq_true_iff,List.contains_iff_mem,hu,hv,and_true]

theorem contains_links_iff {g : Graph} {scope : List Nat} {u t : Nat} :
    containsLinks g scope u t = true ↔
      ∀ v ∈ scope,adjacent g u v = true → adjacent g t v = true := by
  simp only [containsLinks,List.all_eq_true,Bool.or_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun H v hv yes => (H v hv).resolve_left (fun no => no yes),
    fun H v hv => or_iff_not_imp_left.mpr (fun h => H v hv (not_not.mp h))⟩

theorem eligible_iff {g : Graph} {apex : Nat} : eligible g apex = true ↔
    apex ∈ g.1 ∧ adjacent g apex apex = false ∧
    (∀ x ∈ shadows g apex,∀ y ∈ shadows g apex,adjacent g x y = false) ∧
    (∀ u ∈ base g apex,∃ t ∈ shadows g apex,
      ∀ v ∈ base g apex,adjacent g u v = true → adjacent g t v = true) := by
  simp only [eligible,Bool.and_eq_true_iff,List.contains_iff_mem,Bool.not_eq_true',List.all_eq_true,
    List.any_eq_true,contains_links_iff]
  tauto

def compress {k : Nat} (bad x : Fin (k+1)) (other : x ≠ bad) : Fin k :=
  if h : x.val < bad.val then ⟨x.val,by have := bad.isLt; omega⟩
  else ⟨x.val-1,by
    have ne : x.val ≠ bad.val := fun eq => other (Fin.ext eq)
    have := x.isLt
    omega⟩

theorem compress_ne {k : Nat} {bad x y : Fin (k+1)} (hx : x ≠ bad) (hy : y ≠ bad)
    (different : x ≠ y) : compress bad x hx ≠ compress bad y hy := by
  intro equal
  have value := congrArg Fin.val equal
  have xne : x.val ≠ bad.val := fun eq => hx (Fin.ext eq)
  have yne : y.val ≠ bad.val := fun eq => hy (Fin.ext eq)
  apply different
  apply Fin.ext
  unfold compress at value
  split at value <;> split at value <;> dsimp at value <;> omega

private theorem fold_forward {g : Graph} {apex k : Nat} (positive : 0 < k) (can : eligible g apex = true)
    (larger : Colourable g (k+1)) : Colourable (reduced g apex) k := by
  obtain ⟨a,paint⟩ := larger
  obtain ⟨ha,_,_,cover⟩ := eligible_iff.mp can
  classical
  let bad := a apex
  let rep (u : Nat) (hu : u ∈ base g apex) := Classical.choose (cover u hu)
  have rep_mem (u : Nat) (hu : u ∈ base g apex) : rep u hu ∈ shadows g apex :=
    (Classical.choose_spec (cover u hu)).1
  have rep_edges (u : Nat) (hu : u ∈ base g apex) (v : Nat) (hv : v ∈ base g apex)
      (link : adjacent g u v = true) : adjacent g (rep u hu) v = true :=
    (Classical.choose_spec (cover u hu)).2 v hv link
  let pick (u : Nat) (hu : u ∈ base g apex) := if a u = bad then a (rep u hu) else a u
  have survives (u : Nat) (hu : u ∈ base g apex) : pick u hu ≠ bad := by
    by_cases swap : a u = bad
    · have item := mem_shadows.mp (rep_mem u hu)
      simpa [pick,swap,bad] using (paint apex ha _ item.1 item.2).symm
    · simp [pick,swap]
  let smaller (u : Nat) : Fin k :=
    if hu : u ∈ base g apex then compress bad (pick u hu) (survives u hu) else ⟨0,positive⟩
  refine ⟨smaller,?_⟩
  intro u hu v hv proven
  change u ∈ base g apex at hu
  change v ∈ base g apex at hv
  have link : adjacent g u v = true := by simpa [reduced,induced_adjacent hu hv] using proven
  have uOld := (mem_base.mp hu).1
  have vOld := (mem_base.mp hv).1
  have original := paint u uOld v vOld link
  have distinct : pick u hu ≠ pick v hv := by
    by_cases left : a u = bad <;> by_cases right : a v = bad
    · exact (original (left.trans right.symm)).elim
    · have selected := paint (rep u hu) (mem_shadows.mp (rep_mem u hu)).1 v vOld (rep_edges u hu v hv link)
      simpa [pick,left,right] using selected
    · have reversed : adjacent g v u = true := (adjacent_symm g u v) ▸ link
      have selected := paint (rep v hv) (mem_shadows.mp (rep_mem v hv)).1 u uOld (rep_edges v hv u hu reversed)
      simpa [pick,left,right] using selected.symm
    · simpa [pick,left,right] using original
  simpa only [smaller,dite_eq_left hu,dite_eq_left hv] using compress_ne (survives u hu) (survives v hv) distinct

private theorem fold_backward {g : Graph} {apex k : Nat} (positive : 0 < k) (can : eligible g apex = true)
    (smaller : Colourable (reduced g apex) k) : Colourable g (k+1) := by
  obtain ⟨a,paint⟩ := smaller
  obtain ⟨_,_,independent,_⟩ := eligible_iff.mp can
  let fresh : Fin (k+1) := ⟨k,by omega⟩
  let lifted (x : Nat) : Fin (k+1) :=
    if adjacent g apex x then fresh else if x = apex then ⟨0,by omega⟩ else (a x).castSucc
  have small (x : Nat) (hx : adjacent g apex x = false) : (lifted x).val < k := by
    simp only [lifted,hx,Bool.false_eq_true,ite_false]
    split
    · exact positive
    · exact (a x).isLt
  have opposite (x y : Nat) (hx : adjacent g apex x = true) (hy : adjacent g apex y = false) : lifted x ≠ lifted y := by
    intro same
    have values := congrArg Fin.val same
    have less := small y hy
    have first : lifted x = fresh := by simp [lifted,hx]
    rw [first] at values
    change k = (lifted y).val at values
    omega
  refine ⟨lifted,?_⟩
  intro u hu v hv edge
  cases left : adjacent g apex u <;> cases right : adjacent g apex v
  · have uNot : u ≠ apex := fun eq => Bool.false_ne_true (right.symm.trans (eq ▸ edge))
    have vNot : v ≠ apex := fun eq => Bool.false_ne_true (left.symm.trans (eq ▸ ((adjacent_symm g u v) ▸ edge)))
    have uBase := mem_base.mpr ⟨hu,uNot,left⟩
    have vBase := mem_base.mpr ⟨hv,vNot,right⟩
    have kept : adjacent (reduced g apex) u v = true := by rw [reduced,induced_adjacent uBase vBase,edge]
    have different := paint u uBase v vBase kept
    intro eq
    have values := congrArg Fin.val eq
    apply different
    exact Fin.ext (by simpa [lifted,left,right,uNot,vNot] using values)
  · exact (opposite v u right left).symm
  · exact opposite u v left right
  · exact (Bool.false_ne_true ((independent u (mem_shadows.mpr ⟨hu,left⟩) v (mem_shadows.mpr ⟨hv,right⟩)).symm.trans edge)).elim

theorem drop_colour_exact {g : Graph} {apex k : Nat} (positive : 0 < k) (can : eligible g apex = true) :
    Colourable g (k+1) ↔ Colourable (reduced g apex) k :=
  ⟨fold_forward positive can,fold_backward positive can⟩

theorem drop_strict {g : Graph} {apex : Nat} (can : eligible g apex = true) :
    (reduced g apex).1.length < g.1.length := by
  change (base g apex).length < g.1.length
  exact List.length_filter_lt_length_iff_exists.mpr ⟨apex,(eligible_iff.mp can).1,by simp⟩

def twoEdges (e : Edge) : CNF Nat := [[(e.1,true),(e.2,true)],[(e.1,false),(e.2,false)]]
def twoCNF (g : Graph) : CNF Nat := g.2.flatMap twoEdges

theorem two_cnf_width (g : Graph) : ∀ c ∈ twoCNF g,c.length ≤ 2 := by
  intro c used
  obtain ⟨e,_,yes⟩ := List.mem_flatMap.mp used
  rcases List.mem_pair.mp yes with rfl | rfl <;> exact Nat.le_refl 2

private theorem edge_colour (a : Nat → Bool) (e : Edge) :
    (twoEdges e).eval a = true ↔ a e.1 ≠ a e.2 := by
  cases x : a e.1 <;> cases y : a e.2 <;> simp [twoEdges,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y]

theorem two_cnf_exact {g : Graph} (scope : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1) :
    (twoCNF g).Satisfiable ↔ Colourable g 2 := by
  have evaluates (a : Nat → Bool) : (twoCNF g).eval a = true ↔ Proper g a := by
    constructor
    · intro model u hu v hv related
      rcases adjacent_iff.mp related with edge | edge
      · apply (edge_colour a (u,v)).mp
        apply (CNF.eval_eq_true_iff ..).mpr
        exact fun c used => (CNF.eval_eq_true_iff ..).mp model c (List.mem_flatMap.mpr ⟨_,edge,used⟩)
      · apply Ne.symm
        apply (edge_colour a (v,u)).mp
        apply (CNF.eval_eq_true_iff ..).mpr
        exact fun c used => (CNF.eval_eq_true_iff ..).mp model c (List.mem_flatMap.mpr ⟨_,edge,used⟩)
    · intro paint
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      obtain ⟨e,he,hc⟩ := List.mem_flatMap.mp used
      have touches := scope e he
      have different := paint e.1 touches.1 e.2 touches.2 (adjacent_iff.mpr (.inl he))
      exact (CNF.eval_eq_true_iff ..).mp ((edge_colour a e).mpr different) c hc
  constructor
  · rintro ⟨a,model⟩
    refine ⟨fun u => if a u then 1 else 0,fun x hx y hy edge => ?_⟩
    have apart := (evaluates a).mp model x hx y hy edge
    cases ax : a x <;> cases ay : a y <;> simp_all
  · rintro ⟨a,paint⟩
    refine ⟨fun u => a u == 1,(evaluates _).mpr ?_⟩
    intro x hx y hy edge
    have apart := paint x hx y hy edge
    have values (u : Nat) : a u = 0 ∨ a u = 1 := by
      have bound := (a u).isLt
      have val : (a u).val = 0 ∨ (a u).val = 1 := by omega
      exact val.imp (fun eq => Fin.ext eq) (fun eq => Fin.ext eq)
    rcases values x with ax | ax <;> rcases values y with ay | ay <;> simp_all

theorem reduced_two_exact {g : Graph} {v : Nat} (can : eligible g v = true) :
    TwoSAT.solve (twoCNF (reduced g v)) = true ↔ Colourable g 3 := by
  have scope : ∀ e ∈ (reduced g v).2,e.1 ∈ (reduced g v).1 ∧ e.2 ∈ (reduced g v).1 := by
    intro e used
    change e.1 ∈ base g v ∧ e.2 ∈ base g v
    simpa only [Bool.and_eq_true_iff,List.contains_iff_mem] using (List.mem_filter.mp used).2
  exact ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (two_cnf_width _))).trans
    ((two_cnf_exact scope).trans (drop_colour_exact (k := 2) (by decide) can).symm)

def solveGraph (g : Graph) : Option Bool :=
  (g.1.find? (eligible g)).map fun v => TwoSAT.solve (twoCNF (reduced g v))

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at hit
  cases found : g.1.find? (eligible g) with
  | none => simp [found] at hit
  | some v =>
    have eq : TwoSAT.solve (twoCNF (reduced g v)) = b := by simpa [found] using hit
    rw [← eq]
    exact reduced_two_exact (List.find?_some found)

theorem solve_graph_decides {g : Graph} {v : Nat} (used : v ∈ g.1) (can : eligible g v = true) :
    ∃ b,solveGraph g = some b := by
  unfold solveGraph
  cases found : g.1.find? (eligible g) with
  | none => exact ((List.find?_eq_none.mp found v used) can).elim
  | some a => exact ⟨_,rfl⟩

end CanonicalResidual.ColourApexFold
