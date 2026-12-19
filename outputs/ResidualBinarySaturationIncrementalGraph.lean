import ResidualScopeGuardImplicationTableNative
import ResidualBinarySaturation

/-! Add an implication to an already closed reachability table by joining
the old predecessors of its tail with the old successors of its head. -/
namespace CanonicalResidual.LocalBinary.Incremental

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable
  (Rows vertices recordRows read read_records path conflict)

abbrev Lit := Literal Nat
abbrev Arc := Lit × Lit
abbrev Rel := Lit → Lit → Prop

set_option maxHeartbeats 1050000

def Within (dom : Clause Nat) (r : Rel) : Prop :=
  ∀ x y, r x y → x ∈ dom ∧ y ∈ dom

def Records (rows : Rows) (r : Rel) : Prop :=
  ∀ x y, path rows x y = true ↔ Relation.ReflTransGen r x y

def Shape (dom : Clause Nat) (rows : Rows) : Prop :=
  rows.length ≤ dom.length ∧ ∀ e ∈ rows,e.1 ∈ dom ∧ e.2.Sublist dom

def add (r : Rel) (edge : Arc) : Rel := fun x y => r x y ∨ (x,y) = edge

theorem path_add_exact (r : Rel) (edge : Arc) (x y : Lit) :
    Relation.ReflTransGen (add r edge) x y ↔
      Relation.ReflTransGen r x y ∨
      (Relation.ReflTransGen r x edge.1 ∧ Relation.ReflTransGen r edge.2 y) := by
  constructor
  · intro reach
    induction reach with
    | refl => exact .inl .refl
    | @tail u v _ last ih =>
      rcases last with old | same
      · exact ih.elim (fun trace => .inl (trace.tail old)) (fun h => .inr ⟨h.1,h.2.tail old⟩)
      · have origin : u = edge.1 := congrArg Prod.fst same
        have target : v = edge.2 := congrArg Prod.snd same
        exact .inr ⟨ih.elim (fun trace => origin ▸ trace) And.left,target.symm ▸ .refl⟩
  · intro yes
    have keep : ∀ {u v}, Relation.ReflTransGen r u v → Relation.ReflTransGen (add r edge) u v := by
      intro u v reach
      induction reach with
      | refl => exact .refl
      | tail _ arc ih => exact ih.tail (.inl arc)
    rcases yes with before | ⟨left,right⟩
    · exact keep before
    · exact ((keep left).tail (Or.inr (Prod.eta _))).trans (keep right)

private theorem within_add {dom : Clause Nat} {r : Rel} (inside : Within dom r) {edge : Arc}
    (endpoints : edge.1 ∈ dom ∧ edge.2 ∈ dom) : Within dom (add r edge) := by
  intro x y arc
  rcases arc with old | eq
  · exact inside _ _ old
  · rw [← eq] at endpoints
    exact endpoints

private theorem nontrivial_path {dom : Clause Nat} {r : Rel} (scope : Within dom r)
    {x y : Lit} (reachable : Relation.ReflTransGen r x y) (different : x ≠ y) : x ∈ dom ∧ y ∈ dom := by
  induction reachable with
  | refl => exact (different rfl).elim
  | @tail u v _ last ih =>
    have edge := scope _ _ last
    by_cases root : x = u
    · exact ⟨root.symm ▸ edge.1,edge.2⟩
    · exact ⟨(ih root).1,edge.2⟩

def update (dom : Clause Nat) (rows : Rows) (edge : Arc) : Rows :=
  let tail := (read rows edge.2).cons edge.2
  let canReachTail := dom.filter fun x => path rows x edge.1
  recordRows dom fun x =>
    if canReachTail.contains x then
      let old := (read rows x).cons x
      dom.filter fun y => old.contains y || tail.contains y
    else
      dom.filter (path rows x)

theorem update_shape (dom : Clause Nat) (rows : Rows) (edge : Arc) : Shape dom (update dom rows edge) := by
  constructor
  · simp [update,recordRows]
  · intro e used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    exact ⟨hl,by dsimp only []; split <;> exact List.filter_sublist⟩

private theorem stored_path (dom : Clause Nat) (rows : Rows) (edge : Arc) {x y : Lit}
    (hx : x ∈ dom) (hy : y ∈ dom) :
    path (update dom rows edge) x y = true ↔
      path rows x y = true ∨ (path rows x edge.1 = true ∧ path rows edge.2 y = true) := by
  have seen : (dom.filter fun z => path rows z edge.1).contains x = path rows x edge.1 := by
    apply Bool.eq_iff_iff.mpr
    simp [hx]
  have lookup : y ∈ read (update dom rows edge) x ↔
      path rows x y = true ∨ (path rows x edge.1 = true ∧ path rows edge.2 y = true) := by
    unfold update
    rw [read_records,ite_eq_left hx,seen]
    cases linked : path rows x edge.1 with
    | false => simp [hy]
    | true =>
      simp only [ite_true,List.mem_filter,hy,true_and,Bool.or_eq_true,List.contains_iff_mem,List.mem_cons]
      simp only [path,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
      constructor
      · rintro ((eq | base) | eq | base)
        · exact Or.inl (Or.inl eq.symm)
        · exact Or.inl (Or.inr base)
        · exact Or.inr (Or.inl eq.symm)
        · exact Or.inr (Or.inr base)
      · rintro ((eq | base) | eq | base)
        · exact Or.inl (Or.inl eq.symm)
        · exact Or.inl (Or.inr base)
        · exact Or.inr (Or.inl eq.symm)
        · exact Or.inr (Or.inr base)
  have refl : x = y → path rows x y = true := by rintro rfl; simp [path]
  calc
    path (update dom rows edge) x y = true ↔ x = y ∨ y ∈ read (update dom rows edge) x := by
      simp [path]
    _ ↔ _ := by rw [lookup]; tauto

theorem update_exact {dom : Clause Nat} {rows : Rows} {r : Rel} (inside : Within dom r)
    (known : Records rows r) {edge : Arc} (ends : edge.1 ∈ dom ∧ edge.2 ∈ dom) :
    Records (update dom rows edge) (add r edge) := by
  intro x y
  by_cases same : x = y
  · subst y
    simp [path,Relation.ReflTransGen.refl]
  constructor
  · intro hit
    have inRow : y ∈ read (update dom rows edge) x := by
      simpa only [path,Bool.or_eq_true,beq_iff_eq,same,false_or,List.contains_iff_mem] using hit
    have hx : x ∈ dom := by
      by_contra no
      simp [update,read_records,no] at inRow
    have hy : y ∈ dom := by
      unfold update at inRow
      rw [read_records,ite_eq_left hx] at inRow
      split at inRow <;> exact (List.mem_filter.mp inRow).1
    have spec := known
    unfold Records at spec
    simpa only [spec,path_add_exact] using (stored_path dom rows edge hx hy).mp hit
  · intro reach
    obtain ⟨hx,hy⟩ := nontrivial_path (within_add inside ends) reach same
    apply (stored_path dom rows edge hx hy).mpr
    have spec := known
    unfold Records at spec
    simpa only [spec,path_add_exact] using reach

@[simp] theorem flip_flip (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

def links : Clause Nat → List Arc
  | [a] => [(a.negate,a)]
  | [a,b] => [(a.negate,b),(b.negate,a)]
  | _ => []

private theorem single_links (r : Clause Nat) (width : r.length ≤ 2) (x y : Lit) :
    (x,y) ∈ links r ↔ x.negate ∈ r ∧ y ∈ r ∧ ∀ m ∈ r, m = x.negate ∨ m = y := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp [links]
  · simp only [links,List.mem_singleton]
    constructor
    · intro h
      have lhs : x = a.negate := congrArg Prod.fst h
      have rhs : y = a := congrArg Prod.snd h
      simp [lhs,rhs]
    · rintro ⟨lhs,rhs,_⟩
      exact Prod.ext (by rw [← lhs,flip_flip]) rhs
  · simp only [links,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (one | two)
      · have lhs : x = a.negate := congrArg Prod.fst one
        have rhs : y = b := congrArg Prod.snd one
        simp [lhs,rhs]
      · have lhs : x = b.negate := congrArg Prod.fst two
        have rhs : y = a := congrArg Prod.snd two
        simp [lhs,rhs,or_comm]
    · rintro ⟨lhs,rhs,all⟩
      rcases lhs with hx | hx <;> rcases rhs with hy | hy
      · have same : b = a := (all b (Or.inr rfl)).elim (fun k => k.trans hx) (fun k => k.trans hy)
        exact Or.inl (Prod.ext (by rw [← hx,flip_flip]) (hy.trans same.symm))
      · exact Or.inl (Prod.ext (by rw [← hx,flip_flip]) hy)
      · exact Or.inr (Prod.ext (by rw [← hx,flip_flip]) hy)
      · have same : a = b := (all a (Or.inl rfl)).elim (fun k => k.trans hx) (fun k => k.trans hy)
        exact Or.inr (Prod.ext (by rw [← hx,flip_flip]) (hy.trans same.symm))
  · simp at width

theorem cons_arcs (f : CNF Nat) (r : Clause Nat) (width : r.length ≤ 2) :
    CNF.Implies (r::f) = (fun x y => f.Implies x y ∨ (x,y) ∈ links r) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨c,hc,covered⟩
    rcases List.mem_cons.mp hc with same | old
    · subst c
      exact .inr ((single_links r width x y).mpr covered)
    · exact .inl ⟨c,old,covered⟩
  · rintro (⟨c,hc,covered⟩ | new)
    · exact ⟨c,List.mem_cons_of_mem _ hc,covered⟩
    · exact ⟨r,List.mem_cons_self,(single_links r width x y).mp new⟩

def extend (dom : Clause Nat) (rows : Rows) (es : List Arc) : Rows :=
  es.foldl (update dom) rows

theorem extend_shape (dom : Clause Nat) (rows : Rows) (es : List Arc) (shape : Shape dom rows) :
    Shape dom (extend dom rows es) := by
  induction es generalizing rows with
  | nil => exact shape
  | cons e rest ih => exact ih _ (update_shape dom rows e)

private theorem extend_exact {dom : Clause Nat} {rows : Rows} {r : Rel} (inside : Within dom r)
    (known : Records rows r) {es : List Arc} (ends : ∀ e ∈ es,e.1 ∈ dom ∧ e.2 ∈ dom) :
    Records (extend dom rows es) (fun a b => r a b ∨ (a,b) ∈ es) := by
  induction es generalizing rows r with
  | nil => simpa [extend,Records] using known
  | cons e tail ih =>
    have head := ends e List.mem_cons_self
    have next := ih (within_add inside head) (update_exact inside known head)
      (fun a ha => ends a (List.mem_cons_of_mem _ ha))
    simpa [extend,add,List.mem_cons,or_assoc] using next

private theorem arc_within {dom : Clause Nat} {f : CNF Nat} (space : ∀ l : Lit, l.1 ∈ f.vars → l ∈ dom) :
    Within dom f.Implies := by
  intro x y edge
  obtain ⟨c,hc,hx,hy,_⟩ := edge
  exact ⟨space x (CNF.mem_vars.mpr ⟨c,hc,x.negate.2,hx⟩),space y (CNF.mem_vars.mpr ⟨c,hc,y.2,hy⟩)⟩

theorem extend_clause_exact {dom : Clause Nat} {rows : Rows} {f : CNF Nat} {r : Clause Nat}
    (space : ∀ l : Lit, l.1 ∈ CNF.vars (r::f) → l ∈ dom) (width : r.length ≤ 2)
    (known : Records rows f.Implies) : Records (extend dom rows (links r)) (CNF.Implies (r::f)) := by
  have w := arc_within space
  have smallScope : Within dom f.Implies := fun x y h => w x y (h.mono (fun _ => List.mem_cons_of_mem _))
  have ends (e : Arc) (used : e ∈ links r) : e.1 ∈ dom ∧ e.2 ∈ dom :=
    w _ _ (by rw [cons_arcs f r width]; exact Or.inr (Prod.eta _ ▸ used))
  rw [cons_arcs f r width]
  exact extend_exact smallScope known ends

def seed (dom : Clause Nat) (f : CNF Nat) : Rows :=
  let r := (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build f).2
  recordRows dom (fun x => dom.filter (path r x))

theorem seed_shape (dom : Clause Nat) (f : CNF Nat) : Shape dom (seed dom f) := by
  refine ⟨by simp [seed,recordRows],?_⟩
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  exact ⟨hx,List.filter_sublist⟩

theorem seed_exact {dom : Clause Nat} {f : CNF Nat} (space : ∀ l : Lit, l.1 ∈ f.vars → l ∈ dom) :
    Records (seed dom f) f.Implies := by
  intro x y
  by_cases same : x = y
  · subst y
    simp [path,Relation.ReflTransGen.refl]
  have old (x y : Lit) :
      path (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build f).2 x y = true ↔ Relation.ReflTransGen f.Implies x y :=
    CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.path_exact f x y
  constructor
  · intro h
    have m : y ∈ read (seed dom f) x := by
      simpa only [path,Bool.or_eq_true,beq_iff_eq,same,false_or,List.contains_iff_mem] using h
    unfold seed at m
    rw [read_records] at m
    split at m
    · exact (old _ _).mp (List.mem_filter.mp m).2
    · exact (List.not_mem_nil m).elim
  · intro h
    have inside := nontrivial_path (arc_within space) h same
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    rw [List.contains_iff_mem,seed,read_records,ite_eq_left inside.1]
    exact List.mem_filter.mpr ⟨inside.2,(old _ _).mpr h⟩

#print axioms path_add_exact
#print axioms update_exact
#print axioms extend_clause_exact
#print axioms seed_exact

end CanonicalResidual.LocalBinary.Incremental
