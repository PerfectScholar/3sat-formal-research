import ResidualColourApexFold

/-! A vertex signature based on shared walk counts, with no dependence on the names or their order. -/
namespace CanonicalResidual.ColourApexFold.TileKeys

abbrev Counts := Nat × Nat × Nat
abbrev Key := Counts × Nat
abbrev Table := List (Nat × Counts)
abbrev Keys := List (Nat × Key)

def lookup {α : Type} (fallback : α) (rows : List (Nat × α)) (x : Nat) : α :=
  ((rows.find? (fun r => r.1 == x)).getD (x,fallback)).2

theorem lookup_map {α : Type} (fallback : α) (f : Nat → α) {xs : List Nat} {x : Nat}
    (used : x ∈ xs) : lookup fallback (xs.map fun y => (y,f y)) x = f x := by
  induction xs with
  | nil => simp at used
  | cons a tail ih =>
    by_cases equal : a = x
    · subst a
      simp [lookup]
    · have later := (List.mem_cons.mp used).resolve_left (Ne.symm equal)
      simpa [lookup,List.find?_cons,equal] using ih later

def neighbours (g : Graph) (x : Nat) : List Nat := g.1.filter (adjacent g x)

def neighbourSum (g : Graph) (x : Nat) (weight : Nat → Nat) : Nat :=
  ((neighbours g x).map weight).sum

def seedValue (ports : Edge) (x : Nat) : Counts := (if x = ports.1 then 1 else 0,if x = ports.2 then 1 else 0,1)

def zero : Counts := (0,0,0)

def seed (g : Graph) (ports : Edge) : Table := g.1.map fun x => (x,seedValue ports x)

def nextValue (g : Graph) (t : Table) (x : Nat) : Counts :=
  (neighbourSum g x (fun y => (lookup zero t y).1),
    neighbourSum g x (fun y => (lookup zero t y).2.1),
    neighbourSum g x (fun y => (lookup zero t y).2.2))

def tick (g : Graph) (t : Table) : Table := g.1.map fun x => (x,nextValue g t x)

def twice (g : Graph) (t : Table) : Table := tick g (tick g t)

def keyValue (g : Graph) (two four : Table) (x : Nat) : Key :=
  (lookup zero four x,neighbourSum g x (fun y =>
    let total := (lookup zero two y).2.2
    total*total))

def keys (g : Graph) (ports : Edge) : Keys :=
  let two := twice g (seed g ports)
  let four := twice g two
  g.1.map fun x => (x,keyValue g two four x)

structure Renames (g h : Graph) (move : Nat → Nat) : Prop where
  names : (g.1.map move).Perm h.1
  unique : ∀ x ∈ g.1,∀ y ∈ g.1,move x = move y → x = y
  edges : ∀ x ∈ g.1,∀ y ∈ g.1,adjacent g x y = adjacent h (move x) (move y)

theorem neighbours_rename {g h : Graph} {move : Nat → Nat} (rename : Renames g h move)
    {x : Nat} (hx : x ∈ g.1) : ((neighbours g x).map move).Perm (neighbours h (move x)) := by
  have same : (neighbours g x).map move = (g.1.map move).filter (adjacent h (move x)) := by
    rw [neighbours,List.filter_map]
    apply congrArg (List.map move)
    exact List.filter_congr (fun y hy => rename.edges x hx y hy)
  rw [same]
  exact rename.names.filter _

theorem neighbour_sum_rename {g h : Graph} {move : Nat → Nat} (rename : Renames g h move)
    {x : Nat} (hx : x ∈ g.1) {weightG weightH : Nat → Nat}
    (weights : ∀ y ∈ g.1,weightG y = weightH (move y)) :
    neighbourSum g x weightG = neighbourSum h (move x) weightH := by
  have perm := (neighbours_rename rename hx).map weightH
  rw [List.map_map] at perm
  have align : (neighbours g x).map weightG = (neighbours g x).map (weightH ∘ move) :=
    List.map_congr_left (fun y hy => weights y (List.mem_filter.mp hy).1)
  unfold neighbourSum
  rw [align]
  exact perm.sum_eq

private theorem seed_rename {g h : Graph} {move : Nat → Nat} (rename : Renames g h move)
    {ports : Edge} (a : ports.1 ∈ g.1) (b : ports.2 ∈ g.1) :
    ∀ x ∈ g.1,lookup zero (seed g ports) x = lookup zero (seed h (move ports.1,move ports.2)) (move x) := by
  intro x hx
  have into : move x ∈ h.1 := rename.names.mem_iff.mp (List.mem_map_of_mem hx)
  rw [seed,seed,lookup_map zero _ hx,lookup_map zero _ into]
  have first : move x = move ports.1 ↔ x = ports.1 :=
    ⟨rename.unique x hx ports.1 a,congrArg move⟩
  have last : move x = move ports.2 ↔ x = ports.2 :=
    ⟨rename.unique x hx ports.2 b,congrArg move⟩
  simp only [seedValue,first,last]

private theorem tick_rename {g h : Graph} {move : Nat → Nat} (rename : Renames g h move) {beforeG beforeH : Table}
    (values : ∀ x ∈ g.1,lookup zero beforeG x = lookup zero beforeH (move x)) :
    ∀ x ∈ g.1,lookup zero (tick g beforeG) x = lookup zero (tick h beforeH) (move x) := by
  intro x hx
  have into : move x ∈ h.1 := rename.names.mem_iff.mp (List.mem_map_of_mem hx)
  rw [tick,tick,lookup_map zero _ hx,lookup_map zero _ into]
  unfold nextValue
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact neighbour_sum_rename rename hx (fun y hy => congrArg Prod.fst (values y hy))
  · exact neighbour_sum_rename rename hx (fun y hy => congrArg (fun t : Counts => t.2.1) (values y hy))
  · exact neighbour_sum_rename rename hx (fun y hy => congrArg (fun t : Counts => t.2.2) (values y hy))

theorem keys_rename {g h : Graph} {move : Nat → Nat} (rename : Renames g h move)
    {ports : Edge} (a : ports.1 ∈ g.1) (b : ports.2 ∈ g.1) :
    ∀ x ∈ g.1,lookup (zero,0) (keys g ports) x = lookup (zero,0) (keys h (move ports.1,move ports.2)) (move x) := by
  intro x hx
  have into : move x ∈ h.1 := rename.names.mem_iff.mp (List.mem_map_of_mem hx)
  have two := tick_rename rename (tick_rename rename (seed_rename rename a b))
  have four := tick_rename rename (tick_rename rename two)
  simp only [keys,lookup_map (zero,0) _ hx,lookup_map (zero,0) _ into,keyValue,twice]
  rw [four x hx]
  exact congrArg (fun m => (lookup zero (twice h (twice h (seed h (move ports.1,move ports.2)))) (move x),m))
    (neighbour_sum_rename rename hx (fun y hy => congrArg (fun t : Counts => t.2.2*t.2.2) (two y hy)))

theorem keys_names (g : Graph) (ports : Edge) : (keys g ports).map Prod.fst = g.1 := by
  simp [keys,List.map_map,Function.comp_def]

end CanonicalResidual.ColourApexFold.TileKeys
