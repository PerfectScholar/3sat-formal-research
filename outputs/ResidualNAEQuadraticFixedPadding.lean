import ResidualNAEQuadraticFixedCanonical

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Fixed

open Budget (edgeMass)
open Iteration (Feasible evalInteger)

set_option maxHeartbeats 1750000

def root (x : Nat) : Nat := 8*x+6

def slots : List Nat := [1,2,3,4,5]

def twig (x j : Nat) : Coupling := ((8*x+j,root x),-1)

def fan (x : Nat) : List Coupling := slots.map (twig x)

def fans (xs : List Nat) : List Coupling := xs.flatMap fan

def rename (r : Coupling) : Coupling := ((root r.1.1,root r.1.2),r.2)

def reserveKeys : List Key := [(0,8),(0,16),(8,16),(24,32),(24,40),(32,40)]

def reserves (k : Int) : List Coupling := reserveKeys.map (fun p => (p,k))

def strength (e : Energy) : Nat := 1 + e.1.natAbs + edgeMass e.2

def pad (e : Energy) : Energy :=
  let c := Budget.normalize e
  let xs := liveNames c.2
  let k := (strength c : Int)
  (c.1 - 5*xs.length - 2*k, c.2.map rename ++ fans xs ++ reserves k)

theorem slot_range {j : Nat} (h : j ∈ slots) : 1 ≤ j ∧ j ≤ 5 := by
  have range : ∀ j ∈ slots, 1 ≤ j ∧ j ≤ 5 := by decide
  exact range j h

theorem mem_fans {r : Coupling} {xs : List Nat} :
    r ∈ fans xs ↔ ∃ x ∈ xs, ∃ j ∈ slots, twig x j = r := by
  simp only [fans,fan,List.mem_flatMap,List.mem_map]

theorem reserved_key (p : Key) (h : p ∈ reserveKeys) :
    p.1 < p.2 ∧ p.1 % 8 = 0 ∧ p.2 % 8 = 0 := by
  have test : ∀ r ∈ reserveKeys, r.1 < r.2 ∧ r.1 % 8 = 0 ∧ r.2 % 8 = 0 := by decide
  exact test p h

private theorem cost_append (a : Nat → Bool) (xs ys : List Coupling) :
    evalInteger (xs++ys) a = evalInteger xs a + evalInteger ys a := by
  simp [evalInteger]

private theorem rename_read (a : Nat → Bool) (es : List Coupling) :
    evalInteger (es.map rename) a = evalInteger es (a ∘ root) := by
  simp [evalInteger,rename,List.map_map,Function.comp_def]

private theorem twig_read (a : Nat → Bool) (x j : Nat) :
    -1 ≤ evalInteger [twig x j] a ∧
      (a (8*x+j) = a (root x) → evalInteger [twig x j] a = -1) := by
  by_cases eq : a (8*x+j) = a (root x) <;> simp [evalInteger,twig,intSpin,eq]

private theorem fan_read (a : Nat → Bool) (x : Nat) :
    -5 ≤ evalInteger (fan x) a ∧
      ((∀ j ∈ slots, a (8*x+j) = a (root x)) → evalInteger (fan x) a = -5) := by
  have reads (js : List Nat) : -(js.length : Int) ≤ evalInteger (js.map (twig x)) a ∧
      ((∀ j ∈ js, a (8*x+j) = a (root x)) →
        evalInteger (js.map (twig x)) a = -(js.length : Int)) := by
    induction js with
    | nil => simp [evalInteger]
    | cons j js ih =>
      have score : evalInteger ((j::js).map (twig x)) a =
          evalInteger [twig x j] a + evalInteger (js.map (twig x)) a :=
        cost_append a [twig x j] _
      rw [score,List.length_cons,Nat.cast_add,Nat.cast_one]
      obtain ⟨lb,eq⟩ := twig_read a x j
      refine ⟨by have tail := ih.1; omega,?_⟩
      intro all
      rw [eq (all _ List.mem_cons_self),ih.2 (fun n hn => all _ (List.mem_cons_of_mem _ hn))]
      omega
  exact reads slots

private theorem fans_read (a : Nat → Bool) (xs : List Nat) :
    -(5*(xs.length : Int)) ≤ evalInteger (fans xs) a ∧
      ((∀ x ∈ xs,∀ j ∈ slots, a (8*x+j) = a (root x)) →
        evalInteger (fans xs) a = -(5*(xs.length : Int))) := by
  induction xs with
  | nil => simp [fans,evalInteger]
  | cons x xs ih =>
    change - (5*((x::xs).length : Int)) ≤ evalInteger (fan x ++ fans xs) a ∧ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,cost_append]
    obtain ⟨head,read⟩ := fan_read a x
    refine ⟨by have tail := ih.1; omega,?_⟩
    intro all
    have ht := read (all _ List.mem_cons_self)
    have tl := ih.2 (fun y hy => all _ (List.mem_cons_of_mem _ hy))
    change evalInteger (fan x ++ fans xs) a = _
    rw [cost_append,ht,tl]
    omega

private def triangle (x y z : Nat) (k : Int) : List Coupling :=
  [((x,y),k),((x,z),k),((y,z),k)]

private theorem triangle_read (a : Nat → Bool) (x y z : Nat) (k : Int) (hk : 0 ≤ k) :
    -k ≤ evalInteger (triangle x y z k) a ∧
      (a x = true → a y = false → a z = false → evalInteger (triangle x y z k) a = -k) := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    norm_num [triangle,evalInteger,intSpin,hx,hy,hz] <;> omega

private theorem reserves_read (a : Nat → Bool) (k : Int) (hk : 0 ≤ k) :
    -(2*k) ≤ evalInteger (reserves k) a ∧
      (a 0 = true → a 8 = false → a 16 = false → a 24 = true →
        a 32 = false → a 40 = false → evalInteger (reserves k) a = -(2*k)) := by
  change -(2*k) ≤ evalInteger (triangle 0 8 16 k ++ triangle 24 32 40 k) a ∧ _
  rw [cost_append]
  obtain ⟨hl,eq₁⟩ := triangle_read a 0 8 16 k hk
  obtain ⟨hr,eq₂⟩ := triangle_read a 24 32 40 k hk
  refine ⟨by omega,?_⟩
  intro v0 v8 v16 v24 v32 v40
  change evalInteger (triangle 0 8 16 k ++ triangle 24 32 40 k) a = _
  rw [cost_append,eq₁ v0 v8 v16,eq₂ v24 v32 v40]
  omega

def feasibleInteger (e : Energy) : Prop := ∃ a : Nat → Bool, evalInteger e.2 a ≤ e.1

theorem index_feasible (e : Energy) : feasibleInteger e ↔ Feasible e := by
  constructor
  · rintro ⟨a,le⟩
    use a
    rw [← Iteration.evalInteger_exact]
    exact_mod_cast le
  · rintro ⟨a,le⟩
    use a
    rw [← Iteration.evalInteger_exact] at le
    exact_mod_cast le

private def extend (a : Nat → Bool) (x : Nat) : Bool :=
  if x % 8 = 0 then x == 0 || x == 24 else a (x/8)

theorem pad_exact (e : Energy) : Feasible (pad e) ↔ Feasible e := by
  rw [← Budget.normalize_feasible e,← index_feasible,← index_feasible]
  let c := Budget.normalize e
  let xs := liveNames c.2
  let k : Int := strength c
  change (∃ a : Nat → Bool, evalInteger (c.2.map rename ++ fans xs ++ reserves k) a ≤
      c.1 - 5*xs.length - 2*k) ↔ ∃ a : Nat → Bool, evalInteger c.2 a ≤ c.1
  constructor
  · rintro ⟨a,le⟩
    rw [cost_append,cost_append,rename_read] at le
    have fans := (fans_read a xs).1
    have triangles := (reserves_read a k (by exact Int.natCast_nonneg _)).1
    exact ⟨a ∘ root,by omega⟩
  · rintro ⟨a,le⟩
    use extend a
    rw [cost_append,cost_append,rename_read]
    have roots : extend a ∘ root = a := by
      funext x
      change (if (8*x+6)%8 = 0 then (8*x+6 == 0 || 8*x+6 == 24) else a ((8*x+6)/8)) = a x
      have mod : (8*x+6)%8 ≠ 0 := by omega
      have div : (8*x+6)/8 = x := by omega
      rw [ite_eq_right mod,div]
    have leaves : ∀ x ∈ xs,∀ j ∈ slots, extend a (8*x+j) = extend a (root x) := by
      intro x _ j hj
      have range := slot_range hj
      have mod : (8*x+j)%8 ≠ 0 := by omega
      have div : (8*x+j)/8 = x := by omega
      have hr : extend a (root x) = a x := congrFun roots x
      rw [hr]
      change (if (8*x+j)%8 = 0 then (8*x+j == 0 || 8*x+j == 24) else a ((8*x+j)/8)) = a x
      rw [ite_eq_right mod,div]
    have tr := (reserves_read (extend a) k (by exact Int.natCast_nonneg _)).2
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    rw [roots,(fans_read (extend a) xs).2 leaves,tr]
    omega

#print axioms pad_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Fixed
