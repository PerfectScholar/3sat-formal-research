import ResidualNAEQuadraticCliqueFiveClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.TwoClasses

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 5400000

abbrev Classes := List Nat × List Nat
abbrev Weights := Int × Int × Int
abbrev Model := Classes × Weights

def crossing (xs ys : List Nat) (w : Int) : List Coupling :=
  xs.flatMap fun x => ys.map fun y => uniformRow w (x,y)

def rows (m : Model) : List Coupling :=
  uniform m.1.1 m.2.1 ++ uniform m.1.2 m.2.2.1 ++ crossing m.1.1 m.1.2 m.2.2.2

def centered (size taken : Nat) : Int := 2*(taken : Int) - (size : Int)

/-- Twice the energy, expressed using only the two class counts. -/
def score (m : Model) (i j : Nat) : Int :=
  let a := centered m.1.1.length i
  let b := centered m.1.2.length j
  m.2.1*(a*a-(m.1.1.length : Int)) + m.2.2.1*(b*b-(m.1.2.length : Int)) + 2*m.2.2.2*a*b

private theorem append_cost (a : Nat → Bool) (xs ys : List Coupling) :
    energyCost a (xs++ys) = energyCost a xs + energyCost a ys := by
  simp only [energyCost,List.map_append,List.sum_append]

theorem crossing_cost (a : Nat → Bool) (xs ys : List Nat) (w : Int) :
    energyCost a (crossing xs ys w) = (w : ℚ)*tally a xs*tally a ys := by
  have one (x : Nat) (zs : List Nat) : energyCost a (zs.map fun y => uniformRow w (x,y)) =
      (w : ℚ)*spin (a x)*tally a zs := by
    induction zs with
    | nil => simp [energyCost,tally]
    | cons y zs ih =>
      change couplingCost a (uniformRow w (x,y)) + energyCost a (zs.map fun v => uniformRow w (x,v)) = _
      rw [ih]
      simp only [couplingCost,uniformRow,edge_value,tally,List.map_cons,List.sum_cons,Function.comp_apply]
      ring
  induction xs with
  | nil => simp [crossing,energyCost,tally]
  | cons x xs ih =>
    change energyCost a ((ys.map fun y => uniformRow w (x,y)) ++ crossing xs ys w) = _
    rw [append_cost,one,ih]
    simp only [tally,List.map_cons,List.sum_cons,Function.comp_apply]
    ring

theorem score_exact (m : Model) (a : Nat → Bool) :
    2*energyCost a (rows m) = (score m (m.1.1.countP a) (m.1.2.countP a) : ℚ) := by
  simp only [rows,append_cost]
  have left := uniform_square a m.1.1 m.2.1
  have right := uniform_square a m.1.2 m.2.2.1
  rw [crossing_cost]
  simp only [score,centered,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,tally_count] at *
  linear_combination left + right

theorem take_count (xs : List Nat) (nd : xs.Nodup) {i : Nat} (le : i ≤ xs.length) :
    (xs.filter (xs.take i).contains).length = i := by
  let pre := xs.take i
  let post := xs.drop i
  have split : pre ++ post = xs := List.take_append_drop ..
  have apart := (List.nodup_append'.mp (split.symm ▸ nd)).2.2
  have all : pre.filter pre.contains = pre := List.filter_eq_self.mpr (fun _ h => List.contains_iff_mem.mpr h)
  have none : post.filter pre.contains = [] := List.filter_eq_nil_iff.mpr (fun _ h yes =>
    List.disjoint_left.mp apart (List.contains_iff_mem.mp yes) h)
  calc
    (xs.filter pre.contains).length = (pre.filter pre.contains ++ post.filter pre.contains).length := by
      rw [← List.filter_append,split]
    _ = i := by rw [all,none,List.append_nil]; exact (List.length_take ..).trans (Nat.min_eq_left le)

theorem counts_attained {xs ys : List Nat} (distinct : (xs++ys).Nodup) {i j : Nat}
    (li : i ≤ xs.length) (lj : j ≤ ys.length) : ∃ a : Nat → Bool, xs.countP a = i ∧ ys.countP a = j := by
  obtain ⟨nx,ny,apart⟩ := List.nodup_append'.mp distinct
  let chosen := xs.take i ++ ys.take j
  refine ⟨chosen.contains,?_,?_⟩
  · rw [List.countP_eq_length_filter]
    have same : xs.filter chosen.contains = xs.filter (xs.take i).contains := by
      apply List.filter_congr
      intro v seen
      have off : v ∉ ys.take j := fun h => List.disjoint_left.mp apart seen (List.mem_of_mem_take h)
      apply Bool.eq_iff_iff.mpr
      simp [chosen,off]
    rw [same]
    exact take_count xs nx li
  · rw [List.countP_eq_length_filter]
    have same : ys.filter chosen.contains = ys.filter (ys.take j).contains := by
      apply List.filter_congr
      intro v seen
      have off : v ∉ xs.take i := fun h => List.disjoint_left.mp apart (List.mem_of_mem_take h) seen
      apply Bool.eq_iff_iff.mpr
      simp [chosen,off]
    rw [same]
    exact take_count ys ny lj

def accepts (m : Model) (target : Int) : Bool :=
  (List.range (m.1.1.length+1)).any fun i =>
    (List.range (m.1.2.length+1)).any fun j => decide (score m i j ≤ 2*target)

theorem accepts_exact {m : Model} (distinct : (m.1.1++m.1.2).Nodup) (target : Int) :
    accepts m target = true ↔ Feasible (target,rows m) := by
  have compare (a : Nat → Bool) :
      score m (m.1.1.countP a) (m.1.2.countP a) ≤ 2*target ↔ energyCost a (rows m) ≤ (target : ℚ) := by
    have eq := score_exact m a
    rw [← Int.cast_le (R := ℚ),← eq,Int.cast_mul,Int.cast_ofNat,mul_le_mul_iff_right₀ (by decide : (0 : ℚ) < 2)]
  constructor
  · intro hit
    obtain ⟨i,li,step⟩ := List.any_eq_true.mp hit
    obtain ⟨j,lj,scoreHit⟩ := List.any_eq_true.mp step
    obtain ⟨a,hi,hj⟩ := counts_attained distinct (Nat.lt_succ_iff.mp (List.mem_range.mp li))
      (Nat.lt_succ_iff.mp (List.mem_range.mp lj))
    refine ⟨a,(compare a).mp ?_⟩
    rw [hi,hj]
    exact of_decide_eq_true scoreHit
  · rintro ⟨a,h⟩
    refine List.any_eq_true.mpr ⟨m.1.1.countP a,List.mem_range.mpr (Nat.lt_succ_of_le (List.countP_le_length ..)),?_⟩
    exact List.any_eq_true.mpr ⟨m.1.2.countP a,List.mem_range.mpr (Nat.lt_succ_of_le (List.countP_le_length ..)),
      decide_eq_true ((compare a).mpr h)⟩

def lookupWeight (es : List Coupling) (u v : Nat) : Int :=
  ((es.find? fun r => r.1 == edge u v).map Prod.snd).getD 0

def twins (es : List Coupling) (names : List Nat) (u v : Nat) : Bool :=
  names.all fun x => (x == u) || (x == v) || (lookupWeight es u x == lookupWeight es v x)

theorem lookup_comm (es : List Coupling) (u v : Nat) : lookupWeight es u v = lookupWeight es v u := by
  have key : edge u v = edge v u := by
    unfold edge
    split <;> split <;> simp only [Prod.mk.injEq] <;> omega
  simp only [lookupWeight,key]

theorem twins_iff {es : List Coupling} {names : List Nat} {u v : Nat} :
    twins es names u v = true ↔ ∀ x ∈ names, x ≠ u → x ≠ v → lookupWeight es u x = lookupWeight es v x := by
  simp only [twins,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro h x hx xu xv
    exact ((h x hx).resolve_left (fun alt => alt.elim xu xv))
  · intro h x hx
    by_cases xu : x = u
    · exact .inl (.inl xu)
    by_cases xv : x = v
    · exact .inl (.inr xv)
    exact .inr (h x hx xu xv)

theorem twins_trans {es : List Coupling} {names : List Nat} {u v w : Nat} (hu : u ∈ names) (hw : w ∈ names)
    (uv : twins es names u v = true) (vw : twins es names v w = true) : twins es names u w = true := by
  by_cases eu : u = v
  · simpa [eu] using vw
  by_cases ew : w = v
  · simpa [ew] using uv
  by_cases endEq : u = w
  · subst w
    exact twins_iff.mpr (fun _ _ _ _ => rfl)
  have left := twins_iff.mp uv
  have right := twins_iff.mp vw
  apply twins_iff.mpr
  intro x hx xu xw
  by_cases xv : x = v
  · subst x
    have ab := left w hw (fun eq => endEq eq.symm) ew
    have bc := right u hu eu endEq
    rw [lookup_comm es v u,lookup_comm es w u] at bc
    rw [lookup_comm es v w] at ab
    exact bc.trans ab
  · exact (left x hx xu xv).trans (right x hx xv xw)

theorem within_class_weight {es : List Coupling} {names group : List Nat} (live : group ⊆ names)
    (same : ∀ u ∈ group, ∀ v ∈ group, twins es names u v = true)
    {u v x y : Nat} (hu : u ∈ group) (hv : v ∈ group) (hx : x ∈ group) (hy : y ∈ group)
    (uv : u ≠ v) (xy : x ≠ y) : lookupWeight es u v = lookupWeight es x y := by
  have atCenter (z a b : Nat) (hz : z ∈ group) (ha : a ∈ group) (hb : b ∈ group)
      (za : z ≠ a) (zb : z ≠ b) : lookupWeight es z a = lookupWeight es z b := by
    have eq := twins_iff.mp (same a ha b hb) z (live hz) za zb
    exact (lookup_comm es z a).trans (eq.trans (lookup_comm es b z))
  by_cases xu : x = u
  · subst x
    exact atCenter u v y hu hv hy uv xy
  have step := atCenter u v x hu hv hx uv (fun eq => xu eq.symm)
  exact step.trans ((lookup_comm es u x).trans (atCenter x u y hx hu hy xu xy))

theorem between_class_weight {es : List Coupling} {names left right : List Nat}
    (lLive : left ⊆ names) (rLive : right ⊆ names) (apart : left.Disjoint right)
    (lSame : ∀ u ∈ left, ∀ v ∈ left, twins es names u v = true)
    (rSame : ∀ u ∈ right, ∀ v ∈ right, twins es names u v = true)
    {u v x y : Nat} (hu : u ∈ left) (hv : v ∈ right) (hx : x ∈ left) (hy : y ∈ right) :
    lookupWeight es u v = lookupWeight es x y := by
  have no (a b : Nat) (ha : a ∈ left) (hb : b ∈ right) : a ≠ b := fun eq =>
    List.disjoint_left.mp apart ha (eq.symm ▸ hb)
  have a := twins_iff.mp (lSame u hu x hx) v (rLive hv) (no u v hu hv).symm (no x v hx hv).symm
  have b := twins_iff.mp (rSame v hv y hy) x (lLive hx) (no x v hx hv) (no x y hx hy)
  exact a.trans ((lookup_comm es x v).trans (b.trans (lookup_comm es y x)))

def split (es : List Coupling) (names : List Nat) : Classes :=
  let same := twins es names (names.headD 0)
  (names.filter same,names.filter (fun v => !same v))

def within (es : List Coupling) (xs : List Nat) : Int :=
  lookupWeight es (xs.headD 0) (xs.tail.headD 0)

def discover (es : List Coupling) : Model :=
  let c := split es (liveNames es)
  (c,within es c.1,within es c.2,lookupWeight es (c.1.headD 0) (c.2.headD 0))

theorem split_distinct (es : List Coupling) {names : List Nat} (distinct : names.Nodup) :
    ((split es names).1 ++ (split es names).2).Nodup := by
  let test := twins es names (names.headD 0)
  change (names.filter test ++ names.filter (fun u => !test u)).Nodup
  refine List.nodup_append'.mpr ⟨distinct.filter _,distinct.filter _,List.disjoint_left.mpr ?_⟩
  intro v inLeft inRight
  have ht := (List.mem_filter.mp inLeft).2
  have hf := (List.mem_filter.mp inRight).2
  simp [ht] at hf

def template (m : Model) : List Coupling := (rows m).filter (fun r => r.2 != 0)

def templateFits (es : List Coupling) (m : Model) : Bool :=
  (es.length == (template m).length) && es.all (template m).contains

theorem template_fits_iff {es : List Coupling} {m : Model} (canon : Fixed.Canonical es) :
    templateFits es m = true ↔ es.Perm (template m) := by
  constructor
  · intro fit
    obtain ⟨size,entries⟩ := Bool.and_eq_true_iff.mp fit
    have sourceUnique : es.Nodup := List.Nodup.of_map Prod.fst canon.1
    have covered : es ⊆ template m := fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp entries r hr)
    exact (sourceUnique.subperm covered).perm_of_length_le (beq_iff_eq.mp size).symm.le
  · intro perm
    refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr perm.length_eq,?_⟩
    exact List.all_eq_true.mpr (fun r hr => List.contains_iff_mem.mpr (perm.subset hr))

def fast (e : Energy) : Option Bool :=
  let c := Budget.normalize e
  let m := discover c.2
  if templateFits c.2 m then some (accepts m c.1) else none

theorem template_cost (m : Model) (a : Nat → Bool) : energyCost a (template m) = energyCost a (rows m) := by
  have erase (es : List Coupling) : energyCost a (es.filter (fun r => r.2 != 0)) = energyCost a es := by
    induction es with
    | nil => rfl
    | cons r rest ih =>
      by_cases z : r.2 = 0
      · simp [energyCost,z,couplingCost] at ih ⊢
        exact ih
      · simp [energyCost,z] at ih ⊢
        rw [ih]
  exact erase _

theorem fast_exact {e : Energy} {out : Bool} (hit : fast e = some out) : out = true ↔ Feasible e := by
  let c := Budget.normalize e
  let m := discover c.2
  change (if templateFits c.2 m then some (accepts m c.1) else none) = some out at hit
  by_cases fit : templateFits c.2 m = true
  · have eq : accepts m c.1 = out := Option.some.inj (by simpa [fit] using hit)
    have perm := (template_fits_iff (Fixed.normalize_canonical e)).mp fit
    have same (a : Nat → Bool) : energyCost a c.2 = energyCost a (rows m) :=
      ((perm.map (couplingCost a)).sum_eq).trans (template_cost m a)
    have exactness : Feasible (c.1,rows m) ↔ Feasible c := by
      apply exists_congr
      intro a
      change energyCost a (rows m) ≤ (c.1 : ℚ) ↔ energyCost a c.2 ≤ (c.1 : ℚ)
      rw [same]
    have noDup := split_distinct c.2 (Iteration.live_nodup c.2)
    rw [← eq]
    exact (accepts_exact noDup c.1).trans (exactness.trans (Budget.normalize_feasible e))
  · simp [fit] at hit

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (fast e).orElse (fun _ => Recover.FiveBoundary.Closure.run clauses e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem run_exact {clauses : Nat} {e : Energy} {out : Bool} (hit : run clauses e = some out) :
    out = true ↔ Feasible e := by
  cases a : fast e with
  | none => exact Recover.FiveBoundary.Closure.run_exact (by simpa [run,a] using hit)
  | some b =>
    have eq : b = out := by simpa [run,a] using hit
    exact fast_exact (eq ▸ a)

theorem solve_exact {f : CNF Nat} {out : Bool} (hit : solve f = some out) : out = true ↔ f.Satisfiable := by
  cases data : compile f with
  | none => simp [solve,data] at hit
  | some e =>
    have answer : run f.length e = some out := by simpa [solve,data] using hit
    exact (run_exact answer).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a data).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a data).2.mpr ha⟩⟩

#print axioms score_exact
#print axioms counts_attained
#print axioms accepts_exact
#print axioms twins_trans
#print axioms within_class_weight
#print axioms between_class_weight
#print axioms split_distinct
#print axioms template_fits_iff
#print axioms fast_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.TwoClasses
