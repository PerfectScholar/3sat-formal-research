import ModThreePairMasksPlanePivot

namespace CanonicalResidual.ModThreeDense.PairMasks.PlanePivot

open Peel (patch reads owners erase Accepts)

set_option maxHeartbeats 2500000
set_option maxRecDepth 17500

abbrev Basis := List F × List F

def tail (j : Nat) (r : Row) : List F := (ParallelPivot.scaled j r).set j 0

def combination (q : Basis) (p : Point) : List F :=
  List.zipWith (fun x y => p.1*x + p.2*y) q.1 q.2

def labels (j : Nat) (q : Basis) (r : Row) : Option Rule :=
  (points.find? (fun p => combination q p == tail j r)).map
    (fun p => (p,ParallelPivot.pole j r))

def residuesOf (q : Basis) (ys : List F) : Point := (dot q.1 ys,dot q.2 ys)

def emitRow (q : Basis) (l : Rule) : Row := ⟨combination q l.1,l.2-2⟩

def pack (j : Nat) (q : Basis) (rs : System) : Option (List Rule) :=
  let found := rs.map (labels j q)
  if found.all Option.isSome then some (found.filterMap id) else none

def lift (j : Nat) (q : Basis) (rs : System) : Option System :=
  ((pack j q rs).bind project).map (List.map (emitRow q))

def multiples (u v : List F) : Bool :=
  residues.any (fun c => u.map (fun x => c*x) == v)

def basis (j : Nat) (rs : System) : Option Basis :=
  let tails := rs.map (tail j)
  (tails.find? (fun v => v.any (· != 0))).bind fun u =>
    (tails.find? (fun v => !multiples u v)).map (fun v => (u,v))

def plan (rows : System) (j : Nat) : Option System :=
  let rs := owners rows j
  (basis j rs).bind (fun q => (lift j q rs).map (ParallelPivot.replace rows j))

def choose (n : Nat) (rows : System) : Option Nat :=
  (List.range n).find? (fun j => (plan rows j).isSome)

def step (n : Nat) (rows : System) : System :=
  ((choose n rows).bind (plan rows)).getD rows

private theorem dot_combination (u v : List F) (p : Point) (ys : List F) (size : u.length = v.length) :
    dot (combination (u,v) p) ys = p.1*dot u ys + p.2*dot v ys := by
  induction u generalizing v ys with
  | nil =>
    have empty : v = [] := List.eq_nil_of_length_eq_zero size.symm
    cases ys <;> simp [empty,combination,dot]
  | cons x u ih =>
    cases v with
    | nil => simp at size
    | cons y v =>
      cases ys with
      | nil =>
        cases w : combination (x::u,y::v) p <;> simp [dot]
      | cons t ts =>
        have same : u.length = v.length := by simpa using size
        change (p.1*x + p.2*y)*t + dot (combination (u,v) p) ts =
          p.1*(x*t + dot u ts) + p.2*(y*t + dot v ts)
        rw [ih v ts same]
        ring

theorem reading_combination (q : Basis) (l : Rule) (ys : List F) (size : q.1.length = q.2.length) :
    reading l (residuesOf q ys) = dot (combination q l.1) ys := by
  exact (dot_combination q.1 q.2 l.1 ys size).symm

theorem labels_spec {j : Nat} {q : Basis} {r : Row} {l : Rule} (hit : labels j q r = some l) :
    combination q l.1 = tail j r ∧ l.2 = ParallelPivot.pole j r := by
  unfold labels at hit
  cases e : points.find? (fun p => combination q p == tail j r) with
  | none => simp [e] at hit
  | some p =>
    simp only [e,Option.map_some,Option.some.injEq] at hit
    subst l
    have found : (combination q p == tail j r) = true :=
      List.find?_some (p := fun w : Point => combination q w == tail j r) e
    exact ⟨beq_iff_eq.mp found,rfl⟩

theorem pack_spec {j : Nat} {q : Basis} {rs : System} {ls : List Rule} (made : pack j q rs = some ls) :
    (∀ r ∈ rs,∃ l ∈ ls,labels j q r = some l) ∧ (∀ l ∈ ls,∃ r ∈ rs,labels j q r = some l) := by
  unfold pack at made
  dsimp only at made
  split at made
  · rename_i all
    obtain rfl := (Option.some.inj made).symm
    constructor
    · intro r used
      have hit := List.all_eq_true.mp all (labels j q r) (List.mem_map_of_mem used)
      obtain ⟨l,h⟩ := Option.isSome_iff_exists.mp hit
      exact ⟨l,List.mem_filterMap.mpr ⟨labels j q r,List.mem_map_of_mem used,h⟩,h⟩
    · intro l used
      obtain ⟨someL,mem,yes⟩ := List.mem_filterMap.mp used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact ⟨r,hr,yes⟩
  · simp at made

private theorem label_models {n j : Nat} {r : Row} {q : Basis} {l : Rule}
    (size : r.coeffs.length = n) (incident : reads r j = true) (same : q.1.length = q.2.length)
    (hit : labels j q r = some l) (a : Nat → Bool) (b : Bool) :
    value r (seed n (patch a j b)) ≠ 2 ↔ reading l (residuesOf q (seed n a)) + bit b ≠ l.2 := by
  obtain ⟨coeffs,c⟩ := labels_spec hit
  rw [reading_combination q l _ same,coeffs,c]
  exact ParallelPivot.row_exact size incident rfl a b

private theorem output_models (q : Basis) (l : Rule) (ys : List F) (size : q.1.length = q.2.length) :
    value (emitRow q l) ys ≠ 2 ↔ reading l (residuesOf q ys) ≠ l.2 := by
  rw [reading_combination q l _ size]
  apply not_congr
  change dot (combination q l.1) ys - (l.2-2) = 2 ↔ dot (combination q l.1) ys = l.2
  constructor <;> intro eq <;> linear_combination eq

theorem lift_exact {n j : Nat} {q : Basis} {rs out : System}
    (size : Width n rs) (incident : ∀ r ∈ rs,reads r j = true) (same : q.1.length = q.2.length)
    (hit : lift j q rs = some out) (a : Nat → Bool) :
    (∀ r ∈ out,value r (seed n a) ≠ 2) ↔
      ∃ b,∀ r ∈ rs,value r (seed n (patch a j b)) ≠ 2 := by
  unfold lift at hit
  have ready : (pack j q rs).bind (fun ls => (project ls).map (List.map (emitRow q))) = some out := by
    cases e : pack j q rs
    · simp [e] at hit
    · simpa [e] using hit
  obtain ⟨ls,packed,run⟩ := Option.bind_eq_some_iff.mp ready
  cases e : project ls with
  | none => simp [e] at run
  | some es =>
    obtain rfl := (Option.some.inj (show some (es.map (emitRow q)) = some out from by simpa [e] using run)).symm
    simp only [List.forall_mem_map]
    rw [show (∀ r ∈ es,value (emitRow q r) (seed n a) ≠ 2) ↔
      ∀ l ∈ es,reading l (residuesOf q (seed n a)) ≠ l.2 from
        forall₂_congr fun r _ => output_models q r _ same,
      project_exact e]
    refine exists_congr fun b => ?_
    obtain ⟨covered,sourced⟩ := pack_spec packed
    constructor
    · intro yes r hr
      obtain ⟨l,hl,tag⟩ := covered r hr
      exact (label_models (size r hr) (incident r hr) same tag a b).mpr (yes l hl)
    · intro yes l hl
      obtain ⟨r,hr,tag⟩ := sourced l hl
      exact (label_models (size r hr) (incident r hr) same tag a b).mp (yes r hr)

theorem basis_spec {j : Nat} {rs : System} {q : Basis} (hit : basis j rs = some q) :
    q.1 ∈ rs.map (tail j) ∧ q.2 ∈ rs.map (tail j) ∧ multiples q.1 q.2 = false := by
  unfold basis at hit
  dsimp only at hit
  obtain ⟨u,first,second⟩ := Option.bind_eq_some_iff.mp hit
  cases e : (rs.map (tail j)).find? (fun v => !multiples u v) with
  | none => simp [e] at second
  | some v =>
    simp only [e,Option.map_some,Option.some.injEq] at second
    subst q
    have found : (!multiples u v) = true := List.find?_some (p := fun v => !multiples u v) e
    exact ⟨List.mem_of_find?_eq_some first,List.mem_of_find?_eq_some e,by
      simpa only [Bool.not_eq_true'] using found⟩

theorem basis_width {n j : Nat} {q : Basis} {rs : System} (size : Width n rs)
    (hit : basis j rs = some q) : q.1.length = n ∧ q.2.length = n := by
  obtain ⟨u,hu,e₁⟩ := List.mem_map.mp (basis_spec hit).1
  obtain ⟨v,hv,e₂⟩ := List.mem_map.mp (basis_spec hit).2.1
  simp [← e₁,← e₂,tail,ParallelPivot.scaled,size u hu,size v hv]

theorem lift_width {n j : Nat} {q : Basis} {rs out : System}
    (size : q.1.length = n ∧ q.2.length = n) (hit : lift j q rs = some out) : Width n out := by
  cases p : pack j q rs with
  | none => simp [lift,p] at hit
  | some ls =>
    cases h : project ls with
    | none => simp [lift,p,h] at hit
    | some es =>
      have eq : out = es.map (emitRow q) := by simpa [lift,p,h,eq_comm] using hit
      intro r hr
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp (eq ▸ hr)
      simp [emitRow,combination,size.1,size.2]

theorem plan_width {n j : Nat} {rows out : System} (size : Width n rows)
    (hit : plan rows j = some out) : Width n out := by
  obtain ⟨q,b,c⟩ := Option.bind_eq_some_iff.mp hit
  cases e : lift j q (owners rows j) with
  | none => simp [e] at c
  | some extra =>
    have eq : out = ParallelPivot.replace rows j extra := by simpa [e,eq_comm] using c
    have dims := basis_width (fun r hr => size r (List.mem_filter.mp hr).1) b
    intro r hr
    rcases List.mem_append.mp (eq ▸ hr) with inside | inside
    · exact size r (List.mem_filter.mp inside).1
    · exact lift_width dims e r inside

theorem plan_exact {n j : Nat} {rows out : System} (size : Width n rows)
    (hit : plan rows j = some out) : Accepts n out ↔ Accepts n rows := by
  obtain ⟨q,b,c⟩ := Option.bind_eq_some_iff.mp hit
  cases e : lift j q (owners rows j) with
  | none => simp [e] at c
  | some extra =>
    obtain rfl := (Option.some.inj (show some (ParallelPivot.replace rows j extra) = some out from by
      simpa [e] using c)).symm
    have owner {r : Row} (h : r ∈ owners rows j) : r ∈ rows ∧ reads r j = true :=
      List.mem_filter.mp h
    have dims := basis_width (fun r hr => size r (owner hr).1) b
    have same := dims.1.trans dims.2.symm
    have access := lift_exact (fun r hr => size r (owner hr).1) (fun _ hr => (owner hr).2) same e
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨v,inside⟩ := (access a).mp (fun r hr => model r (List.mem_append.mpr (Or.inr hr)))
      refine ⟨patch a j v,fun r hr => ?_⟩
      cases h : reads r j with
      | false =>
        rw [Peel.unread_value (size r hr) a j v h]
        exact model r (List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hr,by simp [h]⟩)))
      | true => exact inside r (List.mem_filter.mpr ⟨hr,h⟩)
    · rintro ⟨a,model⟩
      have self : patch a j (a j) = a := by
        funext i
        by_cases h : i = j <;> simp [patch,h]
      have inside := (access a).mpr ⟨a j,by simpa only [self] using fun r hr => model r (owner hr).1⟩
      refine ⟨a,fun r hr => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact model r (List.mem_filter.mp hr).1
      · exact inside r hr

theorem step_exact {n : Nat} {rows : System} (size : Width n rows) :
    Accepts n (step n rows) ↔ Accepts n rows := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j =>
    cases e : plan rows j with
    | none => simp [step,h,e]
    | some out => simpa [step,h,e] using plan_exact size e

end CanonicalResidual.ModThreeDense.PairMasks.PlanePivot
