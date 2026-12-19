import ModThreePairMasksPeel

/-! A Boolean pivot can be projected without expanding its boundary when
all incident affine rows become parallel after normalizing its coefficient. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot

open Peel (patch reads owners erase Accepts)

set_option maxHeartbeats 2250000
set_option maxRecDepth 17000

abbrev Table := Bool × Bool × Bool

def scale (j : Nat) (r : Row) : F := r.coeffs.getD j 0

def scaled (j : Nat) (r : Row) : List F := r.coeffs.map (fun c => scale j r * c)

def pole (j : Nat) (r : Row) : F := scale j r * (r.rhs + 2)

def blocked (j : Nat) (rs : System) (v : F) : Bool :=
  rs.any (fun r => pole j r == v)

def table (j : Nat) (rs : System) : Table :=
  (blocked j rs 0,blocked j rs 1,blocked j rs 2)

def lookup (d : Table) (v : F) : Bool :=
  if v == 0 then d.1 else if v == 1 then d.2.1 else d.2.2

/-- No output row, a constant contradiction, or one forbidden residue. -/
def summary (d : Table) : Option (Option F) :=
  if d.1 && d.2.1 && d.2.2 then some none
  else if d.1 && d.2.1 then some (some 0)
  else if d.2.1 && d.2.2 then some (some 1)
  else if d.2.2 && d.1 then some (some 2)
  else none

def emit (cs : List F) (d : Table) : System :=
  match summary d with
  | none => []
  | some none => [⟨cs.map (fun _ => 0),1⟩]
  | some (some v) => [⟨cs,v - 2⟩]

def plan (j : Nat) (rs : System) : Option System :=
  let cs := scaled j (rs.headD ⟨[],0⟩)
  if !rs.isEmpty && rs.all (fun r => scaled j r == cs) then
    some (emit (cs.set j 0) (table j rs))
  else none

def choose (n : Nat) (rows : System) : Option Nat :=
  (List.range n).find? (fun j => (plan j (owners rows j)).isSome)

def replace (rows : System) (j : Nat) (extra : System) : System := erase rows j ++ extra

def step (n : Nat) (rows : System) : System :=
  ((choose n rows).bind (fun j => (plan j (owners rows j)).map (replace rows j))).getD rows

def trim (n : Nat) (rows : System) : System := (step n)^[rows.length] rows

private theorem residues : ∀ v : F,v = 0 ∨ v = 1 ∨ v = 2 := by decide +kernel

private theorem inverse_self : ∀ c : F,c ≠ 0 → c * c = 1 := by decide +kernel

private theorem dot_scale (c : F) (cs ys : List F) :
    dot (cs.map (fun v => c*v)) ys = c * dot cs ys := by
  induction cs generalizing ys with
  | nil => cases ys <;> simp [dot]
  | cons head cs ih =>
    cases ys with
    | nil => simp [dot]
    | cons y ys => simp only [List.map_cons,dot,ih]; ring

private theorem dot_zeroed (cs ys : List F) (j : Nat) :
    dot (cs.set j 0) ys = dot cs ys - cs.getD j 0 * ys.getD j 0 := by
  induction cs generalizing ys j with
  | nil => cases ys <;> simp [dot]
  | cons x cs ih =>
    cases ys with
    | nil => simp [dot]
    | cons y ys =>
      cases j with
      | zero => simp [dot]
      | succ j => simp only [List.set_cons_succ,dot,List.getD_cons_succ,ih]; ring

private theorem dot_all_zero (cs ys : List F) :
    dot (cs.map (fun _ => 0)) ys = 0 := by
  simpa only [zero_mul] using dot_scale (0 : F) cs ys

private theorem scaled_entry (j : Nat) (r : Row) :
    (scaled j r).getD j 0 = scale j r * scale j r := by
  simpa only [scaled,scale,mul_zero] using
    (List.getD_map r.coeffs 0 (fun v => scale j r * v) (n := j))

private theorem patch_zeroed (cs : List F) (n : Nat) (a : Nat → Bool) (j : Nat) (b : Bool)
    (size : cs.length = n) :
    dot (cs.set j 0) (seed n (patch a j b)) = dot (cs.set j 0) (seed n a) := by
  let row : Row := ⟨cs.set j 0,0⟩
  have w : row.coeffs.length = n := by simp [row,size]
  have off : reads row j = false := by
    by_cases inRange : j < cs.length
    · simp [reads,row,List.getD_eq_getElem?_getD,inRange]
    · have none : (cs.set j 0)[j]? = none := List.getElem?_eq_none (by simpa using inRange)
      simp [reads,row,List.getD_eq_getElem?_getD,none]
  simpa only [row,value,sub_zero] using Peel.unread_value w a j b off

theorem row_exact {n j : Nat} {r : Row} {cs : List F}
    (size : r.coeffs.length = n) (seen : reads r j = true) (same : scaled j r = cs)
    (a : Nat → Bool) (b : Bool) :
    value r (seed n (patch a j b)) ≠ 2 ↔ dot (cs.set j 0) (seed n a) + bit b ≠ pole j r := by
  have nonzero : scale j r ≠ 0 := by simpa [reads,scale] using seen
  have fit : j < n := by
    by_contra! off
    have none : r.coeffs[j]? = none := List.getElem?_eq_none (by simpa [size] using off)
    exact nonzero (by simp [scale,List.getD_eq_getElem?_getD,none])
  have csWidth : cs.length = n := by rw [← same]; simp [scaled,size]
  have pivot : cs.getD j 0 = 1 := by rw [← same,scaled_entry,inverse_self _ nonzero]
  have inner : dot cs (seed n (patch a j b)) = dot (cs.set j 0) (seed n a) + bit b := by
    have split := dot_zeroed cs (seed n (patch a j b)) j
    rw [patch_zeroed cs n a j b csWidth,pivot,one_mul,bit_at _ fit] at split
    simp only [patch,ite_true] at split
    linear_combination -split
  rw [← inner,← same]
  change dot r.coeffs (seed n (patch a j b)) - r.rhs ≠ 2 ↔
    dot (r.coeffs.map _) (seed n (patch a j b)) ≠ pole j r
  rw [dot_scale,pole]
  apply not_congr
  rw [sub_eq_iff_eq_add,add_comm (2 : F) r.rhs]
  exact ⟨congrArg (fun v => scale j r * v),mul_left_cancel₀ nonzero⟩

theorem lookup_table (j : Nat) (rs : System) (v : F) :
    lookup (table j rs) v = false ↔ ∀ r ∈ rs,pole j r ≠ v := by
  have one (u : F) : blocked j rs u = false ↔ ∀ r ∈ rs,pole j r ≠ u := by
    simp [blocked,List.any_eq_false]
  have off : (2 : F) ≠ 0 := by decide +kernel
  have off' : (2 : F) ≠ 1 := by decide +kernel
  rcases residues v with rfl | rfl | rfl <;> simpa [lookup,table,off,off'] using one _

private def permitted (d : Table) (t : F) : Bool :=
  match summary d with
  | none => true
  | some none => false
  | some (some v) => t != v

private theorem permitted_exact : ∀ (d : Table) (t : F),permitted d t = true ↔
    (∃ b : Bool,lookup d (t + bit b) = false) := by decide +kernel

private theorem emit_eval (cs ys : List F) (d : Table) :
    (∀ r ∈ emit cs d,value r ys ≠ 2) ↔ permitted d (dot cs ys) = true := by
  cases h : summary d with
  | none => simp [emit,permitted,h]
  | some out =>
    cases out with
    | none =>
      simp only [emit,permitted,h,List.mem_singleton,forall_eq,value,dot_all_zero]
      decide +kernel
    | some v =>
      simp only [emit,permitted,h,List.mem_singleton,forall_eq,bne_iff_ne,value]
      exact not_congr (by constructor <;> intro e <;> linear_combination e)

theorem emit_size (cs : List F) (d : Table) : (emit cs d).length ≤ 1 := by
  unfold emit
  split <;> simp

theorem emit_width (cs : List F) (d : Table) : Width cs.length (emit cs d) := by
  intro r hr
  unfold emit at hr
  split at hr <;> simp_all

theorem plan_spec {j : Nat} {rs extra : System} (hit : plan j rs = some extra) :
    ∃ first rest,rs = first :: rest ∧
      (∀ r ∈ rs,scaled j r = scaled j first) ∧
      extra = emit ((scaled j first).set j 0) (table j rs) := by
  cases rs with
  | nil => simp [plan] at hit
  | cons first rest =>
    by_cases good : ∀ r ∈ first :: rest,scaled j r = scaled j first
    · refine ⟨first,rest,rfl,good,?_⟩
      have check : (first :: rest).all (fun r => scaled j r == scaled j first) = true :=
        List.all_eq_true.mpr fun r hr => beq_iff_eq.mpr (good r hr)
      simpa only [plan,List.headD_cons,List.isEmpty_cons,Bool.not_false,Bool.true_and,check,
        Bool.true_eq,ite_true,Option.some.injEq] using hit.symm
    · have check : (first :: rest).all (fun r => scaled j r == scaled j first) ≠ true :=
        fun h => good fun r hr => beq_iff_eq.mp (List.all_eq_true.mp h r hr)
      simp [plan,check] at hit

theorem plan_projects {n j : Nat} {rs extra : System} (size : Width n rs)
    (incident : ∀ r ∈ rs,reads r j = true) (hit : plan j rs = some extra) (a : Nat → Bool) :
    (∀ r ∈ extra,value r (seed n a) ≠ 2) ↔
      ∃ b,∀ r ∈ rs,value r (seed n (patch a j b)) ≠ 2 := by
  obtain ⟨first,rest,shape,same,out⟩ := plan_spec hit
  rw [out,emit_eval,permitted_exact]
  exact exists_congr fun b => (lookup_table _ _ _).trans
    (forall₂_congr fun r hr => (not_congr eq_comm).trans
      (row_exact (size r hr) (incident r hr) (same r hr) a b).symm)

theorem replace_exact {n j : Nat} {rows extra : System} (size : Width n rows)
    (hit : plan j (owners rows j) = some extra) :
    Accepts n (replace rows j extra) ↔ Accepts n rows := by
  have owner {r : Row} (h : r ∈ owners rows j) : r ∈ rows ∧ reads r j = true :=
    List.mem_filter.mp h
  have project (a : Nat → Bool) := plan_projects (fun r hr => size r (owner hr).1)
    (fun _ hr => (owner hr).2) hit a
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,inside⟩ := (project a).mp (fun r hr => model r (List.mem_append.mpr (Or.inr hr)))
    refine ⟨patch a j b,fun r hr => ?_⟩
    cases read : reads r j with
    | true => exact inside r (List.mem_filter.mpr ⟨hr,read⟩)
    | false =>
      rw [Peel.unread_value (size r hr) a j b read]
      exact model r (List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hr,by simp [read]⟩)))
  · rintro ⟨a,model⟩
    have self : patch a j (a j) = a := by
      funext i
      by_cases h : i = j <;> simp [patch,h]
    have inside := (project a).mpr ⟨a j,by simpa only [self] using fun r hr => model r (owner hr).1⟩
    refine ⟨a,fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact model r (List.mem_filter.mp hr).1
    · exact inside r hr

theorem replace_width {n j : Nat} {rows extra : System} (size : Width n rows)
    (hit : plan j (owners rows j) = some extra) : Width n (replace rows j extra) := by
  obtain ⟨first,rest,shape,_,out⟩ := plan_spec hit
  have mem : first ∈ owners rows j := by simp [shape]
  have dims : ((scaled j first).set j 0).length = n := by
    simp [scaled,size first (List.mem_filter.mp mem).1]
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact size r (List.mem_filter.mp hr).1
  · rw [← dims]
    exact emit_width _ _ r (out ▸ hr)

theorem step_width {n : Nat} {rows : System} (size : Width n rows) : Width n (step n rows) := by
  cases h : choose n rows with
  | none => simpa [step,h] using size
  | some j =>
    cases f : plan j (owners rows j) with
    | none => simpa [step,h,f] using size
    | some out => simpa [step,h,f] using replace_width size f

theorem step_exact {n : Nat} {rows : System} (size : Width n rows) :
    Accepts n (step n rows) ↔ Accepts n rows := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j =>
    cases f : plan j (owners rows j) with
    | none => simp [step,h,f]
    | some out => simpa [step,h,f] using replace_exact size f

private theorem singleton_summary : ∀ v : F,summary (v == 0,v == 1,v == 2) = none := by
  decide +kernel

theorem plan_decreases {j : Nat} {rs out : System} (hit : plan j rs = some out) :
    out.length < rs.length := by
  obtain ⟨first,rest,shape,_,eq⟩ := plan_spec hit
  cases rest with
  | nil =>
    rw [eq,shape]
    have d : table j [first] = (pole j first == 0,pole j first == 1,pole j first == 2) := by
      simp [table,blocked]
    simp [emit,d,singleton_summary]
  | cons r rest =>
    have cap : out.length ≤ 1 := eq ▸ emit_size _ _
    rw [shape]
    simp only [List.length_cons]
    omega

private theorem split_length (rows : System) (j : Nat) :
    (erase rows j).length + (owners rows j).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    cases h : reads r j <;> simp [erase,owners,h] at * <;> omega

theorem step_decreases {n j : Nat} {rows : System} (hit : choose n rows = some j) :
    (step n rows).length < rows.length := by
  have ready : (plan j (owners rows j)).isSome = true :=
    List.find?_some (p := fun j => (plan j (owners rows j)).isSome) hit
  obtain ⟨out,read⟩ := Option.isSome_iff_exists.mp ready
  have dec := plan_decreases read
  have total := split_length rows j
  simpa [step,hit,read,replace] using
    (show (erase rows j).length + out.length < rows.length by omega)

theorem iterate_width {n : Nat} {rows : System} (size : Width n rows) (fuel : Nat) :
    Width n ((step n)^[fuel] rows) := by
  induction fuel with
  | zero => exact size
  | succ i ih => rw [Function.iterate_succ_apply']; exact step_width ih

theorem iterate_exact {n : Nat} {rows : System} (size : Width n rows) (fuel : Nat) :
    Accepts n ((step n)^[fuel] rows) ↔ Accepts n rows := by
  induction fuel with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (step_exact (iterate_width size i)).trans ih

theorem trim_exact {n : Nat} {rows : System} (size : Width n rows) :
    Accepts n (trim n rows) ↔ Accepts n rows := iterate_exact size rows.length

private theorem iterate_stops (n : Nat) (rows : System) (fuel : Nat) (count : rows.length ≤ fuel) :
    choose n ((step n)^[fuel] rows) = none := by
  induction fuel generalizing rows with
  | zero =>
    have empty : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty,choose,owners,plan,List.find?_eq_none]
  | succ fuel ih =>
    cases hit : choose n rows with
    | none =>
      have hold : step n rows = rows := by simp [step,hit]
      rw [Function.iterate_fixed hold]
      exact hit
    | some j =>
      have dec := step_decreases hit
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem trim_stops (n : Nat) (rows : System) : choose n (trim n rows) = none :=
  iterate_stops n rows rows.length (Nat.le_refl _)

end CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot
