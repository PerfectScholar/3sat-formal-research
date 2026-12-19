import ModThreePairMasksPeelSolve

/-! Project a shared Boolean coordinate by compiling the joint relation
on its boundary. Only the boundary patterns and the two readings are tested. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket

open Cslib.Logic.PL Cslib.Complexity
open CoordinateMasks (active)
open Peel (patch reads owners erase Accepts)

set_option maxHeartbeats 2100000
set_option maxRecDepth 16500

def boundary (n j : Nat) (rs : System) : List Nat :=
  (List.range n).filter fun i => i != j && rs.any (fun r => reads r i)

def label (ports : List Nat) (d : Bool × Bool) : Clause Nat := ports.zip [d.1,d.2]

def reading (w : Clause Nat) (i : Nat) : Bool :=
  ((w.find? (fun p => p.1 == i)).map Prod.snd).getD false

def score (r : Row) (w : Clause Nat) : F :=
  ((active r.coeffs 0).map fun p => p.1 * bit (reading w p.2)).sum - r.rhs

def arm (rs : System) (j : Nat) (b : Bool) (w : Clause Nat) : Bool :=
  rs.all (fun r => score r ((j,b)::w) != 2)

def admits (rs : System) (j : Nat) (w : Clause Nat) : Bool :=
  arm rs j false w || arm rs j true w

def deny (w : Clause Nat) : Clause Nat := w.map (fun p => (p.1,!p.2))

def table (rs : System) (j : Nat) (ports : List Nat) : CNF Nat :=
  (pairs.filter fun d => !admits rs j (label ports d)).map (fun d => deny (label ports d))

def compile (n : Nat) (rows : System) (j : Nat) : Option (CNF Nat) :=
  let outside := erase rows j
  let bucket := owners rows j
  let ports := boundary n j bucket
  if outside.all available && Decidable.decide (ports.length ≤ 2) then
    some (Contract.core outside ++ table bucket j ports)
  else none

def choose (n : Nat) (rows : System) : Option Nat :=
  (List.range n).find? (fun j => (compile n rows j).isSome)

def resolve (n : Nat) (rows : System) : Option Bool :=
  ((choose n rows).bind (compile n rows)).map TwoSAT.solve

def Matches (w : Clause Nat) (a : Nat → Bool) : Prop := ∀ p ∈ w,a p.1 = p.2

private theorem label_keys (ports : List Nat) (d : Bool × Bool) (cap : ports.length ≤ 2) :
    (label ports d).map Prod.fst = ports := by
  rcases ports with _ | ⟨i,_ | ⟨k,_ | ⟨l,ls⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at cap

private theorem label_matches (ports : List Nat) (a : Nat → Bool) (cap : ports.length ≤ 2) :
    ∃ d,Matches (label ports d) a := by
  rcases ports with _ | ⟨i,_ | ⟨k,_ | ⟨l,ls⟩⟩⟩
  · exact ⟨(false,false),by simp [Matches,label]⟩
  · exact ⟨(a i,false),by simp [Matches,label]⟩
  · exact ⟨(a i,a k),by simp [Matches,label]⟩
  · simp at cap

theorem found_reading {w : Clause Nat} {a : Nat → Bool} {i : Nat}
    (matched : Matches w a) (used : i ∈ w.map Prod.fst) : reading w i = a i := by
  induction w with
  | nil => simp at used
  | cons p ws ih =>
    by_cases same : p.1 = i
    · simpa [reading,same] using (matched p (by simp)).symm
    · have hit := (List.mem_cons.mp used).resolve_left (Ne.symm same)
      simpa [reading,List.find?_cons,same] using ih (fun l hl => matched l (by simp [hl])) hit

private theorem active_reads (r : Row) {p : F × Nat} (hp : p ∈ active r.coeffs 0) :
    reads r p.2 = true := by
  obtain ⟨used,nonzero⟩ := List.mem_filter.mp hp
  have idx := List.mem_zipIdx_iff_getElem?.mp used
  have got : r.coeffs.getD p.2 0 = p.1 := by
    simp [List.getD_eq_getElem?_getD,idx]
  unfold reads
  rw [got]
  exact nonzero

private theorem score_exact {n j : Nat} {rs : System} {a : Nat → Bool} {r : Row}
    (size : Width n rs) (hr : r ∈ rs) {w : Clause Nat}
    (keys : w.map Prod.fst = boundary n j rs) (hit : Matches w a) (b : Bool) :
    score r ((j,b)::w) = value r (seed n (patch a j b)) := by
  rw [CoordinateMasks.value_active]
  unfold score
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [bit_at _ (active_lt (size r hr) hp)]
  by_cases same : p.2 = j
  · simp [reading,patch,same]
  · have inBoundary : p.2 ∈ boundary n j rs :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (active_lt (size r hr) hp),by
        simp [same,List.any_eq_true]
        exact ⟨r,hr,active_reads r hp⟩⟩
    have readsWord : reading w p.2 = a p.2 := found_reading hit (by rwa [keys])
    have off : j ≠ p.2 := Ne.symm same
    simpa [reading,patch,List.find?_cons,same,off] using congrArg (fun b => p.1 * bit b) readsWord

theorem admits_exact {n j : Nat} {rs : System} {a : Nat → Bool}
    (size : Width n rs) {w : Clause Nat} (keys : w.map Prod.fst = boundary n j rs)
    (hit : Matches w a) :
    admits rs j w = true ↔ ∃ b,∀ r ∈ rs,value r (seed n (patch a j b)) ≠ 2 := by
  have side (b : Bool) : arm rs j b w = true ↔ ∀ r ∈ rs,value r (seed n (patch a j b)) ≠ 2 := by
    simp only [arm,List.all_eq_true,bne_iff_ne]
    exact forall₂_congr fun r hr => by rw [score_exact size hr keys hit b]
  simp only [admits,Bool.or_eq_true,side,Bool.exists_bool]

theorem deny_exact (w : Clause Nat) (a : Nat → Bool) :
    (deny w).eval a = true ↔ ¬ Matches w a := by
  simp only [deny,Matches,Clause.eval_eq_true_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,used,rfl⟩,yes⟩ held
    change a p.1 = !p.2 at yes
    rw [held p used] at yes
    cases p.2 <;> simp at yes
  · intro h
    push Not at h
    obtain ⟨p,used,off⟩ := h
    refine ⟨(p.1,!p.2),⟨p,used,rfl⟩,?_⟩
    cases hp : p.2 <;> cases ha : a p.1 <;> simp_all

theorem table_width (rs : System) (j : Nat) (ports : List Nat) :
    ∀ c ∈ table rs j ports,c.length ≤ 2 := by
  intro c hc
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  simp [deny,label,List.length_zip]

theorem table_exact {n j : Nat} {rs : System} (size : Width n rs)
    (cap : (boundary n j rs).length ≤ 2) (a : Nat → Bool) :
    (table rs j (boundary n j rs)).eval a = true ↔
      ∃ b,∀ r ∈ rs,value r (seed n (patch a j b)) ≠ 2 := by
  let ports := boundary n j rs
  constructor
  · intro yes
    obtain ⟨d,matched⟩ := label_matches ports a cap
    apply (admits_exact (n := n) (j := j) size (label_keys ports d cap) matched).mp
    by_contra! denied
    have included : deny (label ports d) ∈ table rs j ports := List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨mem_pairs d,by simpa using denied⟩,rfl⟩
    exact (deny_exact _ a).mp ((CNF.eval_eq_true_iff ..).mp yes _ included) matched
  · intro can
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨d,used,rfl⟩ := List.mem_map.mp hc
    apply (deny_exact _ a).mpr
    intro matched
    have good := (admits_exact (n := n) (j := j) size (label_keys ports d cap) matched).mpr can
    have stopped := (List.mem_filter.mp used).2
    change (!admits rs j (label ports d)) = true at stopped
    simp [good] at stopped

private theorem compose_exact {n j : Nat} {rows : System} (size : Width n rows)
    (small : ∀ r ∈ erase rows j,available r = true)
    (cap : (boundary n j (owners rows j)).length ≤ 2) :
    (Contract.core (erase rows j) ++ table (owners rows j) j (boundary n j (owners rows j))).Satisfiable ↔
      Accepts n rows := by
  have outside : Width n (erase rows j) := fun r h => size r (List.mem_filter.mp h).1
  have inside : Width n (owners rows j) := fun r h => size r (List.mem_filter.mp h).1
  have outer (a : Nat → Bool) : (Contract.core (erase rows j)).eval a = true ↔
      ∀ r ∈ erase rows j,value r (seed n a) ≠ 2 := by
    simp only [Contract.core,CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun r hr => rowsFor_eval (outside r hr) (small r hr) a
  constructor
  · rintro ⟨a,ha⟩
    rw [CNF.eval_append,Bool.and_eq_true] at ha
    obtain ⟨keep,ex⟩ := ha
    obtain ⟨b,bucket⟩ := (table_exact inside cap a).mp ex
    refine ⟨patch a j b,fun r hr => ?_⟩
    cases h : reads r j with
    | false =>
      rw [Peel.unread_value (size r hr) a j b h]
      exact (outer a).mp keep r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    | true => exact bucket r (List.mem_filter.mpr ⟨hr,h⟩)
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨(outer a).mpr (fun r hr => ha r (List.mem_filter.mp hr).1), (table_exact inside cap a).mpr ?_⟩
    refine ⟨a j,fun r hr => ?_⟩
    have same : patch a j (a j) = a := by
      funext i
      by_cases h : i = j <;> simp [patch,h]
    rw [same]
    exact ha r (List.mem_filter.mp hr).1

theorem compile_exact {n j : Nat} {rows : System} (size : Width n rows) {f : CNF Nat}
    (out : compile n rows j = some f) : f.Satisfiable ↔ Accepts n rows := by
  unfold compile at out
  dsimp only at out
  split at out
  · rename_i packed
    obtain rfl := (Option.some.inj out).symm
    obtain ⟨small,cap⟩ := Bool.and_eq_true_iff.mp packed
    exact compose_exact size (List.all_eq_true.mp small) (of_decide_eq_true cap)
  · simp at out

theorem compile_width {n j : Nat} {rows : System} {f : CNF Nat}
    (out : compile n rows j = some f) : ∀ c ∈ f,c.length ≤ 2 := by
  unfold compile at out
  dsimp only at out
  split at out
  ·
    obtain rfl := (Option.some.inj out).symm
    intro c hc
    exact (List.mem_append.mp hc).elim (Contract.core_width _ c)
      (table_width _ _ _ c)
  · simp at out

theorem resolve_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : resolve n rows = some b) : b = true ↔ Accepts n rows := by
  obtain ⟨f,compiled,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨j,_,out⟩ := Option.bind_eq_some_iff.mp compiled
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (compile_width out)]
  exact compile_exact size out

end CanonicalResidual.ModThreeDense.PairMasks.Bucket
