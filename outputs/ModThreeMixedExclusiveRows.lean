import ModThreeMixedExclusiveChoice

/-! Compile an affine row on a certified mutually exclusive support using
its zero case and its single-coordinate cases. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveRows

open Cslib.Logic.PL Cslib.Complexity
open PairMasks (bit seed available)
open CoordinateMasks (active coordinates value_active)
open Signatures (Trace trace prepare prepare_exact)
open PinSummary.ExteriorScope
open ExclusiveChoice (Scope Demands Exclusive ports check compress accept Hits)

set_option maxHeartbeats 3400000
set_option maxRecDepth 14000

def permits (r : Row) (c : F) : Bool := c - r.rhs != 2

def unit (p : F × Nat) : Clause Nat := [(p.2,false)]

def compileRow (r : Row) : CNF Nat :=
  let ts := active r.coeffs 0
  if permits r 0 then
    (ts.filter fun p => !permits r p.1).map unit
  else
    [(ts.filter fun p => permits r p.1).map fun p => (p.2,true)]

theorem compileRow_literal_count (r : Row) :
    (compileRow r).flatten.length ≤ (active r.coeffs 0).length := by
  have units (ts : List (F × Nat)) : (ts.map unit).flatten.length = ts.length := by
    induction ts with
    | nil => rfl
    | cons p ts ih => simp [unit,ih,Nat.add_comm]
  unfold compileRow
  dsimp only
  split
  · rw [units]
    exact List.length_filter_le ..
  · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_map] using
      (List.length_filter_le (p := fun p : F × Nat => permits r p.1) (active r.coeffs 0))

private theorem unit_encoding (a : Nat → Bool) (ts : List (F × Nat)) (test : (F × Nat) → Bool) :
    CNF.eval a ((ts.filter test).map unit) = true ↔
      ∀ p ∈ ts,test p = true → a p.2 = false := by
  rw [CNF.eval_map_eq_true_iff]
  simp [unit,List.mem_filter,Clause.eval_cons,Literal.eval,and_imp]

private theorem demand_encoding (a : Nat → Bool) (ts : List (F × Nat)) (test : (F × Nat) → Bool) :
    CNF.eval a [((ts.filter test).map fun p => (p.2,true))] = true ↔
      ∃ p ∈ ts,test p = true ∧ a p.2 = true := by
  simp [Clause.eval_eq_true_iff,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨i,⟨c,used,fits⟩,on⟩
    exact ⟨c,i,used,fits,on⟩
  · rintro ⟨c,i,used,fits,on⟩
    exact ⟨i,⟨c,used,fits⟩,on⟩

private theorem permits_exact (r : Row) (c : F) : permits r c = true ↔ c - r.rhs ≠ 2 := by
  simp [permits]

private theorem active_sum (r : Row) {n : Nat} (width : r.coeffs.length = n) (a : Nat → Bool) :
    value r (seed n a) = ((active r.coeffs 0).map (fun p => p.1 * bit (a p.2))).sum - r.rhs := by
  rw [value_active]
  congr 2
  apply List.map_congr_left
  intro p used
  rw [PairMasks.bit_at a (PairMasks.active_lt width used)]

private theorem active_index {r : Row} {p q : F × Nat}
    (hp : p ∈ active r.coeffs 0) (hq : q ∈ active r.coeffs 0) (same : p.2 = q.2) : p = q := by
  have found := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hp).1
  have other := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hq).1
  rw [same,other] at found
  exact Prod.ext (Option.some.inj found.symm) same

private theorem sum_default (ts : List (F × Nat)) (a : Nat → Bool)
    (off : ∀ p ∈ ts,a p.2 = false) : (ts.map fun p => p.1 * bit (a p.2)).sum = 0 := by
  have zero : (ts.map fun p => p.1 * bit (a p.2)) = ts.map (fun _ => 0) := by
    apply List.map_congr_left
    intro p hp
    simp [off p hp,bit]
  simp [zero]

private theorem sum_chosen {ts : List (F × Nat)} {a : Nat → Bool} {p : F × Nat}
    (distinct : (ts.map Prod.snd).Nodup) (selected : p ∈ ts) (on : a p.2 = true)
    (only : ∀ q ∈ ts,a q.2 = true → q = p) :
    (ts.map fun q => q.1 * bit (a q.2)).sum = p.1 := by
  induction ts with
  | nil => simp at selected
  | cons q qs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp selected with rfl | tail
    · have off (v : F × Nat) (hv : v ∈ qs) : a v.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have eq := only v (List.mem_cons_of_mem _ hv) yes
        exact distinct.1 (eq ▸ List.mem_map_of_mem hv)
      rw [List.map_cons,List.sum_cons,sum_default qs a off]
      simp [on,bit]
    · have off : a q.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have eq := only q List.mem_cons_self yes
        exact distinct.1 (eq.symm ▸ List.mem_map_of_mem tail)
      have tailValue := ih distinct.2 tail (fun v hv => only v (List.mem_cons_of_mem _ hv))
      rw [List.map_cons,List.sum_cons,tailValue]
      simp [off,bit]

theorem compileRow_exact {r : Row} {n : Nat} (width : r.coeffs.length = n)
    (a : Nat → Bool) (once : Exclusive (ports r) a) :
    (compileRow r).eval a = true ↔ value r (seed n a) ≠ 2 := by
  let ts := active r.coeffs 0
  have unfoldValue := active_sum r width a
  change value r (seed n a) = (ts.map fun p => p.1 * bit (a p.2)).sum - r.rhs at unfoldValue
  unfold compileRow
  change CNF.eval a (if permits r 0 then (ts.filter fun p => !permits r p.1).map unit
    else [(ts.filter fun p => permits r p.1).map fun p => (p.2,true)]) = true ↔ _
  by_cases chosen : ∃ p ∈ ts,a p.2 = true
  · obtain ⟨p,hp,on⟩ := chosen
    have only (q : F × Nat) (hq : q ∈ ts) (yes : a q.2 = true) : q = p :=
      active_index hq hp (once q.2 (List.mem_map_of_mem hq) p.2 (List.mem_map_of_mem hp) yes on)
    have distinct : (ts.map Prod.snd).Nodup :=
      ((List.filter_sublist : ts.Sublist r.coeffs.zipIdx).map Prod.snd).nodup
        (List.nodup_zipIdx_map_snd r.coeffs)
    rw [unfoldValue,sum_chosen distinct hp on only,← permits_exact]
    split
    · rw [unit_encoding]
      constructor
      · intro model
        cases fit : permits r p.1
        · have off := model p hp (by simp [fit])
          simp [on] at off
        · rfl
      · intro good q hq bad
        apply Bool.eq_false_iff.mpr
        intro yes
        have eq := only q hq yes
        simp [eq,good] at bad
    · rw [demand_encoding]
      constructor
      · rintro ⟨q,hq,good,yes⟩
        simpa only [only q hq yes] using good
      · intro good
        exact ⟨p,hp,good,on⟩
  · have off (p : F × Nat) (hp : p ∈ ts) : a p.2 = false :=
      Bool.eq_false_iff.mpr (fun yes => chosen ⟨p,hp,yes⟩)
    rw [unfoldValue,sum_default ts a off,← permits_exact]
    split
    · rename_i yes
      rw [unit_encoding]
      exact ⟨fun _ => yes,fun _ p hp _ => off p hp⟩
    · rename_i no
      rw [demand_encoding]
      exact ⟨fun ⟨p,hp,_,on⟩ => (chosen ⟨p,hp,on⟩).elim,fun yes => (no yes).elim⟩

def compiled (rs : System) : CNF Nat := rs.flatMap compileRow

def short (d : Clause Nat) : Bool := Decidable.decide (d.length ≤ 2)

def positive (xs : Scope) : Clause Nat := xs.map fun i => (i,true)

def binary (h : CNF Nat) : CNF Nat := h.filter short

def demands (h : CNF Nat) : Demands :=
  (h.filter fun d => !short d).map fun d => d.map Prod.fst

theorem compileRow_long {r : Row} {d : Clause Nat} (member : d ∈ compileRow r)
    (wide : short d = false) : positive (d.map Prod.fst) = d := by
  unfold compileRow at member
  split at member
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp member
    simp [unit,short] at wide
  · have eq := List.mem_singleton.mp member
    simp [eq,positive,List.map_map,Function.comp_def]

private theorem positive_eval (a : Nat → Bool) (xs : Scope) :
    (positive xs).eval a = true ↔ Hits xs a := by
  simp [positive,Hits,Clause.eval_eq_true_iff,List.mem_map]

theorem compiled_eval (rs : System) (a : Nat → Bool) :
    (compiled rs).eval a = true ↔
      (binary (compiled rs)).eval a = true ∧ ∀ xs ∈ demands (compiled rs),Hits xs a := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro full
    refine ⟨fun d hd => full d (List.mem_filter.mp hd).1,?_⟩
    intro xs used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
    obtain ⟨here,wide⟩ := List.mem_filter.mp hd
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp here
    have notShort : short d = false := by cases h : short d <;> simp [h] at wide ⊢
    rw [← positive_eval a,compileRow_long hr notShort]
    exact full d here
  · rintro ⟨front,back⟩ d here
    cases small : short d
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp here
      have seen : d.map Prod.fst ∈ demands (compiled rs) := List.mem_map_of_mem
        (List.mem_filter.mpr ⟨here,by simp [small]⟩)
      simpa only [compileRow_long hr small] using (positive_eval a _).mpr (back _ seen)
    · exact front d (List.mem_filter.mpr ⟨here,small⟩)

def settle (g : CNF Nat) (ds : Demands) : Option Bool :=
  if ds.isEmpty then some (TwoSAT.solve g) else
    let o := GuardImplicationTable.build g
    (compress o ds).map (accept o)

theorem settle_exact {g : CNF Nat} {ds : Demands} {b : Bool}
    (thin : ∀ d ∈ g,d.length ≤ 2) (hit : settle g ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a := by
  unfold settle at hit
  split at hit
  · rename_i empty
    have ans := Option.some.inj hit
    rw [← ans,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin,List.isEmpty_iff.mp empty]
    simp [CNF.Satisfiable]
  · rename_i waiting
    obtain ⟨xs,hs,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (ExclusiveChoice.accept_exact thin xs).trans <| exists_congr fun a =>
      and_congr_right fun ha => ExclusiveChoice.compress_exact thin
        (fun eq => waiting (List.isEmpty_iff.mpr eq)) hs a ha

def finishWith (ending : CNF Nat → Demands → Option Bool) (g : CNF Nat) (rs : System) : Option Bool :=
  let o := GuardImplicationTable.build g
  if rs.all (fun r => check o (ports r)) then
    let h := compiled rs
    ending (g ++ binary h) (demands h)
  else none

theorem finishWith_exact {ending : CNF Nat → Demands → Option Bool}
    (correct : ∀ {g ds b}, (∀ d ∈ g,d.length ≤ 2) → ending g ds = some b →
      (b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a))
    {n : Nat} {g : CNF Nat} {rs : System} {b : Bool}
    (thin : ∀ d ∈ g,d.length ≤ 2) (width : Width n rs) (hit : finishWith ending g rs = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ r ∈ rs,value r (seed n a) ≠ 2 := by
  unfold finishWith at hit
  dsimp only at hit
  split at hit
  · rename_i checked
    have shortAll (d : Clause Nat) (hd : d ∈ g ++ binary (compiled rs)) : d.length ≤ 2 := by
      rcases List.mem_append.mp hd with old | added
      · exact thin d old
      · exact of_decide_eq_true (List.mem_filter.mp added).2
    refine (correct shortAll hit).trans (exists_congr fun a => ?_)
    rw [CNF.eval_append,Bool.and_eq_true, and_assoc,← compiled_eval, and_congr_right_iff]
    intro ha
    rw [compiled,CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun r hr => compileRow_exact (width r hr) a
      ((ExclusiveChoice.check_exact thin _).mp (List.all_eq_true.mp checked r hr) a ha)
  · contradiction

def finish (g : CNF Nat) (rs : System) : Option Bool := finishWith settle g rs

theorem finish_exact {n : Nat} {g : CNF Nat} {rs : System} {b : Bool}
    (thin : ∀ d ∈ g,d.length ≤ 2) (width : Width n rs) (hit : finish g rs = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ r ∈ rs,value r (seed n a) ≠ 2 :=
  finishWith_exact (ending := settle) (fun {_ _ _} => settle_exact) thin width hit

def residual (rs : System) : System := rs.filter fun r => !available r

def runWith (ending : CNF Nat → Demands → Option Bool) (rs : System) : Option Bool :=
  finishWith ending (PairMasks.Contract.core rs) (residual rs)

theorem runWith_exact {ending : CNF Nat → Demands → Option Bool}
    (correct : ∀ {g ds b}, (∀ d ∈ g,d.length ≤ 2) → ending g ds = some b →
      (b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a))
    {n : Nat} {rs : System} {b : Bool} (width : Width n rs) (hit : runWith ending rs = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ rs,value r (seed n a) ≠ 2 := by
  have sameWidth : Width n (residual rs) := fun r hr => width r (List.mem_filter.mp hr).1
  refine (finishWith_exact correct (PairMasks.Contract.core_width rs) sameWidth hit).trans (exists_congr fun a => ?_)
  constructor
  · rintro ⟨binaryModel,wideModel⟩ r hr
    cases small : available r
    · exact wideModel r (List.mem_filter.mpr ⟨hr,by simp [small]⟩)
    · rw [PairMasks.Contract.core,CNF.eval_flatMap_eq_true_iff] at binaryModel
      exact (PairMasks.rowsFor_eval (width r hr) small a).mp (binaryModel r hr)
  · intro all
    exact ⟨PairMasks.Contract.core_model width all,fun r hr => all r (List.mem_filter.mp hr).1⟩

def run (rs : System) : Option Bool := runWith settle rs

theorem run_exact {n : Nat} {rs : System} {b : Bool} (width : Width n rs) (hit : run rs = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ rs,value r (seed n a) ≠ 2 :=
  runWith_exact (ending := settle) (fun {_ _ _} => settle_exact) width hit

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (run (MixedMasks.forms n ps f)).orElse fun _ => ExclusiveChoice.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ MixedMasks.forms n (trace n sys) f,value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases fresh : run (MixedMasks.forms n (trace n sys) f) with
  | none => exact ExclusiveChoice.verdict_exact (by simpa only [fresh,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [fresh,Option.orElse_some,Option.some.injEq] using hit
    subst b
    exact run_exact (MixedMasks.forms_width n sys f) fresh

def solveWith (ending : Nat → Trace → CNF Nat → Option Bool) (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => ending q.1.width ps q.2)
  else none

theorem solveWith_exact {ending : Nat → Trace → CNF Nat → Option Bool}
    (correct : ∀ {n sys f b}, ending n (trace n sys) f = some b →
      (b = true ↔ ∃ a : Nat → Bool,∀ r ∈ MixedMasks.forms n (trace n sys) f,value r (seed n a) ≠ 2))
    {q : Problem} {b : Bool} (hit : solveWith ending q = some b) : b = true ↔ Sat q := by
  unfold solveWith at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : ending q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (correct actual).trans
        (MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

def solve (q : Problem) : Option Bool := solveWith verdict q

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q :=
  solveWith_exact (ending := verdict) (fun {_ _ _ _} => verdict_exact) hit

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveRows
