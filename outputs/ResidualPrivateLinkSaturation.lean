import ResidualPrivateLinkProjectionNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000
set_option maxRecDepth 22500

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit

private theorem range_reads (f : CNF Nat) :
    (List.range f.length).map (fun i => f.getD i []) = f := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hi]

private theorem self_filter {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (p : α → Bool) :
    xs.filter (fun x => (xs.filter p).contains x) = xs.filter p := by
  apply List.filter_congr
  intro x hx
  exact Bool.eq_iff_iff.mpr (by simp [hx])

theorem region_partition (f : CNF Nat) (r : Nat) :
    (outside f (region (f,r)) ++ inRegion f (region (f,r))).Perm f := by
  let ns := region (f,r)
  have takeHere : (List.range f.length).filter (fun i => ns.contains i) = ns := by
    unfold ns region SignedChoice.HallCuts.RowComponents.nodes
    exact self_filter _ _
  have p := List.filter_append_perm (fun i => !(ns.contains i)) (List.range f.length)
  simp only [Bool.not_not,takeHere] at p
  have mapped := p.map (fun i => f.getD i [])
  change (((List.range f.length).filter fun i => !(ns.contains i)).map (fun i => f.getD i []) ++
    ns.map (fun i => f.getD i [])).Perm f
  simpa only [List.map_append,range_reads] using mapped

private theorem cnf_append_size (a b : CNF Nat) :
    (C (a ++ b)).length = (C a).length + (C b).length := by
  change (encList R (a ++ b)).length = (encList R a).length + (encList R b).length
  simp [encList_append]

private theorem cnf_perm_size {a b : CNF Nat} (p : a.Perm b) : (C a).length = (C b).length := by
  change (encList R a).length = (encList R b).length
  simp only [length_encList]
  exact (p.map _).sum_eq

private theorem flatten_size (f : CNF Nat) :
    (R f.flatten).length = (f.map fun r => (R r).length).sum := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change (encList L (r ++ f.flatten)).length = _
    simp [encList_append,ih]

private theorem cnf_size (f : CNF Nat) :
    (C f).length = 2 * (f.map fun r => (R r).length).sum + f.length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change (encList R (r :: rs)).length = _
    simp only [encList_cons,List.length_append,length_frame,List.map_cons,List.sum_cons,List.length_cons]
    change (encList R rs).length = _ at ih
    rw [ih]
    omega

private theorem summary_length (f : CNF Nat) (ns : List Nat) (es : List Link) :
    (summary f ns es).length ≤ 1 := by
  unfold summary
  split <;> simp

private theorem summary_bits (f : CNF Nat) (ns : List Nat) (es : List Link) (nonempty : 0 < ns.length) :
    (C (summary f ns es)).length ≤ (C (inRegion f ns)).length := by
  unfold summary
  split
  · exact Nat.zero_le _
  · rw [cnf_size,cnf_size]
    have visible : (border f ns (es.map Prod.fst)).Sublist (inRegion f ns).flatten :=
      (List.dedup_sublist _).trans (List.filter_sublist ..)
    have bits := length_encList_sublist L visible
    change (R (border f ns (es.map Prod.fst))).length ≤ (R (inRegion f ns).flatten).length at bits
    rw [flatten_size] at bits
    have count : (inRegion f ns).length = ns.length := by simp [inRegion]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_singleton,count]
    omega

theorem picked_region_big {f : CNF Nat} {e : Link} (used : e ∈ links f) :
    2 ≤ (region (f,e.2.1)).length := by
  obtain ⟨left,right⟩ := region_contains_ends used
  have apart := (link_fields used).1
  cases h : region (f,e.2.1) with
  | nil => simp [h] at left
  | cons i tail =>
    cases tail with
    | nil =>
      have l : e.2.1 = i := by simpa [h] using left
      have r : e.2.2 = i := by simpa [h] using right
      exact (apart (l.trans r.symm)).elim
    | cons j tail => simp

private theorem picked_form {f : CNF Nat} {e : Link} (picked : (links f).head? = some e) :
    reduce f = outside f (region (f,e.2.1)) ++
      summary f (region (f,e.2.1)) (localLinks (links f) (region (f,e.2.1))) := by
  have used := List.mem_of_mem_head? picked
  have valid : e.2.1 < f.length := ((link_fields used).2 false).1
  simp [reduce,reduceAt,picked,valid]

theorem link_reduceAt_decreases {f : CNF Nat} {e : Link} (used : e ∈ links f) :
    (reduceAt (f,e.2.1)).length < f.length := by
  have valid : e.2.1 < f.length := ((link_fields used).2 false).1
  have big := picked_region_big used
  have partition := (region_partition f e.2.1).length_eq
  have cap := summary_length f (region (f,e.2.1)) (localLinks (links f) (region (f,e.2.1)))
  simp only [reduceAt,valid,ite_true,List.length_append,inRegion,List.length_map] at partition ⊢
  omega

theorem link_reduceAt_bits {f : CNF Nat} {e : Link} (used : e ∈ links f) :
    (C (reduceAt (f,e.2.1))).length ≤ (C f).length := by
  have valid : e.2.1 < f.length := ((link_fields used).2 false).1
  have big := picked_region_big used
  have split := cnf_perm_size (region_partition f e.2.1)
  have smaller := summary_bits f (region (f,e.2.1)) (localLinks (links f) (region (f,e.2.1))) (by omega)
  rw [cnf_append_size] at split
  simp only [reduceAt,valid,ite_true,cnf_append_size]
  rw [← split]
  exact Nat.add_le_add_left smaller _

theorem reduce_decreases {f : CNF Nat} (active : links f ≠ []) : (reduce f).length < f.length := by
  cases picked : (links f).head? with
  | none => exact (active (List.head?_eq_none_iff.mp picked)).elim
  | some e =>
    simpa only [reduce,picked,Option.elim_some] using link_reduceAt_decreases (List.mem_of_mem_head? picked)

theorem reduce_bits (f : CNF Nat) : (C (reduce f)).length ≤ (C f).length := by
  cases picked : (links f).head? with
  | none => simp [reduce,picked]
  | some e =>
    simpa only [reduce,picked,Option.elim_some] using link_reduceAt_bits (List.mem_of_mem_head? picked)

#print axioms link_reduceAt_decreases
#print axioms link_reduceAt_bits

theorem reduce_support (f : CNF Nat) : (reduce f).vars ⊆ f.vars := by
  cases picked : (links f).head? with
  | none => simp [reduce,picked]
  | some e =>
    let ns := region (f,e.2.1)
    have partition := region_partition f e.2.1
    have available {r : Clause Nat} (used : r ∈ outside f ns ∨ r ∈ inRegion f ns) : r ∈ f :=
      partition.mem_iff.mp (List.mem_append.mpr used)
    intro v seen
    obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp seen
    rw [picked_form picked] at used
    rcases List.mem_append.mp used with old | new
    · exact CNF.mem_vars.mpr ⟨r,available (.inl old),b,lit⟩
    · unfold summary at new
      split at new
      · exact (List.not_mem_nil new).elim
      · obtain rfl := List.mem_singleton.mp new
        obtain ⟨q,hq,hl⟩ := List.mem_flatten.mp (List.mem_filter.mp (List.mem_dedup.mp lit)).1
        exact CNF.mem_vars.mpr ⟨q,available (.inr hq),b,hl⟩

theorem reduce_fixed {f : CNF Nat} (empty : links f = []) : reduce f = f := by
  simp [reduce,empty]

theorem iterate_settles (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) : links (reduce^[n] f) = [] := by
  induction n generalizing f with
  | zero =>
    have clear : f = [] := List.length_eq_zero_iff.mp (by omega)
    subst f
    rfl
  | succ n ih =>
    by_cases empty : links f = []
    · simpa only [Function.iterate_fixed (reduce_fixed empty)] using empty
    · rw [Function.iterate_succ_apply]
      exact ih (reduce f) (by have h := reduce_decreases empty; omega)

theorem iterate_extends (n : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (reduce^[n] f).eval a = true ↔
      ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (reduce^[n] f).vars,b v = a v := by
  induction n generalizing a with
  | zero =>
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,
      fun ⟨b,yes,agrees⟩ => (CNF.eval_congr agrees).symm.trans yes⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',reduce_extends]
    constructor
    · rintro ⟨b,model,kept⟩
      obtain ⟨c,original,previous⟩ := (ih b).mp model
      exact ⟨c,original,fun v hv => (previous v (reduce_support _ hv)).trans (kept v hv)⟩
    · rintro ⟨b,model,kept⟩
      exact ⟨b,(ih b).mpr ⟨b,model,fun _ _ => rfl⟩,kept⟩

abbrev Stage := Bool × CNF Nat

/-- A finished state is carried through the remaining fuel without any occurrence scan. -/
def advance (s : Stage) : Stage :=
  if s.1 then s
  else (links s.2).head?.elim (true,s.2) (fun e => (false,reduceAt (s.2,e.2.1)))

private def Finished (s : Stage) : Prop := s.1 = true → links s.2 = []

private theorem advance_finished {s : Stage} (ok : Finished s) : Finished (advance s) := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases h : (links f).head? with
    | none =>
      have none := List.head?_eq_none_iff.mp h
      simp [advance,Finished,none]
    | some e => simp [advance,h,Finished]
  · simpa [advance] using ok

private theorem advance_formula {s : Stage} (ok : Finished s) : (advance s).2 = reduce s.2 := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases h : (links f).head? <;> simp [advance,reduce,h]
  · simpa [advance] using (reduce_fixed (ok rfl)).symm

private theorem advance_trace (n : Nat) (f : CNF Nat) :
    Finished (advance^[n] (false,f)) ∧ (advance^[n] (false,f)).2 = reduce^[n] f := by
  induction n with
  | zero => exact ⟨by simp [Finished],rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨advance_finished ih.1,(advance_formula ih.1).trans (congrArg reduce ih.2)⟩

def close (f : CNF Nat) : CNF Nat := (advance^[f.length] (false,f)).2

theorem close_eq_iterate (f : CNF Nat) : close f = reduce^[f.length] f :=
  (advance_trace _ _).2

theorem close_fixed (f : CNF Nat) : links (close f) = [] := by
  rw [close,(advance_trace _ _).2]
  exact iterate_settles _ _ le_rfl

theorem close_extends (f : CNF Nat) (a : Nat → Bool) :
    (close f).eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ (close f).vars,b v = a v := by
  rw [close,(advance_trace _ _).2]
  exact iterate_extends _ f a

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,on⟩
    obtain ⟨b,model,_⟩ := (close_extends f a).mp on
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(close_extends f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

def prepare (f : CNF Nat) : CNF Nat := close (CompanionCollapse.collapse f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (close_sat _).trans (CompanionCollapse.collapse_sat f)

def run (f : CNF Nat) : Option Bool :=
  let r := prepare f
  if OrientedLinkBatch.Reduction.binary r then some (TwoSAT.solve r) else Projection.run f

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  change (if OrientedLinkBatch.Reduction.binary (prepare f) then some (TwoSAT.solve (prepare f))
    else Projection.run f) = some b at hit
  split at hit
  · rename_i yes
    obtain rfl := (Option.some.inj hit).symm
    have thin : ∀ r ∈ prepare f,r.length ≤ 2 := fun r used =>
      of_decide_eq_true (List.all_eq_true.mp yes r used)
    exact ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right thin)).trans (prepare_sat f)
  · exact Projection.run_exact hit

private abbrev B := encBool
private abbrev J := encPair encNat (encPair encNat encNat)
private abbrev S := encPair B C

attribute [local irreducible] ComputableInPolyTime

theorem advance_poly : ComputableInPolyTime advance S S := by
  let formula := snd B C
  let first := findWithInput (test := fun (_ : CNF Nat) (_ : Link) => true) links_poly (const true)
  have head : ComputableInPolyTime (fun f : CNF Nat => (links f).head?) C (encOption J) :=
    first.of_enc_eq (fun f => by cases links f <;> rfl)
  let args := (fst S J).snd'.prod (snd S J).snd'.fst'
  have take : ComputableInPolyTime (fun p : Stage × Link => (false,reduceAt (p.1.2,p.2.2.1)))
      (encPair S J) S := (const false).prod (reduceAt_poly.comp args)
  let work := optionElimWithInput (body := fun (s : Stage) e => (false,reduceAt (s.2,e.2.1)))
    (head.comp formula) ((const true).prod formula) take
  exact (fst B C).ite id' work

private theorem advance_bits (s : Stage) : (C (advance s).2).length ≤ (C s.2).length := by
  rcases s with ⟨flag,f⟩
  cases flag
  · rw [advance_formula (s := (false,f)) (by simp [Finished])]
    exact reduce_bits f
  · simp [advance]

attribute [local irreducible] advance in
theorem close_poly : ComputableInPolyTime close C C := by
  have init : ComputableInPolyTime (fun f : CNF Nat => (false,f)) C S := (const false).prod id'
  let good (f : CNF Nat) (_ : Nat) (s : Stage) := (C s.2).length ≤ (C f).length
  let limit (f : CNF Nat) := (C f).length + 3
  have poly : PolyBounded (fun f : CNF Nat => (C f).length) limit := (PolyBounded.self).add (.const 3)
  have size (f : CNF Nat) (n : Nat) (s : Stage) (h : good f n s) : (S s).length ≤ limit f := by
    rw [length_encPair]
    simp only [encBool_apply,List.length_singleton]
    exact (Nat.add_le_add_left h 3).trans_eq (Nat.add_comm 3 _)
  have state := (iterate_spec (length_list R) init advance_poly good (fun _ => le_rfl)
    (fun _ _ s _ h => (advance_bits s).trans h) poly (fun f n s _ h => size f n s h)).1
  exact (snd B C).comp state

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  close_poly.comp CompanionCollapse.collapse_poly

attribute [local irreducible] prepare Projection.run in
theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have check : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => decide (p.2.length ≤ 2))
      (encPair C R) B :=
    (unary_le' (length_list L) (const 2)).comp (snd C R)
  have narrow : ComputableInPolyTime OrientedLinkBatch.Reduction.binary C B := by
    unfold OrientedLinkBatch.Reduction.binary
    exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 2)) (id' (encIn := C)) check
  exact (narrow.comp prepare_poly).ite
    ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp prepare_poly)) Projection.run_poly

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation
