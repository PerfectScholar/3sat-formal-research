import ResidualImplicationSyndrome
import ResidualBinaryFrameParity
import ResidualPairProjectionSupportSynthesis

/-! Search seed closures on one cached implication table for the whole binary frame. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (bitEquiv)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open ParityMajorityCover (BitField Vector)
open BinaryFrameMonomials (Assignment Context Monomial center ctx key closure_mem closure_model)
open PairProjectionSupport (lists mem_lists)
local notation "frameClosure" => BinaryFrameMonomials.closure
local notation "frameFlip" => BinaryFrameMonomials.flip

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

abbrev Names := List Nat
abbrev Prepared := Equations × Context

def names (q : Query) : Names := XORSAT.labels q.1 ++ q.2.distinctVars

private theorem names_formula (q : Query) : q.2.vars ⊆ names q :=
  fun _ hv => List.mem_append_right _ (CNF.mem_distinctVars.mpr hv)

private theorem names_row {q : Query} {e : Eqn} (he : e ∈ q.1) : e.vars ⊆ names q :=
  fun _ hv => List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)

def prepare (q : Query) : Prepared := (q.1,ctx q.2 (center q.2) (names q))

def check (F : Equations) (a : Assignment) : Bool :=
  F.all fun e => (e.vars.map a).sum == e.rhs

theorem check_exact (F : Equations) (a : Assignment) : check F a = true ↔ F.Holds a := by
  simp [check,List.all_eq_true,AffineSystem.Holds,AffineEquation.Holds]

def attempt (p : Prepared) (seeds : Names) : Option Names :=
  (key p.2 seeds).bind fun changes =>
    let a := frameFlip p.2.1.2 changes.contains
    if check p.1 a then some (p.2.2.filter a) else none

def pick (k : Nat) (p : Prepared) : Option Names :=
  (lists k (XORSAT.labels p.1)).findSome? (attempt p)

private abbrev Slots (ns : Names) := ↥ns.toFinset

private def mask (ns : Names) (m : Finset (Slots ns)) (v : Nat) : Bool :=
  if h : v ∈ ns.toFinset then decide (⟨v,h⟩ ∈ m) else false

private def FramePrecedes (f : CNF Nat) (base : Names) (u v : Nat) : Prop :=
  ∀ a, f.eval (frameFlip base a) = true → a u = true → a v = true

private def graph (f : CNF Nat) (base ns : Names) : Implications (Slots ns) where
  path u v := FramePrecedes f base u.val v.val
  refl _ _ _ yes := yes
  trans uv vw a live yes := vw a live (uv a live yes)

private theorem mask_slot (ns : Names) (m : Finset (Slots ns)) (v : Slots ns) :
    mask ns m v.val = decide (v ∈ m) := by simp [mask,v.property]

private theorem closure_matches (f : CNF Nat) (base ns : Names) (width : ∀ r ∈ f,r.length ≤ 2)
    (s : Finset (Slots ns)) :
    (frameClosure (ctx f base ns) (s.toList.map Subtype.val)).contains =
      mask ns (ImplicationSyndrome.closure (graph f base ns) s) := by
  classical
  funext v
  by_cases h : v ∈ ns.toFinset
  · have visible := List.mem_toFinset.mp h
    let atV : Slots ns := ⟨v,h⟩
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,closure_mem width]
    simp only [mask,dite_eq_left h,decide_eq_true_eq,mem_closure]
    change (v ∈ ns ∧ ∃ u ∈ s.toList.map Subtype.val, FramePrecedes f base u v) ↔
      ∃ u ∈ s, FramePrecedes f base u.val v
    constructor
    · rintro ⟨_,_,hu,imp⟩
      obtain ⟨u,seen,rfl⟩ := List.mem_map.mp hu
      exact ⟨u,Finset.mem_toList.mp seen,imp⟩
    · rintro ⟨u,hu,imp⟩
      exact ⟨visible,u.val,List.mem_map_of_mem (Finset.mem_toList.mpr hu),imp⟩
  · have out : v ∉ ns := fun yes => h (List.mem_toFinset.mpr yes)
    have no : v ∉ frameClosure (ctx f base ns) (s.toList.map Subtype.val) :=
      fun hit => out ((closure_mem width).mp hit).1
    rw [show mask ns (ImplicationSyndrome.closure (graph f base ns) s) v = false by
      simp only [mask,dif_neg h]]
    cases test : (frameClosure (ctx f base ns) (s.toList.map Subtype.val)).contains v with
    | false => rfl
    | true => exact (no (List.contains_iff_mem.mp test)).elim

private theorem closed_models (f : CNF Nat) (base ns : Names) {m : Finset (Slots ns)}
    (good : f.eval (frameFlip base (mask ns m)) = true) : Closed (graph f base ns) m := by
  intro a ha b route
  have setA : mask ns m a.val = true := by simp [mask_slot,ha]
  have setB := route (mask ns m) good setA
  rwa [mask_slot,decide_eq_true_eq] at setB

private theorem shrink_model {f : CNF Nat} {base ns : Names} (width : ∀ r ∈ f,r.length ≤ 2)
    (zero : f.eval base.contains = true) (cover : f.vars ⊆ ns) {a b : Finset (Slots ns)}
    (sub : b ⊆ a) (stable : Closed (graph f base ns) b) (live : f.eval (frameFlip base (mask ns a)) = true) :
    f.eval (frameFlip base (mask ns b)) = true := by
  let seeds := b.toList.map Subtype.val
  have patterned : BinaryFrameMonomials.term seeds (mask ns a) = true := by
    apply List.all_eq_true.mpr
    rintro _ used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    simp [mask_slot,sub (Finset.mem_toList.mp hv)]
  have verified := closure_model width zero cover live patterned
  rw [closure_matches f base ns width b,closure_eq stable] at verified
  exact verified

private def coordinate (ns : Names) (v : Nat) : Vector (Slots ns) →ₗ[BitField] BitField :=
  if h : v ∈ ns.toFinset then LinearMap.proj (⟨v,h⟩ : Slots ns) else 0

private def rowMap (ns : Names) (vs : Names) : Vector (Slots ns) →ₗ[BitField] BitField :=
  (vs.map (coordinate ns)).sum

private theorem rowMap_mask (ns vs : Names) (m : Finset (Slots ns)) :
    rowMap ns vs (indicator m) = bitEquiv.symm ((vs.map (mask ns m)).sum) := by
  have single (v : Nat) : coordinate ns v (indicator m) = bitEquiv.symm (mask ns m v) := by
    unfold coordinate mask
    split
    · rename_i good
      simp only [LinearMap.proj_apply,indicator]
      split <;> simp_all
    · rename_i no
      simp
  rw [map_list_sum]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [rowMap,List.map_cons,List.sum_cons,LinearMap.add_apply,single]
    exact congrArg (bitEquiv.symm (mask ns m v) + ·) ih

private def observations (k : Nat) (F : Equations) (ns : Names) :
    Vector (Slots ns) →ₗ[BitField] Vector (Fin k) :=
  LinearMap.pi fun i => rowMap ns ((F[i.val]?.getD ⟨[],false⟩).vars)

private theorem preserves_rows {F : Equations} {ns base : Names} {k : Nat} (small : F.length ≤ k)
    {a b : Finset (Slots ns)}
    (same : observations k F ns (indicator a) = observations k F ns (indicator b)) :
    F.Holds (frameFlip base (mask ns a)) ↔ F.Holds (frameFlip base (mask ns b)) := by
  have drift (e : Eqn) (he : e ∈ F) :
      (e.vars.map (mask ns a)).sum = (e.vars.map (mask ns b)).sum := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    have inside : i < F.length := by
      by_contra hn
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hi
      contradiction
    let j : Fin k := ⟨i,inside.trans_le small⟩
    have value := congrFun same j
    change rowMap ns ((F[i]?.getD ⟨[],false⟩).vars) (indicator a) =
      rowMap ns ((F[i]?.getD ⟨[],false⟩).vars) (indicator b) at value
    rw [hi] at value
    exact bitEquiv.symm.injective ((rowMap_mask _ _ _).symm.trans (value.trans (rowMap_mask _ _ _)))
  unfold AffineSystem.Holds
  refine forall_congr' fun e => forall_congr' fun he => ?_
  change (e.vars.map (fun v => base.contains v + mask ns a v)).sum = e.rhs ↔
    (e.vars.map (fun v => base.contains v + mask ns b v)).sum = e.rhs
  rw [List.sum_map_add,List.sum_map_add,drift e he]

private theorem projection_fits {q : Query} {a b : Assignment} (same : ∀ v ∈ names q, a v = b v) :
    (q.1.Holds a ∧ q.2.eval a = true) ↔ (q.1.Holds b ∧ q.2.eval b = true) := by
  have eq : q.2.eval a = q.2.eval b := CNF.eval_congr fun v hv => same v (names_formula q hv)
  rw [eq]
  apply and_congr_left'
  unfold AffineSystem.Holds
  refine forall_congr' fun e => forall_congr' fun he => ?_
  change (e.vars.map a).sum = e.rhs ↔ (e.vars.map b).sum = e.rhs
  rw [List.map_congr_left (fun v hv => same v (names_row he hv))]

private theorem invisible_zero {q : Query} {k : Nat} (m : Finset (Slots (names q)))
    (quiet : ∀ u ∈ m, u.val ∉ XORSAT.labels q.1) :
    observations k q.1 (names q) (indicator m) = 0 := by
  funext i
  change rowMap (names q) (q.1[i.val]?.getD ⟨[],false⟩).vars (indicator m) = 0
  cases used : q.1[i.val]? with
  | none => simp [rowMap]
  | some e =>
    have he : e ∈ q.1 := List.mem_of_getElem? used
    simp only [Option.getD_some]
    rw [rowMap_mask]
    have blank (v : Nat) (hv : v ∈ e.vars) : mask (names q) m v = false := by
      let j : Slots (names q) := ⟨v,List.mem_toFinset.mpr (names_row he hv)⟩
      have off : j ∉ m := fun h => quiet j h (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
      have read := mask_slot (names q) m j
      change mask (names q) m v = decide (j ∈ m) at read
      simpa [off] using read
    rw [List.map_congr_left (g := fun _ => false) blank]
    have total (vs : List Nat) : ((vs.map fun _ => false).sum : Bool) = false := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        rw [List.map_cons,List.sum_cons,ih]
        rfl
    rw [total]
    rfl
private theorem few_seeds {q : Query} {k : Nat} (width : ∀ r ∈ q.2,r.length ≤ 2)
    (small : q.1.length ≤ k) {base : Names} (zero : q.2.eval base.contains = true)
    (sat : Satisfiable q) :
    ∃ s : Names, s ∈ lists k (XORSAT.labels q.1) ∧
      q.1.Holds (frameFlip base ((frameClosure (ctx q.2 base (names q)) s).contains)) ∧
      q.2.eval (frameFlip base ((frameClosure (ctx q.2 base (names q)) s).contains)) = true := by
  classical
  obtain ⟨a,ha,hf⟩ := sat
  let ns := names q
  let M : Finset (Slots ns) := Finset.univ.filter fun v => frameFlip base a v.val
  have agrees (v : Nat) (hv : v ∈ ns) : frameFlip base (mask ns M) v = a v := by
    have read : mask ns M v = frameFlip base a v := by
      unfold mask M
      rw [dite_eq_left (List.mem_toFinset.mpr hv)]
      simp
    change base.contains v + mask ns M v = a v
    rw [read]
    change base.contains v + (base.contains v + a v) = a v
    cases base.contains v <;> cases a v <;> rfl
  obtain ⟨board,live⟩ := (projection_fits (q := q) agrees).mpr ⟨ha,hf⟩
  let P (s : Finset (Slots ns)) := q.2.eval (frameFlip base (mask ns s)) = true
  let seen : Finset (Slots ns) := Finset.univ.filter fun v => v.val ∈ XORSAT.labels q.1
  have ignores (t : Finset (Slots ns)) (quiet : ∀ u ∈ t, u ∉ seen) :
      observations k q.1 ns (indicator t) = 0 :=
    invisible_zero t (fun u hu hv => quiet u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  obtain ⟨seeds,scope,cap,_,yes,signature⟩ := ImplicationSyndrome.few_generators_in
    (observations k q.1 ns) P
    (fun sub stable sat => shrink_model width zero (names_formula q) sub stable sat)
    seen ignores (closed_models q.2 base ns live) live
  refine ⟨seeds.toList.map Subtype.val,(mem_lists _ _ _).mpr ⟨by simpa using cap,?_⟩,?_⟩
  · rintro _ seen
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp seen
    exact (Finset.mem_filter.mp (scope (Finset.mem_toList.mp hv))).2
  · rw [closure_matches q.2 base ns width seeds]
    exact ⟨(preserves_rows small signature).mpr board,yes⟩

theorem pick_sound {k : Nat} {q : Query} {table : Names} (answer : pick k (prepare q) = some table) :
    q.1.Holds table.contains ∧ q.2.eval table.contains = true := by
  obtain ⟨_,s,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp answer
  let changes := frameClosure (ctx q.2 (center q.2) (names q)) s
  let a := frameFlip (center q.2) changes.contains
  change ((if q.2.eval a then some changes else none).bind fun c =>
    if check q.1 (frameFlip (center q.2) c.contains) then
      some ((names q).filter (frameFlip (center q.2) c.contains)) else none) = some table at found
  by_cases ordinary : q.2.eval a = true
  · rw [if_pos ordinary] at found
    change (if check q.1 a then some ((names q).filter a) else none) = some table at found
    by_cases affine : check q.1 a = true
    · rw [if_pos affine] at found
      rw [← Option.some.inj found]
      apply (projection_fits (q := q) ?_).mpr ⟨(check_exact _ _).mp affine,ordinary⟩
      intro v hv
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,List.mem_filter,hv,true_and]
    · rw [if_neg affine] at found
      cases found
  · rw [if_neg ordinary] at found
    cases found

theorem pick_exact {k : Nat} {q : Query} (width : ∀ r ∈ q.2,r.length ≤ 2)
    (small : q.1.length ≤ k) (zero : q.2.eval (center q.2).contains = true) :
    (pick k (prepare q)).isSome = true ↔ Satisfiable q := by
  cases h : pick k (prepare q) with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    intro sat
    obtain ⟨s,seen,affine,ordinary⟩ := few_seeds width small zero sat
    have missing := List.findSome?_eq_none_iff.mp h s seen
    have checked := (check_exact _ _).mpr affine
    simp [attempt,key,prepare,ordinary,checked] at missing
  | some t =>
    simp only [Option.isSome_some,true_iff]
    exact ⟨_,pick_sound h⟩

end CanonicalResidual.ImplicationSyndrome.SharedFrame
