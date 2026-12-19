
import BicliqueCoverage

namespace CanonicalResidual.Coverage.BicliqueBatch

open Cslib.Logic.PL
open BicliqueRelay

abbrev Lane := List Nat × List Nat

def ports (b : Lane) : List Nat := b.1 ++ b.2
def size (b : Lane) : Nat := b.1.length + b.2.length

def routed (base : Nat) : List Lane → CNF Nat
  | [] => []
  | b::bs => route base b.1 b.2 ++ routed (base+size b) bs

def Safe (a : Nat → Bool) (bs : List Lane) : Prop :=
  ∀ b ∈ bs, Separated a b.1 b.2

def Old (base : Nat) (bs : List Lane) : Prop :=
  ∀ b ∈ bs, ∀ v ∈ ports b, v < base

private theorem route_names {base : Nat} {b : Lane}
    (old : ∀ v ∈ ports b, v < base) : ∀ v ∈ (route base b.1 b.2).vars, v < base+size b := by
  intro v seen
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp seen
  rcases List.mem_append.mp hr with g | w
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp g
    have bound : z.2 < size b := by
      simpa only [size,tags,List.length_append,List.length_map] using
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hz)).1
    have tag : z.1 ∈ tags b.1 b.2 := by
      have h := List.mem_map_of_mem (f := Prod.fst) hz
      rwa [List.zipIdx_map_fst] at h
    have name : z.1.1 ∈ ports b := by
      rcases List.mem_append.mp tag with l | r
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp l
        exact List.mem_append_left _ (congrArg Prod.fst eq ▸ hx)
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp r
        exact List.mem_append_right _ (congrArg Prod.fst eq ▸ hx)
    have prev := old _ name
    simp only [guardRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
    rcases hs with one | two <;> omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp w
    have less : i < size b - 1 := List.mem_range.mp hi
    simp only [wireRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
    rcases hs with one | two <;> omega

private theorem separated_congr {a b : Nat → Bool} {l r : List Nat}
    (eq : ∀ v ∈ l ++ r, b v = a v) :
    Separated a l r ↔ Separated b l r := by
  constructor
  · intro h u hu v hv yes
    rw [eq v (List.mem_append_right _ hv)]
    exact h u hu v hv ((eq u (List.mem_append_left _ hu)).symm.trans yes)
  · intro h u hu v hv yes
    rw [← eq v (List.mem_append_right _ hv)]
    exact h u hu v hv ((eq u (List.mem_append_left _ hu)).trans yes)

private theorem forwards (base : Nat) (bs : List Lane) (a : Nat → Bool)
    (old : Old base bs) (ok : Safe a bs) :
    ∃ w : Nat → Bool, (∀ v < base, w v = a v) ∧ (routed base bs).eval w = true := by
  induction bs generalizing base a with
  | nil => exact ⟨a,fun _ _ => rfl,rfl⟩
  | cons b bs ih =>
    let b0 := extend base b.1 a
    have original (v : Nat) (hv : v < base) : b0 v = a v := by simp [b0,extend,hv]
    have hPort := old b List.mem_cons_self
    have live : (route base b.1 b.2).eval b0 = true :=
      route_complete a base b.1 b.2 hPort (ok b List.mem_cons_self)
    have bigger : Old (base+size b) bs := fun lane hl v hv =>
      (old lane (List.mem_cons_of_mem _ hl) v hv).trans_le (Nat.le_add_right _ _)
    have safeTail : Safe b0 bs := by
      intro lane hl
      have prev := ok lane (List.mem_cons_of_mem _ hl)
      exact (separated_congr (fun v hv => original v (old lane (List.mem_cons_of_mem _ hl) v hv))).mp prev
    obtain ⟨w,e,hit⟩ := ih (base+size b) b0 bigger safeTail
    refine ⟨w,fun v hv => (e v (hv.trans_le (Nat.le_add_right _ _))).trans (original v hv),?_⟩
    rw [routed,CNF.eval_append,Bool.and_eq_true]
    exact ⟨(CNF.eval_congr (fun v hv => e v (route_names hPort v hv))).trans live,hit⟩

private theorem backwards (base : Nat) (bs : List Lane) (a : Nat → Bool)
    (model : (routed base bs).eval a = true) : Safe a bs := by
  induction bs generalizing base with
  | nil => simp [Safe]
  | cons b bs ih =>
    rw [routed,CNF.eval_append,Bool.and_eq_true] at model
    intro c hc
    rcases List.mem_cons.mp hc with rfl | inTail
    · exact route_sound a base c.1 c.2 model.1
    · exact ih (base+size b) model.2 c inTail

theorem projection (keep : CNF Nat) (base : Nat) (bs : List Lane)
    (scope : ∀ v ∈ keep.vars, v < base) (old : Old base bs) (a : Nat → Bool) :
    keep.eval a = true ∧ Safe a bs ↔
      ∃ w : Nat → Bool, (∀ v < base, w v = a v) ∧ (keep ++ routed base bs : CNF Nat).eval w = true := by
  constructor
  · rintro ⟨yes,safe⟩
    obtain ⟨w,e,hit⟩ := forwards base bs a old safe
    refine ⟨w,e,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨(CNF.eval_congr (fun v hv => e v (scope v hv))).trans yes,hit⟩
  · rintro ⟨w,e,hit⟩
    rw [CNF.eval_append,Bool.and_eq_true] at hit
    refine ⟨(CNF.eval_congr (fun v hv => e v (scope v hv))).symm.trans hit.1,?_⟩
    intro z hz
    exact (separated_congr (fun v hv => e v (old z hz v hv))).mpr
      (backwards base bs w hit.2 z hz)

end CanonicalResidual.Coverage.BicliqueBatch

#print axioms CanonicalResidual.Coverage.BicliqueBatch.projection
