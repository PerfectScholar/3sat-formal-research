import ResidualGuardedParityDelayedSyndromeAffineSum
import ResidualGuardedParityDelayedSyndromeImageBody

/-! Bounded symbolic tables. A guard is tested without enumerating the points of any affine option. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

open Cofactor (Assignment)
open AffineRows (Equations)
open _root_.CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient
  (code_length decode code_decode code_shift shift fiber fiber_exact)
open Cslib.Logic.PL

def merge (r : Nat) (C D : Cover) : Cover := C.flatMap (fun F => D.map (sum r F))

theorem merge_length (r : Nat) (C D : Cover) : (merge r C D).length = C.length*D.length := by
  induction C with
  | nil => simp [merge]
  | cons F C ih =>
    simp only [merge,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    rw [ih,Nat.succ_mul,Nat.add_comm D.length]

theorem merge_exact (r : Nat) (C D : Cover) (a : Assignment) :
    Represents (merge r C D) a ↔ ∃ u v, Represents C u ∧ Represents D v ∧ ∀ j < r, a j = u j+v j := by
  simp only [Represents,merge,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨F,hF,H,hH,rfl⟩,ok⟩
    obtain ⟨u,v,goodF,goodH,points⟩ := (sum_exact ..).mp ok
    exact ⟨u,v,⟨F,hF,goodF⟩,⟨H,hH,goodH⟩,points⟩
  · rintro ⟨u,v,⟨F,hF,okF⟩,⟨H,hH,okH⟩,points⟩
    exact ⟨_,⟨F,hF,H,hH,rfl⟩,(sum_exact ..).mpr ⟨u,v,okF,okH,points⟩⟩

private theorem code_congr (r : Nat) (a b : Assignment) :
    Quotient.code r a = Quotient.code r b ↔ ∀ j < r, a j = b j := by
  constructor
  · intro eq j hj
    have within : j < (List.range r).length := by simpa only [List.length_range] using hj
    have atBit := congrArg (fun s : Bits => s[j]?) eq
    simpa only [Quotient.code,List.getElem?_map,List.getElem?_eq_getElem within,List.getElem_range,Option.map_some,
      Option.some.injEq] using atBit
  · intro agree
    exact List.map_congr_left (fun j hj => agree j (List.mem_range.mp hj))

private theorem table_cons (G : Equations) (f : Factor) (fs : Body) (s : Bits) :
    s ∈ table G (f::fs) ↔ ∃ x ∈ localTable G f, ∃ y ∈ table G fs, add x y = s := by
  simp only [table,List.mem_dedup]
  change s ∈ (localTable G f).flatMap (fun x => (table G fs).map (add x)) ↔ _
  simp only [List.mem_flatMap,List.mem_map]

private theorem merge_table (G : Equations) (f : Factor) (fs : Body) (valid : Valid fs) (D : Cover)
    (tail : ∀ a, Represents D a ↔ Quotient.code G.length a ∈ table G fs) (a : Assignment) :
    Represents (merge G.length (localCover G f) D) a ↔ Quotient.code G.length a ∈ table G (f::fs) := by
  rw [merge_exact,table_cons]
  constructor
  · rintro ⟨u,v,hu,hv,plus⟩
    have agree : Quotient.code G.length a = Quotient.code G.length (shift u v) := (code_congr ..).mpr plus
    exact ⟨_,(localCover_exact G f u).mp hu,_,(tail v).mp hv,((agree.trans (code_shift ..))).symm⟩
  · rintro ⟨x,hx,y,hy,eq⟩
    have widthX : x.length = G.length := by
      obtain ⟨b,_,rfl⟩ := (localTable_exact ..).mp hx
      exact List.length_map _
    have widthY : y.length = G.length := by
      obtain ⟨b,_,rfl⟩ := (table_exact G fs valid y).mp hy
      exact List.length_map _
    have codeX : Quotient.code G.length (decode x) = x := widthX ▸ code_decode x
    have codeY : Quotient.code G.length (decode y) = y := widthY ▸ code_decode y
    refine ⟨decode x,decode y,(localCover_exact ..).mpr (codeX.symm ▸ hx),(tail _).mpr (codeY.symm ▸ hy),?_⟩
    apply (code_congr G.length a (shift (decode x) (decode y))).mp
    rw [code_shift,codeX,codeY,eq]

def build (G : Equations) (budget : Nat) : Body → Option Cover
  | [] => if budget=0 then none else some [fiber (zeros G)]
  | f::fs => (build G budget fs).bind (fun tail =>
    if f.2.length * tail.length ≤ budget then some (merge G.length (localCover G f) tail) else none)

theorem build_exact (G : Equations) (budget : Nat) (fs : Body) (valid : Valid fs) {C : Cover}
    (found : build G budget fs = some C) (a : Assignment) :
    Represents C a ↔ Quotient.code G.length a ∈ table G fs := by
  induction fs generalizing C a with
  | nil =>
    by_cases dead : budget=0
    · simp [build,dead] at found
    · have shape : [fiber (zeros G)] = C := Option.some.inj (by simpa only [build,ite_eq_right dead] using found)
      rw [← shape]
      have only : Represents [fiber (zeros G)] a ↔ (fiber (zeros G)).Holds a := by
        constructor
        · rintro ⟨F,hF,sat⟩
          obtain rfl := List.mem_singleton.mp hF
          exact sat
        · exact fun sat => ⟨_,List.mem_cons_self,sat⟩
      exact only.trans (by simpa only [table,List.mem_singleton,zeros,List.length_map] using fiber_exact (zeros G) a)
  | cons f fs ih =>
    cases picked : build G budget fs with
    | none => simp [build,picked] at found
    | some tail =>
      by_cases affordable : f.2.length*tail.length ≤ budget
      · have shape : merge G.length (localCover G f) tail = C := Option.some.inj
          (by simpa only [build,picked,Option.bind_some,ite_eq_left affordable] using found)
        rw [← shape]
        have well := (valid_cons.mp valid).2.2
        exact merge_table G f fs well tail (fun b => ih well picked b) a
      · simp [build,picked,affordable] at found

theorem build_count (G : Equations) (budget : Nat) (fs : Body) {C : Cover} (found : build G budget fs = some C) :
    C.length ≤ budget := by
  cases fs with
  | nil =>
    by_cases dead : budget=0
    · simp [build,dead] at found
    · have shape : [fiber (zeros G)] = C := Option.some.inj (by simpa only [build,ite_eq_right dead] using found)
      rw [← shape]
      simp only [List.length_singleton]
      omega
  | cons f fs =>
    cases picked : build G budget fs with
    | none => simp [build,picked] at found
    | some tail =>
      by_cases affordable : f.2.length*tail.length ≤ budget
      · have shape : merge G.length (localCover G f) tail = C := Option.some.inj
          (by simpa only [build,picked,Option.bind_some,ite_eq_left affordable] using found)
        simpa only [← shape,merge_length,localCover,List.length_map] using affordable
      · simp [build,picked,affordable] at found

def optionProduct (fs : Body) : Nat := (fs.map (fun f => f.2.length)).prod

theorem build_within_product (G : Equations) (budget : Nat) (fs : Body) (positive : 0 < budget)
    (nonempty : ∀ f ∈ fs, 0 < f.2.length) (cap : optionProduct fs ≤ budget) :
    ∃ C, build G budget fs = some C ∧ C.length = optionProduct fs := by
  induction fs with
  | nil => exact ⟨[fiber (zeros G)],by simp [build,Nat.ne_of_gt positive],rfl⟩
  | cons f fs ih =>
    have more : 1 ≤ f.2.length := nonempty f List.mem_cons_self
    have less : optionProduct fs ≤ optionProduct (f::fs) := by
      simpa only [optionProduct,List.map_cons,List.prod_cons,Nat.one_mul] using Nat.mul_le_mul_right (optionProduct fs) more
    obtain ⟨tail,found,counts⟩ := ih (fun g hg => nonempty g (List.mem_cons_of_mem _ hg)) (less.trans cap)
    have afford : f.2.length*tail.length ≤ budget := by
      rw [counts]
      exact cap
    refine ⟨merge G.length (localCover G f) tail,?_,?_⟩
    · simp only [build,found,Option.bind_some,ite_eq_left afford]
    · simp only [merge_length,localCover,List.length_map,counts,optionProduct,List.map_cons,List.prod_cons]

def allowance (G : Equations) (fs : Body) : Nat := 1+G.length+fs.length+(fs.map (fun f => f.2.length)).sum

def trySolve (G : Equations) (fs : Body) : Option Bool :=
  (build G (allowance G fs) (SignatureImage.complete G fs)).map
    (fun C => C.any (fun F => AffineRows.test F (decode (G.map AffineEquation.rhs))))

theorem trySolve_exact (G : Equations) (fs : Body) (valid : Valid fs) {b : Bool}
    (returned : trySolve G fs = some b) : b = true ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  cases found : build G (allowance G fs) (SignatureImage.complete G fs) with
  | none => simp [trySolve,found] at returned
  | some C =>
    have bit := Option.some.inj (by simpa only [trySolve,found,Option.map_some] using returned)
    rw [← bit,List.any_eq_true]
    simp only [AffineRows.test_exact]
    change Represents C (decode (G.map AffineEquation.rhs)) ↔ _
    rw [build_exact G _ _ (SignatureImage.complete_valid G fs valid) found]
    have codeR : Quotient.code G.length (decode (G.map AffineEquation.rhs)) = G.map AffineEquation.rhs := by
      have size : (G.map AffineEquation.rhs).length = G.length := List.length_map _
      exact size ▸ code_decode _
    rw [codeR,SignatureImage.complete,completed_exact G fs valid]
    simp only [rhs_exact]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.build_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.build_count
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.trySolve_exact
