import AffineConditionalSyndromeBasisComponentsNative
import AffineConditionalSyndromeFiberLinear

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 3500000

abbrev Cut := Bits × Blocks × Blocks
abbrev Interface := Bits × Options

def HasSum (q : Cut) : Prop := RePair.HasSum (q.1,q.2.1 ++ q.2.2)

def Width (q : Cut) : Prop :=
  ∀ x ∈ (q.2.1 ++ q.2.2).flatten,x.length = q.1.length

def normalize (q : Cut) : Cut :=
  ((BasisComponents.normalize (q.1,q.2.1 ++ q.2.2)).1,
    FiberMass.normalized q.1.length q.2.1,FiberMass.normalized q.1.length q.2.2)

private theorem normalized_body (q : Cut) :
    ((normalize q).1,(normalize q).2.1 ++ (normalize q).2.2) =
      BasisComponents.normalize (q.1,q.2.1 ++ q.2.2) := by
  simp [normalize,BasisComponents.normalize,FiberMass.normalized,List.map_append]

theorem normalize_exact (q : Cut) : HasSum q ↔ HasSum (normalize q) := by
  unfold HasSum
  rw [normalized_body]
  exact BasisComponents.normalize_exact _

theorem normalize_width (q : Cut) : Width (normalize q) := by
  have eq := congrArg (fun p : Instance => ∀ x ∈ p.2.flatten,x.length = p.1.length)
    (normalized_body q)
  exact Eq.mpr eq (BasisComponents.normalize_width (q.1,q.2.1 ++ q.2.2))

private theorem hull_in_rows (rows : Options) : DensePair.hull rows ⊆ rows := by
  have fold (todo kept : Options) : todo.foldl DensePair.extend kept ⊆ todo.reverse ++ kept := by
    induction todo generalizing kept with
    | nil => simp
    | cons v todo ih =>
      intro u hu
      have used := List.mem_append.mp (ih (DensePair.extend kept v) hu)
      rw [List.reverse_cons,List.append_assoc]
      rcases used with h | h
      · exact List.mem_append_left _ h
      · apply List.mem_append_right _
        unfold DensePair.extend at h
        split at h
        · exact List.mem_cons_of_mem v h
        · exact h
  intro x hx
  simpa [DensePair.hull] using fold rows [] hx

theorem span_hull_eq {m : Nat} {xs : Options} (wide : ∀ x ∈ xs,x.length = m) :
    span m (DensePair.hull xs) = span m xs :=
  le_antisymm (span_mono m (hull_in_rows xs)) (DensePair.hull_covers wide)

private theorem span_append (m : Nat) (xs ys : Options) :
    span m (xs ++ ys) = span m xs ⊔ span m ys := by
  apply le_antisymm
  · apply FiberMass.generators_le
    intro v used
    exact (List.mem_append.mp used).elim
      (fun g => Submodule.mem_sup_left (own_span m g)) (fun g => Submodule.mem_sup_right (own_span m g))
  · exact sup_le (span_mono _ (fun _ => List.mem_append_left _))
      (span_mono _ (fun _ => List.mem_append_right _))

def rank (xs : Options) : Nat := (DensePair.hull xs).length

theorem rank_is_dimension {m : Nat} {xs : Options} (wide : ∀ x ∈ xs,x.length = m) :
    rank xs = Module.finrank Bool (span m xs) := by
  classical
  let V := span m xs
  let Z := submoduleZModIso (Fin m) V
  let E : ↥V ≃ ↥Z :=
    { toFun := fun w => ⟨toZModSpace (Fin m) w.val,toZModSpace_mem_submoduleZModIso.mpr w.property⟩
      invFun := fun w => ⟨(toZModSpace (Fin m)).symm w.val,mem_submoduleZModIso.mp w.property⟩
      left_inv := fun _ => Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ => Subtype.ext (LinearEquiv.apply_symm_apply _ _) }
  have h : Nat.card V = 2 ^ rank xs := by
    simpa only [span_hull_eq wide,rank,V] using DensePair.hull_card wide
  have h' : Nat.card V = 2 ^ Module.finrank Bool V := by
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    simp only [Z,finrank_submoduleZModIso]
  exact (Nat.pow_right_inj (by decide : 1 < (2 : Nat))).mp (h.symm.trans h')

def contribution (m : Nat) (right basis : Options) (x : Bits) : Bits :=
  listXor m (((basis.zip (BasisComponents.coordinates basis x)).filter
    (fun p => p.2 && !inSpan right p.1)).map Prod.fst)

def propose (q : Cut) : Interface :=
  let m := q.1.length
  let rhs := q.2.2.flatten
  let lhs := q.2.1.flatten
  let gen := DensePair.hull (rhs ++ lhs)
  let project := contribution m rhs gen
  (project q.1,DensePair.hull (lhs.map fun x => listXor m [x,project x]))

def rightOrigin (q : Cut) (hint : Interface) : Bits := listXor q.1.length [q.1,hint.1]

def validate (q : Cut) (hint : Interface) : Bool :=
  let m := q.1.length
  let lhs := q.2.1.flatten
  let rhs := q.2.2.flatten
  decide (hint.1.length = m) && inSpan lhs hint.1 && inSpan rhs (rightOrigin q hint) &&
    hint.2.all (fun x => decide (x.length = m) && inSpan lhs x && inSpan rhs x) &&
    decide (rank lhs + rank rhs = rank (lhs ++ rhs) + rank hint.2)

private theorem inSpan_at {m : Nat} {x : Bits} (width : x.length = m) (xs : Options) :
    inSpan xs x = true ↔ ofList m x ∈ span m xs := by rw [inSpan_exact,width]

theorem validate_sound {q : Cut} (wide : Width q) {hint : Interface} (pass : validate q hint = true) :
    hint.1.length = q.1.length ∧
      ofList q.1.length hint.1 ∈ span q.1.length q.2.1.flatten ∧
      ofList q.1.length (rightOrigin q hint) ∈ span q.1.length q.2.2.flatten ∧
      span q.1.length hint.2 = span q.1.length q.2.1.flatten ⊓ span q.1.length q.2.2.flatten := by
  let m := q.1.length
  let lhs := q.2.1.flatten
  let rhs := q.2.2.flatten
  let L := span m lhs
  let R := span m rhs
  let H := span m hint.2
  simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨originWidth,leftOk⟩,rightOk⟩,shared⟩,rankOk⟩ := pass
  have left : ofList m hint.1 ∈ L := (inSpan_at originWidth lhs).mp leftOk
  have right : ofList m (rightOrigin q hint) ∈ R :=
    (inSpan_at (show (rightOrigin q hint).length = m from length_listXor ..) rhs).mp rightOk
  refine ⟨originWidth,left,right,?_⟩
  have rowWidth : ∀ x ∈ lhs ++ rhs,x.length = m := by
    simpa only [Width,lhs,rhs,m,List.flatten_append] using wide
  have interfaceWidth (x) (hx : x ∈ hint.2) : x.length = m := (shared x hx).1.1
  have sub : H ≤ L ⊓ R := by
    apply FiberMass.generators_le
    intro x hx
    have localData := shared x hx
    have size := interfaceWidth x hx
    exact ⟨(inSpan_at size lhs).mp localData.1.2,(inSpan_at size rhs).mp localData.2⟩
  have dims := finrank_sup_add_finrank_inf_bool L R
  change rank lhs + rank rhs = rank (lhs ++ rhs) + rank hint.2 at rankOk
  rw [rank_is_dimension (fun x hx => rowWidth x (List.mem_append_left _ hx)),
    rank_is_dimension (fun x hx => rowWidth x (List.mem_append_right _ hx)),
    rank_is_dimension rowWidth,span_append,rank_is_dimension interfaceWidth] at rankOk
  have same : Module.finrank Bool ↥(L ⊓ R) = Module.finrank Bool H := by
    change Module.finrank Bool L + Module.finrank Bool R =
      Module.finrank Bool ↥(L ⊔ R) + Module.finrank Bool H at rankOk
    exact Nat.add_left_cancel (dims.trans rankOk)
  have inc : submoduleZModIso (Fin m) H ≤ submoduleZModIso (Fin m) (L ⊓ R) := (submoduleZModIso _).monotone sub
  apply (submoduleZModIso (Fin m)).injective
  exact Submodule.eq_of_le_of_finrank_le inc (by simpa only [finrank_submoduleZModIso] using same.le)

private theorem double {m : Nat} (w : Word m) : w+w = 0 := FiberMass.vector_double w

def zero (m : Nat) : Bits := List.replicate m false

def addDirection (m : Nat) (v : Bits) (ys : Options) : Options :=
  ys ++ ys.map (fun y => listXor m [v,y])

def enumerate (m : Nat) : Nat → Options → Options
  | 0, _ => [zero m]
  | _+1, [] => [zero m]
  | k+1, v::vs => addDirection m v (enumerate m k vs)

theorem enumerate_width (m k : Nat) (xs : Options) :
    ∀ x ∈ enumerate m k xs,x.length = m := by
  induction k generalizing xs with
  | zero => simp [enumerate,zero]
  | succ k ih =>
    cases xs with
    | nil => simp [enumerate,zero]
    | cons v vs =>
      intro x hx
      rcases List.mem_append.mp hx with left | right
      · exact ih _ _ left
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
        exact length_listXor ..

theorem enumerate_count (m k : Nat) (xs : Options) :
    (enumerate m k xs).length ≤ 2^k := by
  induction k generalizing xs with
  | zero => simp [enumerate]
  | succ k ih =>
    cases xs with
    | nil => simpa only [enumerate,List.length_singleton] using (Nat.one_le_pow (k+1) 2 (by decide))
    | cons v vs =>
      have bound := ih vs
      simp only [enumerate,addDirection,List.length_append,List.length_map,pow_succ]
      omega

private theorem span_cons (m : Nat) (v : Bits) (xs : Options) :
    span m (v :: xs) = Submodule.span Bool {ofList m v} ⊔ span m xs := by
  rw [show v :: xs = [v] ++ xs from rfl,span_append]
  congr 1
  unfold span
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    have zero : i.val = 0 := by have h : i.val < 1 := i.isLt; omega
    simp
  · intro eq
    rw [Set.mem_singleton_iff] at eq
    exact ⟨⟨0,by simp⟩,eq.symm⟩

theorem enumerate_exact {m k : Nat} {xs : Options} (fits : xs.length ≤ k) (w : Word m) :
    (∃ x ∈ enumerate m k xs,ofList m x = w) ↔ w ∈ span m xs := by
  have readZero : ofList m (zero m) = (0 : Word m) := by
    funext i
    simp [zero,ofList,Bool.zero_eq_false]
  induction k generalizing xs w with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    simp [enumerate,readZero,span,Set.range_eq_empty,eq_comm]
  | succ k ih =>
    cases xs with
    | nil => simp [enumerate,readZero,span,Set.range_eq_empty,eq_comm]
    | cons v vs =>
      have shorter : vs.length ≤ k := by simpa using fits
      rw [span_cons,Submodule.mem_sup]
      constructor
      · rintro ⟨x,used,rfl⟩
        rcases List.mem_append.mp used with old | translated
        · exact ⟨0,(Submodule.span Bool _).zero_mem,ofList m x,
            (ih shorter _).mp ⟨x,old,rfl⟩,zero_add _⟩
        · obtain ⟨y,pos,rfl⟩ := List.mem_map.mp translated
          exact ⟨ofList m v,Submodule.subset_span (Set.mem_singleton _),ofList m y,
            (ih shorter _).mp ⟨y,pos,rfl⟩,(ofList_listXor_pair ..).symm⟩
      · rintro ⟨x,hx,y,hy,rfl⟩
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨r,used,read⟩ := (ih shorter _).mpr hy
        cases c
        · exact ⟨r,List.mem_append_left _ used,by simpa [← Bool.zero_eq_false] using read⟩
        · refine ⟨listXor m [v,r],List.mem_append_right _ (List.mem_map_of_mem used),?_⟩
          rw [ofList_listXor_pair,read]
          simp [← Bool.one_eq_true]

def endpoints (q : Cut) (hint : Interface) (h : Bits) : Bits × Bits :=
  (listXor q.1.length [hint.1,h],listXor q.1.length [rightOrigin q hint,h])

theorem factor_exact {q : Cut} (wide : Width q) {hint : Interface} (pass : validate q hint = true)
    {k : Nat} (fits : hint.2.length ≤ k) :
    HasSum q ↔ ∃ h ∈ enumerate q.1.length k hint.2,
      RePair.HasSum ((endpoints q hint h).1,q.2.1) ∧ RePair.HasSum ((endpoints q hint h).2,q.2.2) := by
  let m := q.1.length
  let t := ofList m q.1
  let a := ofList m hint.1
  let b := ofList m (rightOrigin q hint)
  obtain ⟨_,left,right,inter⟩ := validate_sound wide pass
  have balance : a+b = t := by
    change a+ofList m (listXor m [q.1,hint.1]) = t
    rw [ofList_listXor_pair]
    change a+(t+a)=t
    rw [add_left_comm,double,add_zero]
  have side (h : Bits) :
      (RePair.HasSum ((endpoints q hint h).1,q.2.1) ∧ RePair.HasSum ((endpoints q hint h).2,q.2.2)) ↔
        (a+ofList m h ∈ choices m q.2.1 ∧ b+ofList m h ∈ choices m q.2.2) := by
    have shifted (x y : Bits) (rs : Blocks) :
        RePair.HasSum (listXor m [x,y],rs) ↔ ofList m x+ofList m y ∈ choices m rs := by
      unfold RePair.HasSum
      dsimp only
      rw [length_listXor,ofList_listXor_pair]
    exact and_congr (shifted _ _ _) (shifted _ _ _)
  change t ∈ choices m (q.2.1 ++ q.2.2) ↔ _
  rw [Occurrence.choices_append]
  constructor
  · rintro ⟨x,hx,y,hy,sum⟩
    let common := a+x
    have fromLeft : common ∈ span m q.2.1.flatten :=
      (span m q.2.1.flatten).add_mem left (choices_span hx)
    have fromRight : common ∈ span m q.2.2.flatten := by
      have equal : common = b+y := by
        have eq : (a+b)+(x+y)=0 := by rw [balance,sum,double]
        have z : common+(b+y)=0 := by
          dsimp only [common]
          rwa [show (a+x)+(b+y) = (a+b)+(x+y) by abel]
        calc
          common = (common+(b+y))+(b+y) := by rw [add_assoc,double,add_zero]
          _ = b+y := by rw [z,zero_add]
      rw [equal]
      exact (span m q.2.2.flatten).add_mem right (choices_span hy)
    have stored : common ∈ span m hint.2 := by
      rw [inter]
      exact ⟨fromLeft,fromRight⟩
    obtain ⟨h,hh,read⟩ := (enumerate_exact fits common).mpr stored
    refine ⟨h,hh,(side h).mpr ?_⟩
    rw [read]
    constructor
    · change a+(a+x) ∈ _
      rw [← add_assoc,double,zero_add]
      exact hx
    · have eq : b+common = y := by
        change b+(a+x) = y
        calc
          _ = (a+b)+x := by abel
          _ = (x+y)+x := by rw [balance,sum]
          _ = (x+x)+y := by abel
          _ = y := by rw [double,zero_add]
      exact eq.symm ▸ hy
  · rintro ⟨h,_,good⟩
    obtain ⟨hx,hy⟩ := (side h).mp good
    refine ⟨_,hx,_,hy,?_⟩
    calc
      _ = (a+b)+(ofList m h + ofList m h) := by abel
      _ = t := by rw [balance,double,add_zero]

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

