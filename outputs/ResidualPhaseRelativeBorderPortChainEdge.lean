import CslibFrontier.Logics.Propositional.CSP.Edge.Defects
import CslibFrontier.Logics.Propositional.CSP.Edge.Size
import CslibFrontier.Logics.Propositional.CSP.Table

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString

theorem parity_exchange_distance {I : Type} [Fintype I] [DecidableEq I] {R : Set (I → Bool)}
    (present : R.Nonempty)
    (uniform : ∀ x∈R, ∀ y∈R, parityOn Finset.univ x=parityOn Finset.univ y)
    (distance : ∀ x∈R, ∀ y∈R, (Finset.univ.filter fun i => x i≠y i).card≤3) :
    IsEvenDeltaMatroid R := by
  refine ⟨⟨present,?_⟩,fun x y hx hy => uniform x hx y hy⟩
  intro x y hx hy i hi
  let different := (Finset.univ : Finset I).filter fun j => x j≠y j
  have memDifferent (j : I) : j∈different ↔ x j≠y j := by simp [different]
  have even : different.card%2=0 := by
    have sum := parityOn_add Finset.univ x y
    rw [uniform x hx y hy,Bool.xor_self] at sum
    have same : (Finset.univ.filter fun j : I => (x+y) j=true) = different := by
      ext j
      cases a : x j <;> cases b : y j <;>
        simp [different, Pi.add_apply, Bool.add_eq_xor,a,b]
    rw [parityOn,same] at sum
    simp only [decide_eq_false_iff_not] at sum
    omega
  have upper : different.card≤3 := distance x hx y hy
  have positive := Finset.card_pos.mpr ⟨i,(memDifferent i).mpr hi⟩
  obtain ⟨a,b,_,setEq⟩ := Finset.card_eq_two.mp (show different.card=2 by omega)
  have flips : flipOn different x=y := by
    funext j
    by_cases hd : j∈different
    · have neq := (memDifferent j).mp hd
      cases h₁ : x j <;> cases h₂ : y j <;> simp_all [flipOn_apply]
    · have eq : x j=y j := by simpa [memDifferent] using hd
      simpa [flipOn_apply,hd] using eq
  have member := (memDifferent i).mpr hi
  rw [setEq] at member
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact ⟨b,(memDifferent b).mp (by simp [setEq]),by simpa [← setEq,flips] using hy⟩
  · have swapped : different={i,a} := setEq.trans (by ext j; simp [or_comm])
    exact ⟨a,(memDifferent a).mp (by simp [setEq]),by rwa [← swapped,flips]⟩

theorem parity_exchange_small {I : Type} [Fintype I] [DecidableEq I] {R : Set (I → Bool)}
    (width : Fintype.card I≤3) (present : R.Nonempty)
    (uniform : ∀ x∈R, ∀ y∈R, parityOn Finset.univ x=parityOn Finset.univ y) :
    IsEvenDeltaMatroid R :=
  parity_exchange_distance present uniform fun _ _ _ _ =>
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simpa using width)

def constantFour : Set (Fin 4 → Bool) := {fun _ => false, fun _ => true}

theorem constantFour_uniform :
    ∀ x∈constantFour, ∀ y∈constantFour, parityOn Finset.univ x=parityOn Finset.univ y := by
  intro x hx y hy
  simp only [constantFour,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem constantFour_no_exchange : ¬ IsDeltaMatroid constantFour := by
  intro h
  obtain ⟨j,_,flip⟩ := h.exchange (show (fun _ => false)∈constantFour by simp [constantFour])
    (show (fun _ => true)∈constantFour by simp [constantFour]) (i := 0) (by decide)
  simp only [constantFour,Set.mem_insert_iff,Set.mem_singleton_iff] at flip
  rcases flip with zero | one
  · have value := congrFun zero 0
    simp [flipOn_apply] at value
  · have first : (1 : Fin 4)=j := by
      simpa [flipOn_apply,show (1 : Fin 4)≠0 by decide] using congrFun one 1
    have second : (2 : Fin 4)=j := by
      simpa [flipOn_apply,show (2 : Fin 4)≠0 by decide] using congrFun one 2
    exact (by decide : (1 : Fin 4)≠2) (first.trans second.symm)

def firstName (v : Nat) : Nat := 2*v

def secondName (f : CSP Table Nat) (v : Nat) : Nat :=
  2*v+(if f.vars.count v=1 then 0 else 1)

theorem firstName_decode (v : Nat) : firstName v/2=v := by unfold firstName; omega

theorem secondName_decode (f : CSP Table Nat) (v : Nat) : secondName f v/2=v := by
  unfold secondName
  split <;> omega

private theorem firstName_injective : Function.Injective firstName :=
  fun _ _ h => (firstName_decode _).symm.trans ((congrArg (·/2) h).trans (firstName_decode _))

private theorem secondName_injective (f : CSP Table Nat) : Function.Injective (secondName f) :=
  fun _ _ h => (secondName_decode _ _).symm.trans ((congrArg (·/2) h).trans (secondName_decode _ _))

def double (f : CSP Table Nat) : CSP Table Nat := f.relabel firstName ++ f.relabel (secondName f)

theorem double_length (f : CSP Table Nat) : (double f).length=2*f.length := by
  simp [double,CSP.relabel,Nat.two_mul]

theorem double_exact (f : CSP Table Nat) : (double f).Satisfiable Table.sem ↔ f.Satisfiable Table.sem := by
  have eval (a : Nat → Bool) : (double f).eval Table.sem a =
      (f.eval Table.sem (a ∘ firstName) && f.eval Table.sem (a ∘ secondName f)) := by
    calc
      _ = ((f.relabel firstName).eval Table.sem a && (f.relabel (secondName f)).eval Table.sem a) :=
        List.all_append
      _ = _ := by simp only [CSP.eval_relabel]
  constructor
  · rintro ⟨a,ha⟩
    rw [eval] at ha
    exact ⟨_,(Bool.and_eq_true_iff.mp ha).1⟩
  · rintro ⟨a,ha⟩
    let b := fun v => a (v/2)
    have first : b ∘ firstName=a := funext (fun v => congrArg a (firstName_decode v))
    have second : b ∘ secondName f=a := funext (fun v => congrArg a (secondName_decode f v))
    exact ⟨b,by simp [eval,first,second,ha]⟩

private theorem sameName (f : CSP Table Nat) (v : Nat) (single : f.vars.count v=1) :
    secondName f v=firstName v := by simp [secondName,firstName,single]

private theorem otherName (f : CSP Table Nat) (v w : Nat) (multiple : f.vars.count v≠1) :
    firstName w≠secondName f v := by
  simp [firstName,secondName,multiple]
  omega

theorem double_edge (f : CSP Table Nat) (scope : ∀ c∈f, c.scope.Nodup)
    (bound : ∀ v, f.vars.count v≤2) : EdgeInstance (double f) := by
  apply edgeInstance_of_count_vars
  · intro i
    have listed : (double f)[i.val]∈double f := List.getElem_mem i.isLt
    rcases List.mem_append.mp listed with left | right
    · obtain ⟨c,used,eq⟩ := List.mem_map.mp left
      rw [← eq]
      exact (scope c used).map firstName_injective
    · obtain ⟨c,used,eq⟩ := List.mem_map.mp right
      rw [← eq]
      exact (scope c used).map (secondName_injective f)
  · intro label used
    have vars : (double f).vars=f.vars.map firstName ++ f.vars.map (secondName f) := by
      simp [double,CSP.vars,List.flatMap_append,List.flatMap_map,List.map_flatMap,
        CSP.relabel,Constraint.relabel]
    have first (v : Nat) : (f.vars.map firstName).count (firstName v)=f.vars.count v :=
      List.count_map_of_injective _ _ firstName_injective _
    have second (v : Nat) : (f.vars.map (secondName f)).count (secondName f v)=f.vars.count v :=
      List.count_map_of_injective _ _ (secondName_injective f) _
    rw [vars] at used ⊢
    rw [List.count_append]
    rcases List.mem_append.mp used with inFirst | inSecond
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp inFirst
      rw [first]
      have pos := List.count_pos_iff.mpr hv
      by_cases once : f.vars.count v=1
      · rw [← sameName f v once,second,once]
      · have miss : firstName v∉f.vars.map (secondName f) := by
          intro found
          obtain ⟨w,hw,eq⟩ := List.mem_map.mp found
          have same : w=v := by
            have decoded := congrArg (·/2) eq
            rwa [secondName_decode,firstName_decode] at decoded
          exact otherName f v v once (same ▸ eq.symm)
        rw [List.count_eq_zero.mpr miss]
        have cap := bound v
        omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp inSecond
      rw [second]
      have pos := List.count_pos_iff.mpr hv
      by_cases once : f.vars.count v=1
      · rw [sameName f v once,first,once]
      · have miss : secondName f v∉f.vars.map firstName := by
          intro found
          obtain ⟨w,_,eq⟩ := List.mem_map.mp found
          exact otherName f v w once eq
        rw [List.count_eq_zero.mpr miss]
        have cap := bound v
        omega

def Allowed (c : Constraint Table Nat) : Set (Fin c.scope.length → Bool) :=
  {x | c.rel.sem (List.ofFn x)=true}

theorem double_even (f : CSP Table Nat) (localEven : ∀ c∈f, IsEvenDeltaMatroid (Allowed c)) :
    EdgeInstance.EvenConstraints Table.sem (double f) := by
  intro i
  change IsEvenDeltaMatroid (Allowed ((double f)[i.val]))
  have listed : (double f)[i.val]∈double f := List.getElem_mem i.isLt
  have transport (c : Constraint Table Nat) (used : c∈f) (labels : Nat → Nat) :
      IsEvenDeltaMatroid (Allowed (c.relabel labels)) := by
    let R (n : Nat) : Set (Fin n → Bool) := {x | c.rel.sem (List.ofFn x)=true}
    change IsEvenDeltaMatroid (R (c.scope.map labels).length)
    rw [List.length_map]
    exact localEven c used
  rcases List.mem_append.mp listed with left | right
  · obtain ⟨c,used,eq⟩ := List.mem_map.mp left
    rw [← eq]
    exact transport c used _
  · obtain ⟨c,used,eq⟩ := List.mem_map.mp right
    rw [← eq]
    exact transport c used _

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge
