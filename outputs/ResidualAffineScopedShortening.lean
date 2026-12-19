import ResidualAffineSharedEliminationCNF
import ResidualComponentCutAffineQuotientNative

/-! Keep the extracted affine system as a separate conjunct while simplifying its CNF body. -/
namespace CanonicalResidual.AffineScopedShortening

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (tautology tautology_true)

abbrev Scope := Nat × Nat × Nat
abbrev Job := Scope × Bool
abbrev Mixed := XORSAT.System × CNF Nat
abbrev Prepared := Bool × Mixed

def order2 (p : Nat × Nat) : Nat × Nat :=
  if p.1 ≤ p.2 then p else (p.2,p.1)

def order3 (s : Scope) : Scope :=
  let first := order2 (s.1,s.2.1)
  let last := order2 (first.2,s.2.2)
  let front := order2 (first.1,last.1)
  (front.1,front.2,last.2)

def labels (s : Scope) : List Nat := [s.1,s.2.1,s.2.2]

private theorem order2_perm (p : Nat × Nat) : [ (order2 p).1,(order2 p).2 ].Perm [p.1,p.2] := by
  by_cases h : p.1 ≤ p.2
  · simp [order2,h]
  · simpa [order2,h] using (List.Perm.swap p.1 p.2 [])

theorem order3_perm (s : Scope) : (labels (order3 s)).Perm (labels s) := by
  let first := order2 (s.1,s.2.1)
  let last := order2 (first.2,s.2.2)
  let front := order2 (first.1,last.1)
  have firstPerm := (order2_perm (s.1,s.2.1)).append_right [s.2.2]
  have lastPerm := (order2_perm (first.2,s.2.2)).cons first.1
  have frontPerm := (order2_perm (first.1,last.1)).append_right [last.2]
  exact frontPerm.trans (lastPerm.trans firstPerm)

theorem order3_sorted (s : Scope) :
    (order3 s).1 ≤ (order3 s).2.1 ∧ (order3 s).2.1 ≤ (order3 s).2.2 := by
  have ordered (p : Nat × Nat) : (order2 p).1 ≤ (order2 p).2 := by
    unfold order2
    split <;> simp_all
    omega
  have upper (p : Nat × Nat) : p.1 ≤ (order2 p).2 := by
    unfold order2
    split <;> simp_all
  let front := order2 (s.1,s.2.1)
  let back := order2 (front.2,s.2.2)
  change (order2 (front.1,back.1)).1 ≤ (order2 (front.1,back.1)).2 ∧
    (order2 (front.1,back.1)).2 ≤ back.2
  refine ⟨ordered _,?_⟩
  have fromFront : front.1 ≤ back.2 := (ordered _).trans (upper (front.2,s.2.2))
  unfold order2
  split
  · exact ordered _
  · exact fromFront

def support (r : Clause Nat) : Option Scope :=
  match r with
  | [x,y,z] => some (order3 (x.1,y.1,z.1))
  | _ => none

def choices (s : Scope) : List Job := [(s,false),(s,true)]

def jobs (f : CNF Nat) : List Job := ((f.filterMap support).dedup).flatMap choices

def equation (p : Job) : AffineEquation Nat := ⟨labels p.1,p.2⟩

def select (p : List Job × List Bool) : List Job :=
  ((p.1.zip p.2).filter Prod.snd).map Prod.fst

def batch (p : XORSAT.System × List Job) : Bool × List Job :=
  let result := AffineSharedElimination.run (p.1,p.2.map equation)
  (result.1,select (p.2,result.2))

theorem batch_live (k : XORSAT.System) (js : List Job) :
    (batch (k,js)).1 = true ↔ XORSAT.Satisfiable k := AffineSharedElimination.run_live _

theorem batch_exact (k : XORSAT.System) (js : List Job) (p : Job) :
    p ∈ (batch (k,js)).2 ↔ p ∈ js ∧ ∀ a, k.Holds a → (equation p).Holds a := by
  let qs := js.map equation
  constructor
  · intro h
    obtain ⟨⟨tag,bit⟩,seen,rfl⟩ := List.mem_map.mp h
    obtain ⟨inZip,pass⟩ := List.mem_filter.mp seen
    have yes : bit = true := pass
    subst bit
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp inZip
    obtain ⟨listed,trueAt⟩ := List.getElem?_zip_eq_some.mp atI
    obtain ⟨q,row,entailed⟩ := (AffineSharedElimination.run_replies (k,qs) i).mp trueAt
    have shape : qs[i]? = some (equation tag) := by simp [qs,List.getElem?_map,listed]
    rw [shape] at row
    exact ⟨List.mem_of_getElem? listed,Option.some.inj row ▸ entailed⟩
  · rintro ⟨used,entailed⟩
    obtain ⟨i,listed⟩ := List.mem_iff_getElem?.mp used
    have shape : qs[i]? = some (equation p) := by simp [qs,List.getElem?_map,listed]
    have atI := (AffineSharedElimination.run_replies (k,qs) i).mpr ⟨_,shape,entailed⟩
    exact List.mem_map.mpr ⟨(p,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨listed,atI⟩),rfl⟩,rfl⟩

def denial (x y z : Literal Nat) : Bool := (!x.2) + (!y.2) + (!z.2)

theorem holds_sorted (a : Nat → Bool) (x y z : Nat) (b : Bool) :
    (equation (order3 (x,y,z),b)).Holds a ↔ a x + a y + a z = b := by
  change ((labels (order3 (x,y,z))).map a).sum = b ↔ _
  rw [((order3_perm (x,y,z)).map a).sum_eq]
  change a x + (a y + (a z + 0)) = b ↔ _
  rw [add_zero,add_assoc]

theorem odd_row (a : Nat → Bool) (x y z : Literal Nat)
    (h : a x.1 + a y.1 + a z.1 = !(denial x y z)) :
    Clause.eval a [x,y,z] = true := by
  obtain ⟨x,bx⟩ := x
  obtain ⟨y,by'⟩ := y
  obtain ⟨z,bz⟩ := z
  cases bx <;> cases by' <;> cases bz <;>
    cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp_all [denial,Clause.eval_cons,Literal.eval,Bool.add_eq_xor]

theorem even_row (a : Nat → Bool) (x y z : Literal Nat)
    (h : a x.1 + a y.1 + a z.1 = denial x y z) :
    Clause.eval a [x,y,z] = Clause.eval a [x,y] := by
  obtain ⟨x,bx⟩ := x
  obtain ⟨y,by'⟩ := y
  obtain ⟨z,bz⟩ := z
  cases bx <;> cases by' <;> cases bz <;>
    cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp_all [denial,Clause.eval_cons,Literal.eval,Bool.add_eq_xor]

def cut (qs : List Job) (r : Clause Nat) : Option (Clause Nat) :=
  if tautology r then none else
    match r with
    | [x,y,z] =>
      let s := order3 (x.1,y.1,z.1)
      let b := denial x y z
      if qs.contains (s,!b) then none
      else if qs.contains (s,b) then some [x,y]
      else some r
    | _ => some r

theorem cut_eval (qs : List Job) (r : Clause Nat) (a : Nat → Bool)
    (model : ∀ q ∈ qs, (equation q).Holds a) :
    ((cut qs r).map (Clause.eval a)).getD true = r.eval a := by
  by_cases trivial : tautology r = true
  · simp [cut,trivial,tautology_true r a trivial]
  · rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
    · simp [cut,trivial]
    · simp [cut,trivial]
    · simp [cut,trivial]
    · let s := order3 (x.1,y.1,z.1)
      let b := denial x y z
      by_cases delete : qs.contains (s,!b) = true
      · have odd := (holds_sorted a x.1 y.1 z.1 (!b)).mp (model _ (List.contains_iff_mem.mp delete))
        have yes : (s,!b) ∈ qs := List.contains_iff_mem.mp delete
        dsimp only [s,b] at yes
        have erase : cut qs [x,y,z] = none := by simp [cut,trivial,yes]
        rw [erase]
        exact (odd_row a x y z odd).symm
      · by_cases shorten : qs.contains (s,b) = true
        · have even := (holds_sorted a x.1 y.1 z.1 b).mp (model _ (List.contains_iff_mem.mp shorten))
          have no : (s,!b) ∉ qs := fun h => delete (List.contains_iff_mem.mpr h)
          have yes : (s,b) ∈ qs := List.contains_iff_mem.mp shorten
          dsimp only [s,b] at no yes
          have reduced : cut qs [x,y,z] = some [x,y] := by simp [cut,trivial,no,yes]
          rw [reduced]
          exact (even_row a x y z even).symm
        · have noDelete : (s,!b) ∉ qs := fun h => delete (List.contains_iff_mem.mpr h)
          have noShorten : (s,b) ∉ qs := fun h => shorten (List.contains_iff_mem.mpr h)
          dsimp only [s,b] at noDelete noShorten
          have keep : cut qs [x,y,z] = some [x,y,z] := by simp [cut,trivial,noDelete,noShorten]
          rw [keep]
          rfl
    · simp [cut,trivial]

theorem body_eval (qs : List Job) (f : CNF Nat) (a : Nat → Bool)
    (model : ∀ q ∈ qs, (equation q).Holds a) :
    CNF.eval a (f.filterMap (cut qs)) = f.eval a := by
  induction f with
  | nil => rfl
  | cons row rest ih =>
    have rowExact := cut_eval qs row a model
    cases test : cut qs row <;>
      simp only [List.filterMap_cons,test,Option.map_none,Option.map_some,Option.getD_none,
        Option.getD_some,CNF.eval_cons] at rowExact ⊢
    · rw [← rowExact,Bool.true_and,ih]
    · rw [rowExact,ih]

def prepare (f : CNF Nat) : Prepared :=
  let k := AffineCertificate.extract f
  let out := batch (k,jobs f)
  (out.1,(k,f.filterMap (cut out.2)))

def Mixed.Holds (p : Mixed) (a : Nat → Bool) : Prop := p.1.Holds a ∧ p.2.eval a = true

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).2.Holds a ↔ f.eval a = true := by
  let k := AffineCertificate.extract f
  let qs := (batch (k,jobs f)).2
  have rewrite : k.Holds a → CNF.eval a (f.filterMap (cut qs)) = f.eval a :=
    fun ha => body_eval qs f a (fun q hq => ((batch_exact k (jobs f) q).mp hq).2 a ha)
  constructor
  · rintro ⟨core,body⟩
    exact (rewrite core).symm.trans body
  · intro model
    have core := AffineCertificate.extract_holds model
    exact ⟨core,(rewrite core).trans model⟩

theorem prepare_live (f : CNF Nat) :
    (prepare f).1 = true ↔ XORSAT.Satisfiable (prepare f).2.1 := batch_live _ _

end CanonicalResidual.AffineScopedShortening
