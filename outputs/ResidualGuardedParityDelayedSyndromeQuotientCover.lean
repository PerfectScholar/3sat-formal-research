import ResidualGuardedParityDelayedSyndromeQuotientClosure

/-! Recover the quotient cover with all its periods exposed homogeneously. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Periods (linear homogeneous)
open Cslib.Logic.PL

def coordinate (f : Factor) (i : Nat) : List Nat := ((basis f)[i]?.map (restrict f.1)).getD []

def substitute (f : Factor) (e : Eqn) : Eqn := ⟨e.vars.flatMap (coordinate f),e.rhs⟩

private theorem coordinate_exact (f : Factor) (a : Assignment) (i : Nat) :
    linear (coordinate f i) a = decode (read f a) i := by
  cases seen : (basis f)[i]? <;> simp [coordinate,decode,read,signature,seen,linear,value,Bool.zero_eq_false]

private theorem linear_substitute (f : Factor) (a : Assignment) (vs : List Nat) :
    linear (vs.flatMap (coordinate f)) a = linear vs (decode (read f a)) := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    have next := congrArg₂ (· + ·) (coordinate_exact f a i) ih
    simpa only [linear,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using next

theorem substitute_exact (f : Factor) (F : Equations) (a : Assignment) :
    AffineSystem.Holds (F.map (substitute f)) a ↔ F.Holds (decode (read f a)) := by
  simp only [AffineSystem.Holds,List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  change linear (e.vars.flatMap (coordinate f)) a = e.rhs ↔ _
  rw [linear_substitute]
  rfl

private theorem substitute_scope (f : Factor) (F : Equations) : Affine.scope f.1 (F.map (substitute f)) := by
  intro e he v hv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,_,relevant⟩ := List.mem_flatMap.mp hv
  unfold coordinate at relevant
  cases h : (basis f)[i]? with
  | none => simp [h] at relevant
  | some row => exact List.contains_iff_mem.mp (List.mem_filter.mp (show v ∈ restrict f.1 row by
      simpa only [h,Option.map_some,Option.getD_some] using relevant)).2

def option (f : Factor) (ts : List Bits) (s : Bits) : Equations :=
  (close (fiber s) ts).map (substitute f)

def exactCover (f : Factor) : Factor :=
  let ts := periods f
  (f.1,(points f).map (option f ts))

private theorem fiber_live (s : Bits) : ∃ a, (fiber s).Holds a :=
  ⟨decode s,(fiber_exact ..).mpr (code_decode s)⟩

private theorem option_keeps {f : Factor} (a : Assignment) (s : Bits) (same : read f a = s) :
    (option f (periods f) s).Holds a := by
  apply (substitute_exact ..).mpr
  apply close_extends
  apply (fiber_exact ..).mpr
  rw [same,code_decode]

theorem exactCover_exact (f : Factor) (valid : Scoped f) (a : Assignment) :
    Local (exactCover f) a ↔ Local f a := by
  simp only [Local,exactCover]
  constructor
  · rintro ⟨S,listed,sat⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp listed
    have out := (substitute_exact f (close (fiber s) (periods f)) a).mp sat
    have input (b : Assignment) (hb : (fiber s).Holds b) : code (basis f).length b ∈ points f := by
      rw [← point_width hs,(fiber_exact ..).mp hb]
      exact hs
    have h := close_on_points f (periods f) (fun _ hx => hx) (fiber s) (fiber_live s) input _ out
    rw [← read_length f a,code_decode] at h
    exact (points_exact valid _).mp h
  · intro live
    exact ⟨_,List.mem_map_of_mem ((points_exact valid a).mpr live),option_keeps a _ rfl⟩

theorem exactCover_scoped (f : Factor) : Scoped (exactCover f) := by
  intro S listed
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp listed
  exact substitute_scope f (close (fiber s) (periods f))

theorem exactCover_width (f : Factor) {F : Equations} (listed : F ∈ (exactCover f).2) :
    F.length ≤ (basis f).length := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp listed
  calc
    (option f (periods f) s).length = (close (fiber s) (periods f)).length := List.length_map _
    _ ≤ (fiber s).length := close_count ..
    _ = (basis f).length := by simp only [fiber,List.length_map,List.length_range,point_width hs]

theorem exactCover_homogeneous {f : Factor} {d : Assignment} (ht : read f d ∈ periods f)
    {F : Equations} (listed : F ∈ (exactCover f).2) : homogeneous F d := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp listed
  obtain ⟨ref,_,same⟩ := (localTable_exact ..).mp hs
  have here : (option f (periods f) s).Holds ref := option_keeps ref s same
  have moved : (option f (periods f) s).Holds (shift ref d) := by
    apply (substitute_exact ..).mpr
    rw [read_shift,decode_add ((read_length f ref).trans (read_length f d).symm)]
    exact (close_invariant (fiber s) (periods f) (fiber_live s) (read f d) (.inr ht) _).mp
      ((substitute_exact ..).mp here)
  intro e he
  have left : linear e.vars ref = e.rhs := here e he
  have right : linear e.vars (shift ref d) = e.rhs := moved e he
  rw [linear_shift,← left] at right
  exact (show ∀ x y : Bool, x+y=x → y=0 from fun x y => by cases x <;> cases y <;> decide) _ _ right

def allowance (f : Factor) : Nat := 2 + f.1.length + f.2.length + (f.2.map List.length).sum

def affordable (f : Factor) : Bool := decide ((basis f).length ≤ (allowance f).log2)

theorem affordable_iff (f : Factor) : affordable f = true ↔ 2^(basis f).length ≤ allowance f := by
  rw [affordable,decide_eq_true_eq]
  apply Nat.le_log2
  unfold allowance
  omega

def improve (f : Factor) : Factor := if affordable f then exactCover f else f

theorem improve_exact (f : Factor) (a : Assignment) (valid : Scoped f) : Local (improve f) a ↔ Local f a := by
  unfold improve
  split
  · exact exactCover_exact f valid a
  · rfl

theorem improve_scoped (f : Factor) (valid : Scoped f) : Scoped (improve f) := by
  unfold improve
  split
  · exact exactCover_scoped f
  · exact valid

theorem improve_names (f : Factor) : (improve f).1 = f.1 := by
  unfold improve
  split <;> rfl

def improveBody (fs : Body) : Body := fs.map improve

theorem improveBody_exact (fs : Body) (valid : Valid fs) (a : Assignment) :
    Holds (improveBody fs) a ↔ Holds fs a := by
  simp only [improveBody,Holds,List.forall_mem_map]
  exact forall_congr' fun f => forall_congr' fun hf => improve_exact f a (valid.1 f hf)

theorem improveBody_valid (fs : Body) (valid : Valid fs) : Valid (improveBody fs) := by
  refine ⟨?_,List.pairwise_map.mpr ?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact improve_scoped g (valid.1 g hg)
  · exact valid.2.imp (by intro a b apart; simpa only [Apart,improve_names] using apart)

theorem affordable_cost (f : Factor) (yes : affordable f = true) :
    (words (basis f).length).length * f.2.length ≤ (allowance f)^2 ∧
    (words (basis f).length).length * (points f).length * (points f).length ≤ (allowance f)^3 ∧
    (points f).length * (periods f).length ≤ (allowance f)^2 := by
  have budget : 2^(basis f).length ≤ allowance f := (affordable_iff f).mp yes
  have wordsBound : (words (basis f).length).length ≤ allowance f := (words_length _).le.trans budget
  have choiceBound : f.2.length ≤ allowance f := by unfold allowance; omega
  have pointBound := (points_length f).trans budget
  have periodBound := (periods_length f).trans budget
  simp only [pow_succ,pow_zero,one_mul]
  exact ⟨Nat.mul_le_mul wordsBound choiceBound,
    Nat.mul_le_mul (Nat.mul_le_mul wordsBound pointBound) pointBound,Nat.mul_le_mul pointBound periodBound⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient.exactCover_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient.exactCover_homogeneous
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Quotient.affordable_cost
