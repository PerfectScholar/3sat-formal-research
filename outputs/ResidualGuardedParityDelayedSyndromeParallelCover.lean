import ResidualGuardedParityDelayedSyndromeParallel

/-! Compress each local union by removing empty alternatives and coalescing parallel ones. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels

open Cofactor (Assignment)
open AffineRows (Equations)
open Cslib.Logic.PL Cslib.Complexity

def canJoin (F G : Equations) : Bool := parallel F G && XORSAT.solve G

def insertAlternative (F : Equations) : List Equations → List Equations
  | [] => [F]
  | G::rest =>
    if canJoin F G then join F G::rest else G::insertAlternative F rest

theorem insertAlternative_exact (F : Equations) (choices : List Equations) (a : Assignment) :
    (∃ S ∈ insertAlternative F choices, S.Holds a) ↔
      F.Holds a ∨ ∃ S ∈ choices, S.Holds a := by
  have cons (G : Equations) (rest : List Equations) :
      (∃ S ∈ G::rest, S.Holds a) ↔ G.Holds a ∨ ∃ S ∈ rest, S.Holds a := by
    constructor
    · rintro ⟨S,hS,sat⟩
      rcases List.mem_cons.mp hS with rfl | tail
      · exact .inl sat
      · exact .inr ⟨S,tail,sat⟩
    · rintro (head | ⟨S,hS,sat⟩)
      · exact ⟨G,List.mem_cons_self,head⟩
      · exact ⟨S,List.mem_cons_of_mem _ hS,sat⟩
  induction choices with
  | nil => simp [insertAlternative]
  | cons G rest ih =>
    by_cases both : canJoin F G = true
    · obtain ⟨par,live⟩ := Bool.and_eq_true_iff.mp both
      rw [insertAlternative,ite_eq_left both,cons,join_exact F G par live a,cons]
      tauto
    · rw [insertAlternative,ite_eq_right both]
      refine (cons G _).trans ((or_congr Iff.rfl ih).trans ?_)
      rw [cons G rest]
      tauto

theorem insertAlternative_scoped (ns : List Nat) (F : Equations) (choices : List Equations)
    (first : Affine.scope ns F) (others : ∀ G ∈ choices, Affine.scope ns G) :
    ∀ G ∈ insertAlternative F choices, Affine.scope ns G := by
  induction choices with
  | nil =>
    intro G used
    obtain rfl := List.mem_singleton.mp used
    exact first
  | cons G rest ih =>
    have atRest (H : Equations) (hH : H ∈ rest) : Affine.scope ns H :=
      others H (List.mem_cons_of_mem _ hH)
    by_cases merge : canJoin F G = true
    · rw [insertAlternative,ite_eq_left merge]
      exact List.forall_mem_cons.mpr ⟨join_scope ns first,atRest⟩
    · rw [insertAlternative,ite_eq_right merge]
      exact List.forall_mem_cons.mpr ⟨others G List.mem_cons_self,ih atRest⟩

theorem insertAlternative_count (F : Equations) (choices : List Equations) :
    (insertAlternative F choices).length ≤ choices.length+1 := by
  induction choices with
  | nil => rfl
  | cons G rest ih =>
    unfold insertAlternative
    split
    · exact Nat.le_succ _
    · exact Nat.succ_le_succ ih

def shorten (f : Factor) : Factor :=
  (f.1,(f.2.filter XORSAT.solve).foldl (fun cur F => insertAlternative F cur) [])

theorem shorten_exact (f : Factor) (a : Assignment) : Local (shorten f) a ↔ Local f a := by
  have fold (todo seen : List Equations) :
      (∃ S ∈ todo.foldl (fun cur F => insertAlternative F cur) seen, S.Holds a) ↔
        (∃ S ∈ seen, S.Holds a) ∨ ∃ S ∈ todo, S.Holds a := by
    induction todo generalizing seen with
    | nil => simp
    | cons F todo ih =>
      rw [List.foldl_cons,ih,insertAlternative_exact]
      constructor
      · rintro ((h | old) | ⟨S,hS,sat⟩)
        · exact .inr ⟨F,List.mem_cons_self,h⟩
        · exact .inl old
        · exact .inr ⟨S,List.mem_cons_of_mem _ hS,sat⟩
      · rintro (old | ⟨S,hS,sat⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp hS with rfl | tail
          · exact .inl (.inl sat)
          · exact .inr ⟨S,tail,sat⟩
  simp only [Local,shorten,fold,List.not_mem_nil,false_and,exists_const,false_or]
  constructor
  · rintro ⟨S,used,sat⟩
    exact ⟨S,(List.mem_filter.mp used).1,sat⟩
  · rintro ⟨S,used,sat⟩
    exact ⟨S,List.mem_filter.mpr ⟨used,(XORSAT.solve_eq_true_iff _).mpr ⟨a,sat⟩⟩,sat⟩

theorem shorten_scoped (f : Factor) (valid : Scoped f) : Scoped (shorten f) := by
  have fold (todo seen : List Equations) (yet : ∀ F ∈ todo, Affine.scope f.1 F)
      (old : ∀ F ∈ seen, Affine.scope f.1 F) :
      ∀ S ∈ todo.foldl (fun cur F => insertAlternative F cur) seen, Affine.scope f.1 S := by
    induction todo generalizing seen with
    | nil => exact old
    | cons F rest ih =>
      exact ih _ (fun s h => yet s (List.mem_cons_of_mem _ h))
        (insertAlternative_scoped _ _ _ (yet F List.mem_cons_self) old)
  exact fold _ [] (fun F hf => valid F (List.mem_filter.mp hf).1) (by simp)

theorem shorten_count (f : Factor) : (shorten f).2.length ≤ f.2.length := by
  have fold (todo seen : List Equations) :
      (todo.foldl (fun cur F => insertAlternative F cur) seen).length ≤ seen.length+todo.length := by
    induction todo generalizing seen with
    | nil => simp
    | cons F rest ih =>
      have next := ih (insertAlternative F seen)
      have bound := insertAlternative_count F seen
      simp only [List.foldl_cons,List.length_cons]
      omega
  exact (fold _ []).trans (by simpa only [List.length_nil,Nat.zero_add] using List.length_filter_le XORSAT.solve f.2)

def simplify (fs : Body) : Body := fs.map shorten

theorem simplify_exact (fs : Body) (a : Assignment) : Holds (simplify fs) a ↔ Holds fs a := by
  simp only [Holds,simplify,List.forall_mem_map,shorten_exact]

theorem simplify_valid (fs : Body) (valid : Valid fs) : Valid (simplify fs) :=
  ⟨fun s hs => by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    exact shorten_scoped f (valid.1 f hf),List.pairwise_map.mpr valid.2⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.shorten_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.shorten_count
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.simplify_valid
