import ResidualGuardedParityDelayedSyndromeParallel

/-! Learn common affine rows and discard alternatives incompatible with the target guard. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target

open AffineRows (Equations Eqn)
open Cofactor (Assignment)
open Cslib.Logic.PL Cslib.Complexity

def common (f : Factor) : Equations :=
  f.2.flatten.filter (fun e => f.2.all (fun F => AffineWidthTwo.implies (F,e)))

theorem common_holds {f : Factor} {a : Assignment} (sat : Local f a) : (common f).Holds a := by
  obtain ⟨F,hF,ok⟩ := sat
  intro e he
  have impl := List.all_eq_true.mp (List.mem_filter.mp he).2 F hF
  exact (AffineWidthTwo.implies_exact F e).mp impl a ok

def context (G : Equations) (fs : Body) : Equations := G ++ fs.flatMap common

theorem context_holds {G : Equations} {fs : Body} {a : Assignment}
    (guard : G.Holds a) (body : Holds fs a) : (context G fs).Holds a := by
  intro e he
  rcases List.mem_append.mp he with fromGuard | learned
  · exact guard e fromGuard
  · obtain ⟨f,hf,used⟩ := List.mem_flatMap.mp learned
    exact common_holds (body f hf) e used

theorem context_length (G : Equations) (fs : Body) :
    (context G fs).length ≤ G.length+(fs.map (fun f => f.2.flatten.length)).sum := by
  have extra : (fs.flatMap common).length ≤ (fs.map (fun f => f.2.flatten.length)).sum := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (List.length_filter_le _ _) ih
  simpa only [context,List.length_append] using Nat.add_le_add_left extra G.length

def filterOptions (B : Equations) (f : Factor) : Factor :=
  (f.1,f.2.filter (fun F => XORSAT.solve (B++F)))

def prune (G : Equations) (fs : Body) : Body := fs.map (filterOptions (context G fs))

theorem prune_valid (G : Equations) (fs : Body) (well : Valid fs) : Valid (prune G fs) := by
  refine ⟨?_,List.pairwise_map.mpr well.2⟩
  intro f hf F hF
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact well.1 g hg F (List.mem_filter.mp hF).1

theorem prune_exact (G : Equations) (fs : Body) (a : Assignment) :
    G.Holds a ∧ Holds (prune G fs) a ↔ G.Holds a ∧ Holds fs a := by
  constructor
  · rintro ⟨guard,body⟩
    exact ⟨guard,fun f hf => by
      obtain ⟨F,hF,ok⟩ := body _ (List.mem_map_of_mem hf)
      exact ⟨F,(List.mem_filter.mp hF).1,ok⟩⟩
  · rintro ⟨guard,body⟩
    refine ⟨guard,?_⟩
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨F,hF,sat⟩ := body g hg
    have together : AffineSystem.Holds (context G fs++F) a := by
      simp only [AffineSystem.Holds,List.forall_mem_append]
      exact ⟨context_holds guard body,sat⟩
    exact ⟨F,List.mem_filter.mpr ⟨hF,(XORSAT.solve_eq_true_iff ..).mpr ⟨a,together⟩⟩,sat⟩

def choices (fs : Body) : Nat := (fs.map (fun f => f.2.length)).sum

private theorem filter_counts (B : Equations) (fs : Body) :
    choices (fs.map (filterOptions B)) ≤ choices fs ∧
    (choices (fs.map (filterOptions B)) = choices fs → fs.map (filterOptions B) = fs) := by
  induction fs with
  | nil => simp [choices]
  | cons f fs ih =>
    have head := (List.filter_sublist (p := fun F => XORSAT.solve (B++F)) (l := f.2))
    have len : (filterOptions B f).2.length ≤ f.2.length := head.length_le
    refine ⟨Nat.add_le_add len ih.1,?_⟩
    intro equal
    change (filterOptions B f).2.length + choices (fs.map (filterOptions B)) = f.2.length + choices fs at equal
    have headEq : (filterOptions B f).2.length = f.2.length := by have := ih.1; omega
    have tailEq : choices (fs.map (filterOptions B)) = choices fs := by omega
    have same : filterOptions B f = f := Prod.ext rfl (head.eq_of_length headEq)
    exact congrArg₂ List.cons same (ih.2 tailEq)

theorem prune_count (G : Equations) (fs : Body) : choices (prune G fs) ≤ choices fs :=
  (filter_counts (context G fs) fs).1

theorem prune_fixed (G : Equations) (fs : Body) (stable : ¬ choices (prune G fs) < choices fs) :
    prune G fs = fs :=
  (filter_counts (context G fs) fs).2 (Nat.le_antisymm (prune_count G fs) (Nat.le_of_not_gt stable))

def close (G : Equations) (fs : Body) : Body :=
  let next := prune G fs
  if _h : choices next < choices fs then close G next else fs
termination_by choices fs

theorem close_properties (G : Equations) (fs : Body) :
    prune G (close G fs) = close G fs ∧ choices (close G fs) ≤ choices fs ∧
    (∀ a, G.Holds a ∧ Holds (close G fs) a ↔ G.Holds a ∧ Holds fs a) ∧
    (Valid fs → Valid (close G fs)) := by
  generalize h : choices fs=n
  induction n using Nat.strongRecOn generalizing fs with
  | ind n ih =>
    rw [close]
    split
    · rename_i less
      have index : choices (prune G fs) < n := h ▸ less
      obtain ⟨fix,count,exactAt,valid⟩ := ih _ index _ rfl
      exact ⟨fix,count.trans (Nat.le_of_lt index),fun a => (exactAt a).trans (prune_exact G fs a),
        fun ok => valid (prune_valid G fs ok)⟩
    · rename_i same
      exact ⟨prune_fixed G fs same,h.le,fun _ => Iff.rfl,id⟩

theorem close_steps (G : Equations) (fs : Body) :
    ∃ k, (prune G)^[k] fs = close G fs ∧ k + choices (close G fs) ≤ choices fs := by
  generalize h : choices fs=n
  induction n using Nat.strongRecOn generalizing fs with
  | ind n ih =>
    rw [close]
    split
    · rename_i less
      have index : choices (prune G fs) < n := h ▸ less
      obtain ⟨k,eq,cap⟩ := ih _ index _ rfl
      refine ⟨k+1,?_,by omega⟩
      rw [Function.iterate_succ_apply,eq]
    · exact ⟨0,rfl,by omega⟩

theorem close_scopes (G : Equations) (fs : Body) : (close G fs).map Prod.fst = fs.map Prod.fst := by
  obtain ⟨k,run,cap⟩ := close_steps G fs
  rw [← run]
  clear run cap
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simpa only [prune,List.map_map,Function.comp_def,filterOptions] using ih

def probe (G : Equations) (fs : Body) : Option Bool :=
  let B := context G fs
  if !(XORSAT.solve B) || fs.any (fun f => f.2.isEmpty) then some false
  else if fs.all (fun f => f.2.any (Parallels.entails B)) then some true else none

theorem probe_exact (G : Equations) (fs : Body) {b : Bool} (result : probe G fs = some b) :
    b = true ↔ ∃ a, G.Holds a ∧ Holds fs a := by
  let B := context G fs
  change (if !(XORSAT.solve B) || fs.any (fun f => f.2.isEmpty) then some false
    else if fs.all (fun f => f.2.any (Parallels.entails B)) then some true else none) = some b at result
  by_cases fails : (!(XORSAT.solve B) || fs.any (fun f => f.2.isEmpty)) = true
  · rw [ite_eq_left fails] at result
    have bit : b = false := (Option.some.inj result).symm
    have no : ¬ ∃ a, G.Holds a ∧ Holds fs a := by
      rintro ⟨a,guard,body⟩
      have live : XORSAT.solve B = true := (XORSAT.solve_eq_true_iff ..).mpr ⟨a,context_holds guard body⟩
      have empty : fs.any (fun f => f.2.isEmpty) = true := by simpa only [live,Bool.not_true,Bool.false_or] using fails
      obtain ⟨f,hf,none⟩ := List.any_eq_true.mp empty
      obtain ⟨F,hF,_⟩ := body f hf
      rw [List.isEmpty_iff.mp none] at hF
      exact List.not_mem_nil hF
    simp [bit,no]
  · by_cases enough : fs.all (fun f => f.2.any (Parallels.entails B)) = true
    · rw [ite_eq_right fails,ite_eq_left enough] at result
      have bit : b = true := (Option.some.inj result).symm
      have live : XORSAT.solve B = true := by
        cases h : XORSAT.solve B <;> simp [h] at fails ⊢
      obtain ⟨a,sa⟩ := (XORSAT.solve_eq_true_iff ..).mp live
      have guard : G.Holds a := fun e he => sa e (List.mem_append_left _ he)
      have body : Holds fs a := by
        intro f hf
        obtain ⟨F,hF,en⟩ := List.any_eq_true.mp (List.all_eq_true.mp enough f hf)
        exact ⟨F,hF,(Parallels.entails_exact ..).mp en a sa⟩
      exact ⟨fun _ => ⟨a,guard,body⟩,fun _ => bit⟩
    · rw [ite_eq_right fails,ite_eq_right enough] at result
      cases result

private theorem map_fixed {fs : Body} {k : Factor → Factor} (fix : fs.map k = fs) :
    ∀ f ∈ fs, k f = f := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.cons.inj fix
    intro g hg
    rcases List.mem_cons.mp hg with rfl | inside
    · exact head
    · exact ih tail g inside

theorem probe_complete_if_fixed (G : Equations) (fs : Body) (valid : Valid fs)
    (pruned : prune G fs = fs)
    (agrees : ∀ a b, (context G fs).Holds a → (context G fs).Holds b →
      ∀ f ∈ fs, ∀ v ∈ f.1, a v = b v) : ∃ bit, probe G fs = some bit := by
  let B := context G fs
  by_cases fails : (!(XORSAT.solve B) || fs.any (fun f => f.2.isEmpty)) = true
  · exact ⟨false,ite_eq_left fails⟩
  have enough : fs.all (fun f => f.2.any (Parallels.entails B)) = true := by
    apply List.all_eq_true.mpr
    intro f hf
    have nonempty : f.2 ≠ [] := by
      intro empty
      have someEmpty : fs.any (fun f => f.2.isEmpty) = true :=
        List.any_eq_true.mpr ⟨f,hf,List.isEmpty_iff.mpr empty⟩
      apply fails
      simp only [someEmpty,Bool.or_true]
    have option : ∃ F ∈ f.2, True := by
      cases h : f.2 with
      | nil => exact (nonempty h).elim
      | cons F _ => exact ⟨F,List.mem_cons_self,True.intro⟩
    obtain ⟨F,hF,_⟩ := option
    have unchanged : filterOptions B f = f := map_fixed pruned f hf
    have present : F ∈ (filterOptions B f).2 := by rw [unchanged]; exact hF
    have live := (List.mem_filter.mp present).2
    obtain ⟨a,both⟩ := (XORSAT.solve_eq_true_iff ..).mp live
    have hb : B.Holds a := fun e he => both e (List.mem_append_left _ he)
    have hF' : F.Holds a := fun e he => both e (List.mem_append_right _ he)
    refine List.any_eq_true.mpr ⟨F,hF,(Parallels.entails_exact ..).mpr ?_⟩
    intro x hx e he
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => agrees x a hx hb f hf v (valid.1 f hf F hF e he v hv))]
    exact hF' e he
  refine ⟨true,?_⟩
  unfold probe
  rw [ite_eq_right fails,ite_eq_left enough]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.close_properties
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.close_steps
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.probe_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Target.probe_complete_if_fixed
