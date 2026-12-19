import ResidualGuardedParityDelayedFactored

/-! Share identical initial factors before considering expansion of either suffix. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

open Cofactor (Assignment)
open AffineRows (Equations)
open Cslib.Logic.PL

def support (fs : Body) : List Nat := fs.flatMap Prod.fst

theorem mem_support {v : Nat} {fs : Body} : v ∈ support fs ↔ ∃ f ∈ fs, v ∈ f.1 :=
  List.mem_flatMap

def alternativeCount : Body → Nat
  | [] => 1
  | f::fs => f.2.length * alternativeCount fs

private def enumerate : Body → List Equations
  | [] => [[]]
  | f::fs =>
    let rest := enumerate fs
    f.2.flatMap fun F => rest.map (F ++ ·)

private theorem enumerate_length (fs : Body) : (enumerate fs).length = alternativeCount fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have uniform (systems : List Equations) :
        (systems.flatMap (fun F => (enumerate fs).map (F ++ ·))).length =
          systems.length * alternativeCount fs := by
      induction systems with
      | nil => simp
      | cons F systems prev =>
        simp [Nat.add_mul,Nat.add_comm,ih,prev]
    exact uniform f.2

def expand (fs : Body) : List Equations :=
  if alternativeCount fs = 0 then [] else enumerate fs

theorem expand_eq_enumerate (fs : Body) : expand fs = enumerate fs := by
  unfold expand
  split
  · rename_i zero
    exact (List.length_eq_zero_iff.mp ((enumerate_length fs).trans zero)).symm
  · rfl

theorem expand_length (fs : Body) : (expand fs).length = alternativeCount fs := by
  rw [expand_eq_enumerate,enumerate_length]

theorem mem_expand_cons {f : Factor} {fs : Body} {F : Equations} :
    F ∈ expand (f::fs) ↔ ∃ G ∈ f.2, ∃ H ∈ expand fs, G++H = F := by
  simp only [expand_eq_enumerate,enumerate,List.mem_flatMap,List.mem_map]

private theorem equations_append (F G : Equations) (a : Assignment) :
    (F++G).Holds a ↔ F.Holds a ∧ G.Holds a := by
  simp only [AffineSystem.Holds,List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he),fun e he => h e (.inr he)⟩,
    fun ⟨hF,hG⟩ e he => he.elim (hF e) (hG e)⟩

theorem expand_exact (fs : Body) (a : Assignment) :
    (∃ F ∈ expand fs, F.Holds a) ↔ Holds fs a := by
  rw [expand_eq_enumerate]
  induction fs with
  | nil => simp [enumerate,Holds,AffineSystem.Holds]
  | cons f fs ih =>
    simp only [enumerate,holds_cons,← ih,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨_,⟨F,hF,G,hG,rfl⟩,sat⟩
      obtain ⟨x,y⟩ := (equations_append F G a).mp sat
      exact ⟨⟨F,hF,x⟩,G,hG,y⟩
    · rintro ⟨⟨F,hF,x⟩,⟨G,hG,y⟩⟩
      exact ⟨F++G,⟨F,hF,G,hG,rfl⟩,(equations_append F G a).mpr ⟨x,y⟩⟩

theorem expand_scope (fs : Body) (valid : Valid fs) :
    ∀ F ∈ expand fs, Affine.scope (support fs) F := by
  rw [expand_eq_enumerate]
  induction fs with
  | nil =>
    intro F hF
    obtain rfl := List.mem_singleton.mp hF
    simp [Affine.scope]
  | cons f fs ih =>
    obtain ⟨wellScoped,_,rest⟩ := valid_cons.mp valid
    intro H hH row hr v hv
    obtain ⟨F,hF,other⟩ := List.mem_flatMap.mp hH
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp other
    rcases List.mem_append.mp hr with fromHead | fromTail
    · exact mem_support.mpr ⟨f,List.mem_cons_self,wellScoped F hF row fromHead v hv⟩
    · obtain ⟨g,hg,has⟩ := mem_support.mp (ih rest G hG row fromTail v hv)
      exact mem_support.mpr ⟨g,List.mem_cons_of_mem _ hg,has⟩

def suffixUnion (xs ys : Body) : Factor :=
  ((support xs ++ support ys).dedup,expand xs ++ expand ys)

theorem suffixUnion_exact (xs ys : Body) (a : Assignment) :
    Local (suffixUnion xs ys) a ↔ Holds xs a ∨ Holds ys a := by
  rw [← expand_exact xs a,← expand_exact ys a]
  simp only [Local,suffixUnion,List.mem_append]
  constructor
  · rintro ⟨F,hF,sat⟩
    exact hF.elim (fun h => .inl ⟨F,h,sat⟩) (fun h => .inr ⟨F,h,sat⟩)
  · rintro (⟨F,hF,sat⟩ | ⟨F,hF,sat⟩)
    · exact ⟨F,.inl hF,sat⟩
    · exact ⟨F,.inr hF,sat⟩

theorem suffixUnion_scoped (xs ys : Body) (vx : Valid xs) (vy : Valid ys) :
    Scoped (suffixUnion xs ys) := by
  intro F hF e he v hv
  apply List.mem_dedup.mpr
  exact (List.mem_append.mp hF).elim
    (fun h => List.mem_append_left _ (expand_scope xs vx F h e he v hv))
    (fun h => List.mem_append_right _ (expand_scope ys vy F h e he v hv))

def merge (cap : Nat) : Body → Body → Option Body
  | [], _ => some []
  | _::_, [] => some []
  | f::fs, g::gs =>
    if f = g then (merge cap fs gs).map (f::·)
    else if alternativeCount (f::fs) + alternativeCount (g::gs) ≤ cap
    then some [suffixUnion (f::fs) (g::gs)]
    else none

theorem merge_exact {cap : Nat} {xs ys out : Body} (made : merge cap xs ys = some out)
    (a : Assignment) : Holds out a ↔ Holds xs a ∨ Holds ys a := by
  induction xs generalizing ys out with
  | nil =>
    obtain rfl := Option.some.inj made
    simp [Holds]
  | cons f fs ih =>
    cases ys with
    | nil =>
      obtain rfl := Option.some.inj made
      simp [Holds]
    | cons g gs =>
      simp only [merge] at made
      split at made
      · rename_i same
        subst g
        obtain ⟨tail,next,rfl⟩ := Option.map_eq_some_iff.mp made
        rw [holds_cons,ih next,holds_cons,holds_cons]
        tauto
      · split at made
        · obtain rfl := Option.some.inj made
          simp [suffixUnion_exact,Holds]
        · contradiction

theorem merge_support {cap : Nat} {xs ys out : Body} (made : merge cap xs ys = some out) :
    ∀ v ∈ support out, v ∈ support xs ∨ v ∈ support ys := by
  induction xs generalizing ys out with
  | nil =>
    obtain rfl := Option.some.inj made
    simp [support]
  | cons f fs ih =>
    cases ys with
    | nil =>
      obtain rfl := Option.some.inj made
      simp [support]
    | cons g gs =>
      simp only [merge] at made
      split at made
      · rename_i same
        subst g
        obtain ⟨tail,next,rfl⟩ := Option.map_eq_some_iff.mp made
        intro v
        simp only [support,List.flatMap_cons,List.mem_append]
        exact fun h => h.elim
          (fun head => .inl (.inl head))
          (fun rest => (ih next v rest).elim (fun l => .inl (.inr l)) (fun r => .inr (.inr r)))
      · split at made
        · obtain rfl := Option.some.inj made
          intro v hv
          obtain ⟨g,here,inside⟩ := mem_support.mp hv
          obtain rfl := List.mem_singleton.mp here
          exact List.mem_append.mp (List.mem_dedup.mp inside)
        · contradiction

theorem merge_valid {cap : Nat} {xs ys out : Body} (made : merge cap xs ys = some out)
    (vx : Valid xs) (vy : Valid ys) : Valid out := by
  induction xs generalizing ys out with
  | nil =>
    obtain rfl := Option.some.inj made
    exact vx
  | cons f fs ih =>
    cases ys with
    | nil =>
      obtain rfl := Option.some.inj made
      exact vy
    | cons g gs =>
      simp only [merge] at made
      split at made
      · rename_i same
        subst g
        obtain ⟨tail,next,rfl⟩ := Option.map_eq_some_iff.mp made
        obtain ⟨wellScoped,leftApart,leftRest⟩ := valid_cons.mp vx
        obtain ⟨_,rightApart,rightRest⟩ := valid_cons.mp vy
        apply valid_cons.mpr
        refine ⟨wellScoped,?_,ih next leftRest rightRest⟩
        intro h hh v hv inside
        have used := merge_support next v (mem_support.mpr ⟨h,hh,inside⟩)
        rcases used with left | right
        · obtain ⟨x,hx,room⟩ := mem_support.mp left
          exact leftApart x hx hv room
        · obtain ⟨y,hy,room⟩ := mem_support.mp right
          exact rightApart y hy hv room
      · split at made
        · obtain rfl := Option.some.inj made
          exact valid_cons.mpr ⟨suffixUnion_scoped _ _ vx vy,by simp,by simp [Valid]⟩
        · contradiction

theorem merge_shared (cap : Nat) (common xs ys : Body) :
    merge cap (common++xs) (common++ys) = (merge cap xs ys).map (common++·) := by
  induction common with
  | nil => simp
  | cons f fs ih =>
    rw [List.cons_append,List.cons_append,merge,ite_eq_left rfl,ih,Option.map_map]
    rfl

theorem merge_shared_bound {cap : Nat} {common xs ys : Body}
    (fits : alternativeCount xs + alternativeCount ys ≤ cap)
    (diff : ∀ f fs gs, xs = f::fs → ys ≠ f::gs) (nx : xs ≠ []) (ny : ys ≠ []) :
    merge cap (common++xs) (common++ys) = some (common++[suffixUnion xs ys]) ∧
      (suffixUnion xs ys).2.length ≤ cap := by
  constructor
  · rw [merge_shared]
    cases xs with
    | nil => contradiction
    | cons f fs =>
      cases ys with
      | nil => contradiction
      | cons g gs =>
        have ne : f ≠ g := fun eq => diff _ _ gs rfl (by rw [eq])
        simp only [merge,ne,ite_false,ite_eq_left fits,Option.map_some]
  · simpa only [suffixUnion,List.length_append,expand_length] using fits

theorem merge_order_matters (cap : Nat) (common : Body) (f g : Factor)
    (different : f ≠ g) (oneF : f.2.length = 1) (oneG : g.2.length = 1)
    (fits : 2 ≤ cap) (large : cap < 2 * alternativeCount common) :
    merge cap (f::common) (g::common) = none ∧
      merge cap (common++[f]) (common++[g]) = some (common++[suffixUnion [f] [g]]) := by
  constructor
  · have over : ¬ alternativeCount (f::common) + alternativeCount (g::common) ≤ cap := by
      simpa [alternativeCount,oneF,oneG,two_mul] using (Nat.not_le_of_lt large)
    rw [merge,ite_eq_right different,ite_eq_right over]
  · rw [merge_shared]
    have enough : alternativeCount [f] + alternativeCount [g] ≤ cap := by
      simpa [alternativeCount,oneF,oneG] using fits
    simp only [merge,different,ite_false,ite_eq_left enough,Option.map_some]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.expand_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.merge_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.merge_valid
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.merge_shared_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.merge_order_matters
