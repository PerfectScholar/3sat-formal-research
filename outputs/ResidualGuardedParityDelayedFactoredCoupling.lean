import ResidualGuardedParityDelayedFactoredMerge
import ResidualGuardedParityDelayedAffineLower

/-! Parity copies constrain how independent factors can vary. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling

open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffinePivotDefect (F₂)
open AffineProjectionBlowup (Word)
open AffineUnionProjection (Flat)
open Cslib.Logic.PL

private theorem apart_of_ne {fs : Body} (well : Valid fs) {f g : Factor}
    (hf : f ∈ fs) (hg : g ∈ fs) (different : f ≠ g) : Apart f g := by
  induction fs with
  | nil => simp at hf
  | cons h fs ih =>
    obtain ⟨_,apart,rest⟩ := valid_cons.mp well
    rcases List.mem_cons.mp hf with rfl | hfTail
    · exact apart g ((List.mem_cons.mp hg).resolve_left different.symm)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact fun _ hv hw => apart f hfTail hw hv
      · exact ih rest hfTail hg

theorem replace_factor {fs : Body} (well : Valid fs) {f : Factor} (hf : f ∈ fs)
    {a b : Assignment} (localSat : Local f a) (wholeSat : Holds fs b) :
    Holds fs (mix f.1 a b) := by
  intro g hg
  by_cases same : f = g
  · subst g
    exact (local_congr (well.1 f hf) (fun v hv => by simp [mix,hv])).mp localSat
  · have apart := apart_of_ne well hg hf (Ne.symm same)
    exact (local_congr (well.1 g hg) (fun v hv => by simp [mix,apart hv])).mp (wholeSat g hg)

def Links (origins : List Nat) (R : Assignment → Prop) : Prop :=
  (∀ v ∈ origins, ∃ c, c ≠ v ∧ ∀ a, R a → a c = a v) ∧
  (∀ v ∈ origins, ∀ w ∈ origins, ∃ c, ∀ a, R a → a c = a v + a w)

private theorem must_cover {fs : Body} (well : Valid fs) {R : Assignment → Prop}
    (legal : ∀ a, Holds fs a → R a) {a : Assignment} (ha : Holds fs a) {v c : Nat}
    (different : c ≠ v) (copies : ∀ a, R a → a c = a v) : v ∈ support fs := by
  by_contra missing
  let b := Function.update a v (!a v)
  have hb : Holds fs b := by
    intro f hf
    apply (local_congr (well.1 f hf) ?_).mp (ha f hf)
    intro u hu
    have distinct : u ≠ v := fun eq => missing (mem_support.mpr ⟨f,hf,eq ▸ hu⟩)
    exact (Function.update_of_ne distinct _ _).symm
  have orig := copies a (legal a ha)
  have changed := copies b (legal b hb)
  rw [show b c = a c from Function.update_of_ne different _ _,show b v = !a v from Function.update_self _ _ _,
    orig] at changed
  cases hv : a v <;> simp [hv] at changed

theorem one_varying_factor {origins : List Nat} {fs : Body} (well : Valid fs)
    {R : Assignment → Prop} (links : Links origins R) (legal : ∀ a, Holds fs a → R a)
    (ref : Assignment) (sat : Holds fs ref) :
    (∀ a, Holds fs a → ∀ v ∈ origins, a v = ref v) ∨
      ∃ f ∈ fs, ∀ a, Holds fs a → ∀ v ∈ origins, v ∉ f.1 → a v = ref v := by
  classical
  by_cases varies : ∃ a, Holds fs a ∧ ∃ u ∈ origins, a u ≠ ref u
  · obtain ⟨x,hx,u,hu,changeU⟩ := varies
    obtain ⟨c,different,copy⟩ := links.1 u hu
    obtain ⟨f,hf,inF⟩ := mem_support.mp (must_cover well legal sat different copy)
    refine .inr ⟨f,hf,?_⟩
    intro a ha v hv outside
    obtain ⟨q,checks⟩ := links.2 u hu v hv
    have origin := checks ref (legal ref sat)
    by_cases qIn : q ∈ f.1
    · have test := checks (mix f.1 ref a) (legal _ (replace_factor well hf (sat f hf) ha))
      simp only [mix,ite_eq_left qIn,ite_eq_left inF,ite_eq_right outside] at test
      rw [origin] at test
      exact (add_left_cancel test).symm
    · have test := checks (mix f.1 x ref) (legal _ (replace_factor well hf (hx f hf) sat))
      simp only [mix,ite_eq_right qIn,ite_eq_left inF,ite_eq_right outside] at test
      rw [origin] at test
      exact (changeU (add_right_cancel test).symm).elim
  · exact .inl (fun a ha v hv => not_not.mp (fun neq => varies ⟨a,ha,v,hv,neq⟩))

private def fixed (origins skip : List Nat) (ref : Assignment) : Equations :=
  (origins.filter (fun v => !skip.contains v)).map (fun v => pin (v,ref v))

private theorem fixed_exact (origins skip : List Nat) (ref a : Assignment) :
    (fixed origins skip ref).Holds a ↔ ∀ v ∈ origins, v ∉ skip → a v = ref v := by
  simp only [fixed,AffineSystem.Holds,List.forall_mem_map,List.mem_filter,Bool.not_eq_true',
    AffineClauseLearning.pin,AffineEquation.Holds,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  constructor
  · exact fun all v hv outside => all v ⟨hv,Bool.eq_false_iff.mpr
      (fun inside => outside (List.contains_iff_mem.mp inside))⟩
  · exact fun all v h => all v h.1
      (fun inside => (Bool.eq_false_iff.mp h.2) (List.contains_iff_mem.mpr inside))

def chart {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂) (x : Word n) : Assignment :=
  fun v => decide (coordinate v x = 1)

structure Chart (n : Nat) where
  coordinate : Nat → Word n →ₗ[F₂] F₂
  origins : List Nat
  target : Assignment → Prop
  links : Links origins target
  distinct : ∀ x y, (∀ v ∈ origins, chart coordinate x v = chart coordinate y v) → x = y
  sound : ∀ x a, target a → (∀ v ∈ origins, a v = chart coordinate x v) → AffineLower.GoodPairs x
  complete : ∀ x, AffineLower.GoodPairs x → target (chart coordinate x)

private theorem cap_for_body {n cap : Nat} (C : Chart n) (fs : Body) (well : Valid fs)
    (bounded : ∀ f ∈ fs, f.2.length ≤ cap)
    (legal : ∀ a, Holds fs a → C.target a) :
    ∃ ps : List (Flat (Word n)), ps.length ≤ max 1 cap ∧
      (∀ x, Holds fs (chart C.coordinate x) → AffineUnionProjection.Covers ps x) ∧
      (∀ x, AffineUnionProjection.Covers ps x → AffineLower.GoodPairs x) := by
  classical
  by_cases live : ∃ x, Holds fs (chart C.coordinate x)
  · obtain ⟨x₀,has⟩ := live
    let ref := chart C.coordinate x₀
    rcases one_varying_factor well C.links legal ref has with still | ⟨f,hf,frozen⟩
    · let single : Flat (Word n) := ⟨x₀,⊥⟩
      have hit (x : Word n) : single.Has x ↔ x = x₀ := by
        change x - x₀ ∈ (⊥ : Submodule F₂ (Word n)) ↔ _
        rw [Submodule.mem_bot,sub_eq_zero]
      refine ⟨[single],le_max_left ..,?_,?_⟩
      · intro x hx
        exact ⟨single,List.mem_cons_self,(hit x).mpr (C.distinct x x₀ (still _ hx))⟩
      · rintro x ⟨point,hp,hx⟩
        obtain rfl := List.mem_singleton.mp hp
        have eq := (hit x).mp hx
        exact eq.symm ▸ C.sound x₀ ref (legal _ has) (fun _ _ => rfl)
    · let lock := fixed C.origins f.1 ref
      let boards := f.2.map (· ++ lock)
      let ps := boards.filterMap (AffineLower.asFlatBy C.coordinate)
      have hits (x : Word n) : AffineUnionProjection.Covers ps x ↔ Local f (chart C.coordinate x) ∧
          ∀ v ∈ C.origins, v ∉ f.1 → chart C.coordinate x v = ref v := by
        let a := chart C.coordinate x
        have append (F : Equations) : (F++lock).Holds a ↔ F.Holds a ∧ lock.Holds a := by
          simp only [AffineSystem.Holds,List.mem_append]
          exact ⟨fun h => ⟨fun e he => h e (.inl he),fun e he => h e (.inr he)⟩,
            fun ⟨hF,hL⟩ e he => he.elim (hF e) (hL e)⟩
        have flatExact (F : Equations) :
            (∃ p, AffineLower.asFlatBy C.coordinate F = some p ∧ p.Has x) ↔ F.Holds a :=
          AffineLower.asFlatBy_exact C.coordinate F x a (fun v => (AffineLower.bit_decode _).symm)
        constructor
        · rintro ⟨q,hq,sat⟩
          obtain ⟨G,hG,hFlat⟩ := List.mem_filterMap.mp hq
          obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
          obtain ⟨one,last⟩ := (append F).mp ((flatExact _).mp ⟨q,hFlat,sat⟩)
          exact ⟨⟨F,hF,one⟩,(fixed_exact _ _ _ _).mp last⟩
        · rintro ⟨⟨F,hF,one⟩,last⟩
          have sat := (append F).mpr ⟨one,(fixed_exact _ _ _ _).mpr last⟩
          obtain ⟨q,hq,atQ⟩ := (flatExact _).mpr sat
          exact ⟨q,List.mem_filterMap.mpr ⟨_,List.mem_map_of_mem hF,hq⟩,atQ⟩
      refine ⟨ps,(List.length_filterMap_le _ _).trans ((List.length_map ..).le.trans
        ((bounded f hf).trans (le_max_right ..))),?_,?_⟩
      · intro x hx
        exact (hits x).mpr ⟨hx f hf,frozen _ hx⟩
      · intro x hx
        obtain ⟨one,last⟩ := (hits x).mp hx
        let a := mix f.1 (chart C.coordinate x) ref
        have sat : Holds fs a := replace_factor well hf one has
        apply C.sound x a (legal _ sat)
        intro v hv
        by_cases selected : v ∈ f.1
        · simp [a,mix,selected]
        · simp [a,mix,selected,last v hv selected]
  · exact ⟨[],Nat.zero_le _,fun x h => (live ⟨x,h⟩).elim,by simp [AffineUnionProjection.Covers]⟩

theorem frontier_weighted_lower {n : Nat} (C : Chart n) (fs : List Body)
    (cap : Body → Nat)
    (well : ∀ body ∈ fs, Valid body)
    (bound : ∀ body ∈ fs, ∀ f ∈ body, f.2.length ≤ cap body)
    (exactOn : ∀ a, (∃ body ∈ fs, Holds body a) ↔ C.target a) :
    3^n ≤ (fs.map (fun b => max 1 (cap b))).sum * 2^n := by
  classical
  have piece (body : Body) (member : body ∈ fs) := cap_for_body C body (well body member)
    (bound body member) (fun a sat => (exactOn a).mp ⟨body,member,sat⟩)
  let pieces (body : Body) : List (Flat (Word n)) :=
    if h : body ∈ fs then (piece body h).choose else []
  let all := fs.flatMap pieces
  have spec (body : Body) (h : body ∈ fs) :
      (pieces body).length ≤ max 1 (cap body) ∧
      (∀ x, Holds body (chart C.coordinate x) → AffineUnionProjection.Covers (pieces body) x) ∧
      (∀ x, AffineUnionProjection.Covers (pieces body) x → AffineLower.GoodPairs x) := by
    simpa only [pieces,dite_eq_left h] using (piece body h).choose_spec
  have total (xs : List Body) (part : xs ⊆ fs) :
      (xs.flatMap pieces).length ≤ (xs.map (fun b => max 1 (cap b))).sum := by
    induction xs with
    | nil => simp
    | cons body rest ih =>
      have head := (spec body (part List.mem_cons_self)).1
      have tail := ih (fun z hz => part (List.mem_cons_of_mem _ hz))
      simpa only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons] using Nat.add_le_add head tail
  have fits (x : Word n) : AffineUnionProjection.Covers all x ↔ AffineLower.AtCut x := by
    rw [AffineLower.cut_exact]
    constructor
    · rintro ⟨p,hp,sat⟩
      obtain ⟨body,member,atBody⟩ := List.mem_flatMap.mp hp
      exact (spec body member).2.2 x ⟨p,atBody,sat⟩
    · intro yes
      obtain ⟨body,member,holds⟩ := (exactOn (chart C.coordinate x)).mpr (C.complete x yes)
      obtain ⟨p,hp,sat⟩ := (spec body member).2.1 x holds
      exact ⟨p,List.mem_flatMap.mpr ⟨body,member,hp⟩,sat⟩
  exact (AffineLower.cover_lower all fits).trans (Nat.mul_le_mul_right _ (total fs (fun _ h => h)))

theorem frontier_lower {n cap : Nat} (C : Chart n) (fs : List Body)
    (well : ∀ body ∈ fs, Valid body)
    (bound : ∀ body ∈ fs, ∀ f ∈ body, f.2.length ≤ cap)
    (exactOn : ∀ a, (∃ body ∈ fs, Holds body a) ↔ C.target a) :
    3^n ≤ fs.length * max 1 cap * 2^n := by
  have count (xs : List Body) : (xs.map (fun _ => max 1 cap)).sum = xs.length * max 1 cap := by
    simp
  simpa only [count] using frontier_weighted_lower C fs (fun _ => cap) well bound exactOn

def storedChoices (body : Body) : Nat := (body.map (fun f => f.2.length)).sum

private theorem alternative_le_stored {body : Body} {f : Factor} (present : f ∈ body) :
    f.2.length ≤ storedChoices body := by
  induction body with
  | nil => simp at present
  | cons g tail ih =>
    change f.2.length ≤ g.2.length + storedChoices tail
    rcases List.mem_cons.mp present with rfl | present
    · omega
    · have := ih present
      omega

theorem frontier_storage_lower {n : Nat} (C : Chart n) (fs : List Body)
    (well : ∀ body ∈ fs, Valid body)
    (exactOn : ∀ a, (∃ body ∈ fs, Holds body a) ↔ C.target a) :
    3^n ≤ (fs.map (fun b => 1+storedChoices b)).sum * 2^n := by
  have clamp (b : Body) : max 1 (1+storedChoices b) = 1+storedChoices b :=
    max_eq_right (Nat.le_add_right ..)
  simpa only [clamp] using frontier_weighted_lower C fs (fun b => 1+storedChoices b) well
    (fun body _ f use => (alternative_le_stored use).trans (Nat.le_add_left ..)) exactOn

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.one_varying_factor
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.frontier_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.frontier_storage_lower
