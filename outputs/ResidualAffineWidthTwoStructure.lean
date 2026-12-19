import ResidualAffineWidthTwo
import ResidualAffineHornBarrier

/-! For an affine relation, majority closure precisely characterizes the signed Horn projection boundary. -/
namespace CanonicalResidual.PhaseJoin.AffineWidthTwo

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open Cofactor.AffineHorn (linkRows linkRows_exact linkOrientation hornProjection_closed MeetClosed)
open BoundaryStates (MajorityClosed majority)
open PolarityChange (assignment)
open SignedPropagationSubstitution (signedValue)

def asCNF (F : Equations) : CNF Nat := F.flatMap fun e => linkRows e.vars e.rhs

theorem asCNF_exact {F : Equations} (small : Narrow F) (a : Assignment) : (asCNF F).eval a = true ↔ F.Holds a := by
  simp only [asCNF,CNF.eval_eq_true_iff,List.forall_mem_flatMap,AffineSystem.Holds]
  exact forall_congr' fun e => forall_congr' fun he => by
    simpa only [CNF.eval_eq_true_iff,AffineEquation.Holds] using linkRows_exact e.vars (small e he) e.rhs a

private theorem row_width {vs : List Nat} {rhs : Bool} {r : Clause Nat} (hit : r ∈ linkRows vs rhs) : r.length ≤ 2 := by
  rcases vs with _ | ⟨v,_ | ⟨u,_ | ⟨w,rest⟩⟩⟩
  · cases rhs <;> simp [linkRows] at hit
    subst r
    exact Nat.zero_le _
  · have h : r = [(v,rhs)] := by simpa [linkRows] using hit
    rw [h]
    exact Nat.le_succ _
  · have h : r = [(v,false),(u,!rhs)] ∨ r = [(v,true),(u,rhs)] := by simpa [linkRows] using hit
    rcases h with rfl | rfl <;> exact le_rfl
  · simp [linkRows] at hit

theorem asCNF_width (F : Equations) : ∀ r ∈ asCNF F, r.length ≤ 2 := by
  intro r present
  obtain ⟨e,_,hr⟩ := List.mem_flatMap.mp present
  exact row_width (vs := e.vars) (rhs := e.rhs) hr

private theorem xor_eq_right (x y rhs : Bool) : x + y = rhs ↔ y = x + rhs := by
  cases x <;> cases y <;> cases rhs <;> decide

private theorem majority_add (x y z m : Bool) :
    majority (x+m) (y+m) (z+m) = majority x y z + m := by
  cases x <;> cases y <;> cases z <;> cases m <;> rfl

private theorem row_majority {e : Eqn} (width : e.vars.length ≤ 2) : MajorityClosed e.Holds := by
  intro a b c ha hb hc
  obtain ⟨vs,rhs⟩ := e
  rcases vs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · exact ha
  · simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at ha hb ⊢
    exact BoundaryStates.majorityFirstSecond (a x) (b x) (c x) rhs ha hb
  · simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at ha hb hc ⊢
    rw [xor_eq_right] at ha hb hc ⊢
    rw [ha,hb,hc]
    exact majority_add _ _ _ _
  · simp at width

theorem majorityClosed_narrow {F : Equations} (small : Narrow F) : MajorityClosed F.Holds := by
  intro a b c ha hb hc e he
  exact row_majority (small e he) a b c (ha e he) (hb e he) (hc e he)

theorem replace_complete (F : Equations) : (replace F).isSome = true ↔ ∃ G, Narrow G ∧ Equivalent F G := by
  constructor
  · cases hit : replace F with
    | none => simp
    | some G =>
      intro _
      obtain ⟨rfl,equiv⟩ := (replace_spec F G).mp hit
      exact ⟨_,consequences_narrow F,equiv⟩
  · rintro ⟨G,width,equiv⟩
    have closed : MajorityClosed F.Holds := fun a b c ha hb hc =>
      (equiv _).mpr (majorityClosed_narrow width a b c ((equiv a).mp ha) ((equiv b).mp hb) ((equiv c).mp hc))
    simp [(replace_spec F _).mpr ⟨rfl,reconstruct_of_majority closed⟩]

private theorem flip_mix (m a b c : Assignment) :
    assignment m (fun v => a v + b v + c v) = fun v => assignment m a v + assignment m b v + assignment m c v := by
  funext v
  unfold assignment
  dsimp only
  cases m v <;> cases a v <;> cases b v <;> cases c v <;> rfl

private theorem flip_majority (m a b c : Assignment) :
    assignment m (fun v => majority (a v) (b v) (c v)) =
      fun v => majority (assignment m a v) (assignment m b v) (assignment m c v) := by
  funext v
  unfold assignment
  dsimp only
  cases m v <;> cases a v <;> cases b v <;> cases c v <;> rfl

private theorem majority_mix (a b c : Bool) : majority a b c = (a && b) + (a && c) + (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem majority_of_orientedMeet {F : Equations} {m : Assignment}
    (closed : MeetClosed (fun a => F.Holds (assignment m a))) : MajorityClosed F.Holds := by
  have stable : MajorityClosed (fun a => F.Holds (assignment m a)) := by
    intro a b c ha hb hc
    simp only [majority_mix]
    rw [flip_mix]
    exact mix3 (closed a b ha hb) (closed a c ha hc) (closed b c hb hc)
  intro a b c ha hb hc
  have applyTwice (d : Assignment) : assignment m (assignment m d) = d := PolarityChange.assignment_inverse m d
  have h := stable (assignment m a) (assignment m b) (assignment m c)
    (by simpa only [applyTwice] using ha) (by simpa only [applyTwice] using hb) (by simpa only [applyTwice] using hc)
  change F.Holds (assignment m (fun v => majority (assignment m a v) (assignment m b v) (assignment m c v))) at h
  simpa only [flip_majority,applyTwice] using h

private theorem row_oriented {e : Eqn} (width : e.vars.length ≤ 2) (m : Assignment) (model : e.Holds m) :
    (PolarityChange.formula m (linkRows e.vars e.rhs)).IsHorn := by
  obtain ⟨vs,rhs⟩ := e
  rcases vs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · cases rhs <;> simp [linkRows,CNF.IsHorn,Clause.IsHorn,PolarityChange.formula,PolarityChange.row]
  · cases rhs <;> cases hm : m x <;> simp [linkRows,CNF.IsHorn,Clause.IsHorn,PolarityChange.formula,
      PolarityChange.row,PolarityChange.lit,signedValue,hm]
  · apply (linkOrientation m x y rhs).mpr
    simpa [AffineEquation.Holds] using model
  · simp at width

theorem oriented_narrow {F : Equations} (width : Narrow F) {m : Assignment} (model : F.Holds m) :
    (PolarityChange.formula m (asCNF F)).IsHorn := by
  intro r hr
  obtain ⟨r₀,seen,rfl⟩ := List.mem_map.mp hr
  obtain ⟨e,he,hrow⟩ := List.mem_flatMap.mp seen
  exact row_oriented (width e he) m (model e he) _ (List.mem_map_of_mem hrow)

theorem replace_iff_Horn_projection (F : Equations) : (replace F).isSome = true ↔
    ∃ (m : Assignment) (f : CNF Nat) (aux : List Nat), f.IsHorn ∧
      ∀ a, Cofactor.project f.eval aux a = true ↔ F.Holds (assignment m a) := by
  constructor
  · intro ready
    obtain ⟨G,width,equiv⟩ := (replace_complete F).mp ready
    by_cases sat : XORSAT.Satisfiable F
    · obtain ⟨m,model⟩ := sat
      use m, PolarityChange.formula m (asCNF G), []
      refine ⟨oriented_narrow width ((equiv _).mp model),fun a => ?_⟩
      change (PolarityChange.formula m (asCNF G)).eval a = true ↔ _
      rw [PolarityChange.formula_eval,asCNF_exact width,← equiv]
    · refine ⟨fun _ => false,[[]],[],by simp [CNF.IsHorn,Clause.IsHorn],fun a => ?_⟩
      change false = true ↔ F.Holds (assignment (fun _ => false) a)
      exact ⟨fun no => Bool.noConfusion no,fun yes => (sat ⟨_,yes⟩).elim⟩
  · rintro ⟨m,f,aux,horn,represents⟩
    have closed : MeetClosed (fun a => F.Holds (assignment m a)) := fun a b ha hb =>
      (represents _).mp ((hornProjection_closed horn aux) a b ((represents _).mpr ha) ((represents _).mpr hb))
    have equiv := reconstruct_of_majority (majority_of_orientedMeet closed)
    simp [(replace_spec F _).mpr ⟨rfl,equiv⟩]

end CanonicalResidual.PhaseJoin.AffineWidthTwo

#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.replace_complete
#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.replace_iff_Horn_projection
