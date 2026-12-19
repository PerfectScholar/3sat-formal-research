import ResidualFourChoiceThinTorsoProjection

/-! Run bulk binary projection until it creates no new two-choice block. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

def wideSet {n : Nat} (edges : Edges n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ∉ inner (menus edges))

theorem wideSet_mem {n : Nat} (edges : Edges n) (i : Fin n) :
    i ∈ wideSet edges ↔ i ∉ inner (menus edges) := by simp [wideSet]

def remaining {n : Nat} (edges : Edges n) : Nat := (wideSet edges).card

theorem remaining_le {n : Nat} (edges : Edges n) : remaining edges ≤ n := by
  simpa [remaining] using Finset.card_le_card (Finset.subset_univ (wideSet edges))

theorem projected_diagonal {n : Nat} (edges : Edges n) (i : Fin n) (a : Choice) :
    projected edges i i a a = true ↔ validChoice edges i a := by
  by_cases near : i ∈ inner (menus edges)
  · simpa [near] using (projected_cell edges i i a a)
  · have meaning := projected_menu_visible near a
    simpa only [menu,List.mem_filter,mem_choices,true_and,validChoice,ite_eq_right near] using meaning

theorem projected_one_choice {n : Nat} {edges : Edges n} {i : Fin n}
    (near : i ∈ inner (menus edges)) : menu (projected edges) i = [(false,false)] := by
  unfold menu
  have same (a : Choice) :
      projected edges i i a a = (a == (false,false)) := by
    apply Bool.eq_iff_iff.mpr
    rw [projected_diagonal]
    simp [validChoice,near]
  simp only [same]
  decide +kernel

theorem projected_touches_inner {n : Nat} {edges : Edges n} {i j : Fin n}
    {a b : Choice} (near : i ∈ inner (menus edges) ∨ j ∈ inner (menus edges)) :
    projected edges i j a b = true ↔
      projected edges i i a a = true ∧ projected edges j j b b = true := by
  simp only [projected_cell edges i j a b,projected_diagonal,near,true_or,and_true]

theorem projected_supports {n : Nat} {edges : Edges n} {i j : Fin n} {a b : Choice}
    (valid : projected edges i j a b = true) :
    projected edges i i a a = true ∧ projected edges j j b b = true := by
  obtain ⟨l,r,_⟩ := (projected_cell ..).mp valid
  exact ⟨(projected_diagonal ..).mpr l,(projected_diagonal ..).mpr r⟩

private theorem menu_get {n : Nat} (edges : Edges n) (i : Fin n) :
    (menus edges).get i = menu edges i := by
  change (Vector.ofFn (menu edges))[i.val]'i.isLt = _
  rw [Vector.getElem_ofFn]

theorem projected_wide_subset {n : Nat} (edges : Edges n) :
    wideSet (projected edges) ⊆ wideSet edges := by
  intro i wide
  apply (wideSet_mem ..).mpr
  intro near
  have projectedNear : i ∈ inner (menus (projected edges)) := (inner_exact ..).mpr (by
    rw [menu_get,projected_one_choice near]
    decide)
  exact (wideSet_mem ..).mp wide projectedNear

theorem projected_remaining_le {n : Nat} (edges : Edges n) :
    remaining (projected edges) ≤ remaining edges :=
  Finset.card_le_card (projected_wide_subset edges)


theorem ready_after_projection {n : Nat} (edges : Edges n)
    (same : wideSet (projected edges) = wideSet edges) :
    (prepare (projected edges)).1 = true ∧ projected (projected edges) = projected edges := by
  let q := projected edges
  let ds := menus q
  let v : Nat → Bool := fun _ => false
  have sameInner (i : Fin n) : i ∈ inner ds ↔ i ∈ inner (menus edges) := by
    have out : i ∉ inner ds ↔ i ∉ inner (menus edges) := by
      rw [← wideSet_mem q,← wideSet_mem edges,same]
    simpa only [not_not] using not_congr out
  have sameChoice (i : Fin n) (hi : i ∈ inner ds) :
      ds.get i = [(false,false)] := by
    rw [show ds.get i = menu q i from menu_get _ _]
    exact projected_one_choice ((sameInner i).mp hi)
  have dummy (i : Fin n) (hi : i ∈ inner ds) (b : Bool) :
      choiceAt ds i b = (false,false) := by cases b <;> simp [choiceAt,sameChoice i hi]
  have dummyAllowed (i : Fin n) (hi : i ∈ inner ds) : q i i (false,false) (false,false) = true :=
    (menu_contains q i _).mp (by rw [sameChoice i hi]; simp)
  have fitsFrame : (frame q ds).eval v = true := by
    apply (frame_eval q ds v).mpr
    intro i hi j hj
    rw [dummy i hi,dummy j hj]
    exact (projected_touches_inner (Or.inl ((sameInner i).mp hi))).mpr
      ⟨dummyAllowed i hi,dummyAllowed j hj⟩
  have pins (i : Fin n) (a : Choice) (ha : q i i a a = true) :
      fits v (packet q ds i a) := by
    apply (packet_fits q ds i a v).mpr
    intro j hj
    rw [permits,dummy j hj,Bool.and_eq_true]
    exact ⟨(projected_touches_inner (Or.inr ((sameInner j).mp hj))).mpr ⟨ha,dummyAllowed j hj⟩,
      (projected_touches_inner (Or.inl ((sameInner j).mp hj))).mpr ⟨dummyAllowed j hj,ha⟩⟩
  have valid (i : Fin n) (a : Choice) : validChoice q i a ↔ q i i a a = true := by
    change (if i ∈ inner ds then a = (false,false) else q i i a a = true ∧
      ProjectedPins.Shared.check (build (base q)) (packet q ds i a) = true) ↔ q i i a a = true
    by_cases hi : i ∈ inner ds
    · have diag : q i i a a = true ↔ a = (false,false) := by
        rw [projected_diagonal]
        simp [validChoice,(sameInner i).mp hi]
      simpa only [ite_eq_left hi] using diag.symm
    · rw [ite_eq_right hi]
      exact ⟨And.left,fun yes => ⟨yes,(fits_frame q ds _).mpr ⟨v,fitsFrame,pins i a yes⟩⟩⟩
  have joined (i j : Fin n) (a b : Choice) (ha : q i i a a = true) (hb : q j j b b = true) :
      cross (build (base q)) (packet q ds i a) (packet q ds j b) = true := by
    have pair : fits v (packet q ds i a ++ packet q ds j b) := by
      intro l used
      exact (List.mem_append.mp used).elim (pins i a ha l) (pins j b hb l)
    exact ((check_components ..).mp ((fits_frame q ds _).mpr ⟨v,fitsFrame,pair⟩)).2.2
  have ready : (prepare q).1 = true := (fits_frame q ds []).mpr ⟨v,fitsFrame,by simp [fits]⟩
  refine ⟨ready,?_⟩
  funext i j a b
  apply Bool.eq_iff_iff.mpr
  rw [projected_cell,valid,valid]
  constructor
  · rintro ⟨ha,hb,h⟩
    rcases h with near | linked
    · exact (projected_touches_inner (near.elim (fun hi => Or.inl ((sameInner i).mp hi))
        (fun hj => Or.inr ((sameInner j).mp hj)))).mpr ⟨ha,hb⟩
    · exact linked.1
  · intro yes
    obtain ⟨ha,hb⟩ := projected_supports yes
    exact ⟨ha,hb,Or.inr ⟨yes,joined i j a b ha hb⟩⟩

theorem ready_after_non_decrease {n : Nat} (edges : Edges n)
    (stop : ¬ remaining (projected edges) < remaining edges) :
    (prepare (projected edges)).1 = true ∧ projected (projected edges) = projected edges :=
  ready_after_projection edges (Finset.eq_of_subset_of_card_le
    (projected_wide_subset edges) (Nat.le_of_not_gt stop))

def closeFuel {n : Nat} : Nat → Edges n → Option (Edges n)
  | 0, edges => some edges
  | k+1, edges =>
    let setup := prepare edges
    if setup.1 then
      let matrix := setup.2 ()
      let after := lookup matrix
      if remaining after < remaining edges then closeFuel k after else some after
    else none

theorem closeFuel_succ {n : Nat} (k : Nat) (edges : Edges n) :
    closeFuel (k+1) edges = if (prepare edges).1 then
      if remaining (projected edges) < remaining edges then closeFuel k (projected edges)
      else some (projected edges)
    else none := rfl

def saturate {n : Nat} (edges : Edges n) : Option (Edges n) :=
  closeFuel (remaining edges + 1) edges

theorem closeFuel_none {n : Nat} {edges : Edges n} {k : Nat}
    (off : closeFuel k edges = none) : ¬ ∃ w, original edges w := by
  induction k generalizing edges with
  | zero => simp [closeFuel] at off
  | succ k ih =>
      rw [closeFuel_succ] at off
      cases good : (prepare edges).1 with
      | false => exact frame_rejects good
      | true =>
          by_cases next : remaining (projected edges) < remaining edges
          · have later := ih (edges := projected edges) (by simpa [good,next] using off)
            exact later ∘ (projected_sat good).mpr
          · simp [good,next] at off

def Preserves {n : Nat} (before after : Edges n) : Prop :=
  ∀ w : Fin n → Choice,
    (∃ a, original after a ∧ ∀ i ∈ wideSet after, a i = w i) ↔
      (∃ a, original before a ∧ ∀ i ∈ wideSet after, a i = w i)

private theorem projection_preserves {n : Nat} {edges : Edges n}
    (live : (prepare edges).1 = true) : Preserves edges (projected edges) := by
  intro w
  constructor
  · rintro ⟨a,model,agrees⟩
    obtain ⟨_,u,valid,same⟩ := (projected_models live).mp model
    exact ⟨u,valid,fun i hi => (same i ((wideSet_mem ..).mp ((projected_wide_subset edges) hi))).trans (agrees i hi)⟩
  · rintro ⟨a,model,agrees⟩
    refine ⟨shadow (menus edges) a,(projected_models live).mpr ⟨?_,a,model,?_⟩,?_⟩
    · intro i hi
      simp [shadow,hi]
    · intro i hi
      simp [shadow,hi]
    · intro i hi
      simpa [shadow,(wideSet_mem ..).mp ((projected_wide_subset edges) hi)] using agrees i hi

private theorem preserves_trans {n : Nat} {a b c : Edges n}
    (old : Preserves a b) (next : Preserves b c) (sub : wideSet c ⊆ wideSet b) : Preserves a c := by
  intro w
  constructor
  · intro available
    obtain ⟨m,valid,agrees⟩ := (next w).mp available
    obtain ⟨u,model,same⟩ := (old m).mp ⟨m,valid,fun _ _ => rfl⟩
    exact ⟨u,model,fun i hi => (same i (sub hi)).trans (agrees i hi)⟩
  · rintro ⟨m,valid,agrees⟩
    obtain ⟨u,model,same⟩ := (old m).mpr ⟨m,valid,fun _ _ => rfl⟩
    exact (next w).mpr ⟨u,model,fun i hi => (same i (sub hi)).trans (agrees i hi)⟩

theorem closeFuel_preserves {n : Nat} {edges out : Edges n} {k : Nat}
    (done : closeFuel k edges = some out) : wideSet out ⊆ wideSet edges ∧ Preserves edges out := by
  induction k generalizing edges out with
  | zero =>
      have eq : edges = out := by simpa [closeFuel] using done
      subst out
      exact ⟨fun _ h => h,fun _ => Iff.rfl⟩
  | succ k ih =>
      rw [closeFuel_succ] at done
      cases good : (prepare edges).1 with
      | false => simp [good] at done
      | true =>
          by_cases next : remaining (projected edges) < remaining edges
          · obtain ⟨sub,preserves⟩ := ih (show closeFuel k (projected edges) = some out from by
              simpa [good,next] using done)
            exact ⟨fun _ h => projected_wide_subset edges (sub h),
              preserves_trans (projection_preserves good) preserves sub⟩
          · have eq : projected edges = out := by simpa [good,next] using done
            subst out
            exact ⟨projected_wide_subset edges,projection_preserves good⟩

theorem closeFuel_fixed {n : Nat} {edges out : Edges n} {k : Nat}
    (budget : remaining edges < k) (done : closeFuel k edges = some out) :
    (prepare out).1 = true ∧ projected out = out := by
  induction k generalizing edges out with
  | zero => omega
  | succ k ih =>
      rw [closeFuel_succ] at done
      cases good : (prepare edges).1 with
      | false => simp [good] at done
      | true =>
          by_cases next : remaining (projected edges) < remaining edges
          · exact ih (edges := projected edges) (by omega) (by simpa [good,next] using done)
          · have eq : projected edges = out := by simpa [good,next] using done
            subst out
            exact ready_after_non_decrease edges next

theorem saturate_fixed {n : Nat} {edges out : Edges n}
    (done : saturate edges = some out) : (prepare out).1 = true ∧ projected out = out :=
  closeFuel_fixed (Nat.lt_succ_self _) done

theorem saturate_models {n : Nat} {edges out : Edges n}
    (done : saturate edges = some out) : Preserves edges out :=
  (closeFuel_preserves done).2

private theorem preserves_sat {n : Nat} {edges out : Edges n} (exact : Preserves edges out) :
    (∃ a, original out a) ↔ ∃ a, original edges a := by
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨u,model,_⟩ := (exact a).mp ⟨a,valid,fun _ _ => rfl⟩
    exact ⟨u,model⟩
  · rintro ⟨a,valid⟩
    obtain ⟨u,model,_⟩ := (exact a).mpr ⟨a,valid,fun _ _ => rfl⟩
    exact ⟨u,model⟩

theorem ready_no_wide_sat {n : Nat} {edges : Edges n}
    (live : (prepare edges).1 = true) (zero : remaining edges = 0) : ∃ w, original edges w := by
  have empty : wideSet edges = ∅ := Finset.card_eq_zero.mp zero
  have near (i : Fin n) : i ∈ inner (menus edges) := by
    by_contra away
    have used : i ∈ wideSet edges := (wideSet_mem ..).mpr away
    simp only [empty,Finset.notMem_empty] at used
  apply (projected_sat live).mp
  refine ⟨fun _ => (false,false),fun i j => (projected_cell ..).mpr ⟨?_,?_,Or.inl (Or.inl (near i))⟩⟩
  · simp [validChoice,near i]
  · simp [validChoice,near j]

def solveSaturated {n : Nat} (edges : Edges n) : Option Bool :=
  match saturate edges with
  | none => some false
  | some out => if remaining out = 0 then some true else solveRecoded out

theorem solveSaturated_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveSaturated edges = some b) : b = true ↔ ∃ w, original edges w := by
  cases step : saturate edges with
  | none =>
      have eq : false = b := by simpa [solveSaturated,step] using answer
      exact iff_of_false (eq ▸ Bool.false_ne_true) (closeFuel_none step)
  | some out =>
      have exactSat := preserves_sat (saturate_models step)
      by_cases done : remaining out = 0
      · have eq : true = b := by simpa [solveSaturated,step,done] using answer
        have model := exactSat.mp (ready_no_wide_sat (saturate_fixed step).1 done)
        exact ⟨fun _ => model,fun _ => eq.symm⟩
      · exact (solveRecoded_exact (show solveRecoded out = some b from
          by simpa [solveSaturated,step,done] using answer)).trans exactSat

def solveCascade {n : Nat} (edges : Edges n) : Option Bool :=
  let reduced := Transport.quotient edges (Transport.discover edges)
  (solveSaturated reduced).orElse (fun _ => solveAfterTransport edges)

theorem solveCascade_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveCascade edges = some b) : b = true ↔ ∃ w, original edges w := by
  let reduced := Transport.quotient edges (Transport.discover edges)
  cases h : solveSaturated reduced with
  | none =>
      exact solveAfterTransport_exact (by simpa [solveCascade,reduced,h] using answer)
  | some c =>
      have eq : c = b := by simpa [solveCascade,reduced,h] using answer
      exact (solveSaturated_exact (eq ▸ h)).trans (Transport.quotient_exact edges)

theorem solveCascade_split_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : solveCascade edges = some b) : b = true ↔ (splitWithEdges edges).Satisfiable :=
  (solveCascade_exact answer).trans (splitWithEdges_exact edges).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ThinTorso

