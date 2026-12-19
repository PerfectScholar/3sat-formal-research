import ResidualNAEQuadraticCliqueGaugeComponents

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge

open Iteration (Feasible evalInteger evalInteger_exact)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest
  (Edge Potential Labels Linked edgeBit linked_zero add_free_edge)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring
  (linkedCheck linkedCheck_exact)

set_option maxHeartbeats 2400000

def without (keys : List Edge) (e : Edge) : List Edge := keys.filter (· != e)

def detachable (keys : List Edge) (e : Edge) : Bool := !linkedCheck (without keys e) e

theorem detachable_exact (keys : List Edge) (e : Edge) :
    detachable keys e = true ↔ ¬ Linked (without keys e) e.1 e.2 := by
  rw [← linkedCheck_exact]
  unfold detachable
  cases linkedCheck (without keys e) e <;> decide

def IndependentlySettable (keys removed : List Edge) : Prop :=
  ∀ (a : Potential) (want : Labels), ∃ b : Potential,
    (∀ e ∈ keys, e ∈ removed → edgeBit b e = want e) ∧
    (∀ e ∈ keys, e ∉ removed → edgeBit b e = edgeBit a e)

theorem independent_iff_bridges {keys removed : List Edge} (sub : removed ⊆ keys) :
    IndependentlySettable keys removed ↔ ∀ e ∈ removed, detachable keys e = true := by
  constructor
  · intro free e used
    apply (detachable_exact keys e).mpr
    intro path
    let want : Labels := fun d => d == e
    obtain ⟨b,chosen,kept⟩ := free (fun _ => false) want
    have zero : ∀ d ∈ without keys e, edgeBit b d = false := by
      intro d hd
      obtain ⟨source,different⟩ := List.mem_filter.mp hd
      by_cases take : d ∈ removed
      · have h : (d == e) = false := Bool.eq_false_of_not_eq_true (fun hit => (bne_iff_ne.mp different) (beq_iff_eq.mp hit))
        simpa [want,h] using chosen d source take
      · simpa [edgeBit] using kept d source take
    have eq := linked_zero zero path
    have one : edgeBit b e = true := by simpa [want] using chosen e (sub used) used
    simp [edgeBit,eq] at one
  · intro every a want
    clear sub
    induction removed with
    | nil => exact ⟨a,by simp,by simp⟩
    | cons e es ih =>
      obtain ⟨base,fixed,same⟩ := ih (fun d hd => every d (List.mem_cons_of_mem _ hd))
      let target : Labels := fun d => if d = e then want e else edgeBit base d
      have before : ∀ d ∈ without keys e, edgeBit base d = target d := by
        intro d hd
        have ne := bne_iff_ne.mp (List.mem_filter.mp hd).2
        simp [target,ne]
      have cut := (detachable_exact keys e).mp (every e List.mem_cons_self)
      obtain ⟨b,wired⟩ := add_free_edge cut before
      have read (d : Edge) (hd : d ∈ keys) (different : d ≠ e) : edgeBit b d = edgeBit base d := by
        have found := wired d (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd,bne_iff_ne.mpr different⟩))
        simpa [target,different] using found
      refine ⟨b,?_,?_⟩
      · intro d hd take
        by_cases eq : d = e
        · subst d
          simpa [target] using wired e List.mem_cons_self
        · exact (read d hd eq).trans (fixed d hd ((List.mem_cons.mp take).resolve_left eq))
      · intro d hd skip
        have ne : d ≠ e := fun h => skip (List.mem_cons.mpr (.inl h))
        exact (read d hd ne).trans (same d hd (fun h => skip (List.mem_cons_of_mem _ h)))

abbrev Marked := List (Coupling × Bool)

def mark (es : List Coupling) : Marked :=
  let keys := es.map Prod.fst
  es.map (fun r => (r,detachable keys r.1))

def selected (tag : Bool) (rs : Marked) : List Coupling :=
  (rs.filter fun r => r.2 == tag).map Prod.fst

def removed (es : List Coupling) : List Coupling := selected true (mark es)

def remaining (es : List Coupling) : List Coupling := selected false (mark es)

theorem selected_eq (es : List Coupling) (tag : Bool) :
    selected tag (mark es) = es.filter (fun r => detachable (es.map Prod.fst) r.1 == tag) := by
  simp [selected,mark,List.filter_map,List.map_map,Function.comp_def]

theorem remaining_sublist (es : List Coupling) : (remaining es).Sublist es := by
  rw [remaining,selected_eq]
  exact List.filter_sublist

theorem remaining_canonical {es : List Coupling} (canonical : Fixed.Canonical es) :
    Fixed.Canonical (remaining es) :=
  ⟨canonical.1.sublist ((remaining_sublist es).map _),fun r hr => canonical.2 r ((remaining_sublist es).subset hr)⟩

theorem removed_membership {es : List Coupling} {r : Coupling} :
    r ∈ removed es ↔ r ∈ es ∧ detachable (es.map Prod.fst) r.1 = true := by
  rw [removed,selected_eq,List.mem_filter]
  simp

theorem remaining_membership {es : List Coupling} {r : Coupling} :
    r ∈ remaining es ↔ r ∈ es ∧ detachable (es.map Prod.fst) r.1 = false := by
  rw [remaining,selected_eq,List.mem_filter]
  exact and_congr_right (fun _ => beq_iff_eq)

private theorem eval_split (es : List Coupling) (a : Potential) :
    evalInteger es a = evalInteger (removed es) a + evalInteger (remaining es) a := by
  let tag := fun r : Coupling => detachable (es.map Prod.fst) r.1
  rw [removed,remaining,selected_eq,selected_eq]
  change evalInteger es a = evalInteger (es.filter (fun r => tag r == true)) a +
    evalInteger (es.filter (fun r => tag r == false)) a
  have partition (rs : List Coupling) : evalInteger rs a =
      evalInteger (rs.filter (fun r => tag r == true)) a + evalInteger (rs.filter (fun r => tag r == false)) a := by
    induction rs with
    | nil => simp [evalInteger]
    | cons r rs ih =>
      have step := ih
      cases bit : tag r <;> simp [evalInteger,bit] at step ⊢ <;> omega
  exact partition es

private theorem equilibrium {es : List Coupling} (canonical : Fixed.Canonical es) (a : Potential) :
    ∃ b : Potential, evalInteger (removed es) b = Budget.floor (removed es) ∧
      evalInteger (remaining es) b = evalInteger (remaining es) a := by
  let keys := es.map Prod.fst
  let take := (removed es).map Prod.fst
  let wish : Labels := fun e => Budget.preferred ((es.find? (fun r => r.1 == e)).getD ((0,0),0))
  have sub : take ⊆ keys := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact List.mem_map_of_mem (removed_membership.mp hr).1
  have approved (e : Edge) (he : e ∈ take) : detachable keys e = true := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact (removed_membership.mp hr).2
  obtain ⟨b,installed,stable⟩ := (independent_iff_bridges sub).mpr approved a wish
  have right (r : Coupling) (hr : r ∈ removed es) : edgeBit b r.1 = Budget.preferred r := by
    have actual := (removed_membership.mp hr).1
    have eq := installed r.1 (List.mem_map_of_mem actual) (List.mem_map_of_mem hr)
    simpa [wish,Recover.find_key canonical.1 actual] using eq
  have same (r : Coupling) (hr : r ∈ remaining es) : edgeBit b r.1 = edgeBit a r.1 := by
    obtain ⟨original,flag⟩ := remaining_membership.mp hr
    have other : r.1 ∉ take := by
      intro h
      have impossible := approved r.1 h
      change detachable (es.map Prod.fst) r.1 = true at impossible
      simp [flag] at impossible
    exact stable r.1 (List.mem_map_of_mem original) other
  refine ⟨b,?_,?_⟩
  · have cost : (removed es).map (Budget.defect b) = (removed es).map (fun _ => 0) := by
      apply List.map_congr_left
      intro r hr
      simp [Budget.defect,right r hr]
    simp [Budget.score_decomposition,cost,List.map_const',List.sum_replicate]
  · unfold evalInteger
    congr 1
    apply List.map_congr_left
    intro r hr
    have eq (p : Potential) : (p r.1.1 == p r.1.2) = !(edgeBit p r.1) := by
      unfold edgeBit
      cases p r.1.1 <;> cases p r.1.2 <;> rfl
    rw [eq b,eq a,same r hr]

def strip (e : Energy) : Energy :=
  let rs := mark e.2
  (e.1 - Budget.floor (selected true rs),selected false rs)

theorem strip_exact {e : Energy} (canonical : Fixed.Canonical e.2) : Feasible (strip e) ↔ Feasible e := by
  constructor
  · rintro ⟨a,ha⟩
    have le : evalInteger (remaining e.2) a ≤ e.1 - Budget.floor (removed e.2) := by
      change energyCost a (remaining e.2) ≤ ((e.1 - Budget.floor (removed e.2) : Int) : ℚ) at ha
      rw [← evalInteger_exact] at ha
      exact_mod_cast ha
    obtain ⟨b,floor,kept⟩ := equilibrium canonical a
    refine ⟨b,?_⟩
    have result : evalInteger e.2 b ≤ e.1 := by rw [eval_split,floor,kept]; omega
    change energyCost b e.2 ≤ (e.1 : ℚ)
    rw [← evalInteger_exact]
    exact_mod_cast result
  · rintro ⟨a,ha⟩
    have bound := Budget.floor_bound a (removed e.2)
    have result : evalInteger e.2 a ≤ e.1 := by
      change energyCost a e.2 ≤ (e.1 : ℚ) at ha
      rw [← evalInteger_exact] at ha
      exact_mod_cast ha
    rw [eval_split] at result
    refine ⟨a,?_⟩
    change energyCost a (remaining e.2) ≤ ((e.1 - Budget.floor (removed e.2) : Int) : ℚ)
    rw [← evalInteger_exact]
    exact_mod_cast (show evalInteger (remaining e.2) a ≤ e.1 - Budget.floor (removed e.2) by omega)

#print axioms detachable_exact
#print axioms independent_iff_bridges
#print axioms strip_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge
