import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelFixed

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed

open Cslib.Logic.PL
open TwoTerminal (Names mem_local mem_outside outsideRows)
open BinaryTorsoPath.Articulation (region_excludes region_closed)
open TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open PhaseJoin.Cofactor.Blocks (block_cases)

set_option maxRecDepth 19500
set_option maxHeartbeats 2750000

def UnaryTautology (r : Clause') : Prop :=
  ∃ v : Nat,(∀ l ∈ r,l.1 = v) ∧ (v,true) ∈ r ∧ (v,false) ∈ r

def Clean (f : Rows) : Prop := ∀ r ∈ f,¬ UnaryTautology r

theorem full_removal_survives_subbatch {f : Rows} {picked : List Names}
    {v : Nat} (live : v ∈ (outsideRows f picked.flatten).distinctVars)
    (original : v ∈ (areas f).flatten)
    (secondName : ∃ w ∈ (outsideRows f picked.flatten).distinctVars,v ≠ w) :
    v ∈ (areas (outsideRows f picked.flatten)).flatten := by
  let g := outsideRows f picked.flatten
  obtain ⟨s,hs,inS⟩ := List.mem_flatten.mp original
  obtain ⟨p,_,hc⟩ := List.mem_flatMap.mp hs
  obtain ⟨part,test⟩ := List.mem_filter.mp hc
  have off : v ≠ p := fun h => region_excludes part (h ▸ inS)
  have use_port (root : Nat) (active : root ∈ g.distinctVars) (diff : v ≠ root)
      (allowedPort : p = root ∨ p ∉ g.distinctVars) : v ∈ (areas g).flatten := by
    let inside := s.filter (fun w => w != root)
    have smaller : TwoTerminal.localRows g inside ⊆ TwoTerminal.localRows f s := by
      intro r hr
      obtain ⟨kept,l,hl,inI⟩ := mem_local.mp hr
      exact mem_local.mpr ⟨(mem_outside.mp kept).1,l,hl,(List.mem_filter.mp inI).1⟩
    have closed : TwoTerminal.Closed g (root,root) inside := by
      intro r hr l hl
      by_cases atRoot : l.1 = root
      · exact .inr (.inl atRoot)
      · have inOld : l.1 ∈ s := by
          by_contra no
          have eq : l.1 = p := by
            by_contra apart
            exact no (region_closed part (smaller hr) hl apart)
          rcases allowedPort with same | gone
          · exact atRoot (eq.trans same)
          · exact gone (CNF.mem_distinctVars.mpr
              (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,by
                simpa only [← eq,Prod.mk.eta] using hl⟩))
        exact .inl (List.mem_filter.mpr ⟨inOld,bne_iff_ne.mpr atRoot⟩)
    exact certified_region_removed (allowed := inside) active live diff
      (List.mem_filter.mpr ⟨inS,bne_iff_ne.mpr diff⟩) closed (check_mono smaller test)
  by_cases on : p ∈ g.distinctVars
  · exact use_port p on off (.inl rfl)
  · obtain ⟨w,hw,diff⟩ := secondName
    exact use_port w hw diff (.inr on)

theorem full_kept_after_subbatch {f : Rows} {picked : List Names} (subset : picked ⊆ areas f) :
    prepare f ⊆ prepare (outsideRows f picked.flatten) := by
  intro r kept
  obtain ⟨raw,all⟩ := mem_outside.mp kept
  have under (v : Nat) (hit : v ∈ picked.flatten) : v ∈ (areas f).flatten := by
    obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp hit
    exact List.mem_flatten.mpr ⟨s,subset hs,hv⟩
  exact mem_outside.mpr ⟨mem_outside.mpr ⟨raw,fun l hl h => all l hl (under _ h)⟩,
    fun l hl h => all l hl (subbatch_cannot_unlock subset h)⟩

theorem extra_after_subbatch_unary {f : Rows} {picked : List Names} {r : Clause'}
    (kept : r ∈ prepare (outsideRows f picked.flatten)) (absent : r ∉ prepare f) :
    UnaryTautology r := by
  classical
  let g := outsideRows f picked.flatten
  have inG : r ∈ g := (mem_outside.mp kept).1
  have inF := (mem_outside.mp inG).1
  have lost : ∃ l ∈ r,l.1 ∈ (areas f).flatten := by
    by_contra! none
    exact absent (mem_outside.mpr ⟨inF,none⟩)
  obtain ⟨l,hl,was⟩ := lost
  have live : l.1 ∈ g.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨r,inG,l.2,by simpa only [Prod.mk.eta] using hl⟩)
  have only (k : Literal Nat) (hk : k ∈ r) : k.1 = l.1 := by
    by_contra diff
    have liveK : k.1 ∈ g.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,inG,k.2,by simpa only [Prod.mk.eta] using hk⟩)
    exact (mem_outside.mp kept).2 l hl (full_removal_survives_subbatch live was ⟨k.1,liveK,Ne.symm diff⟩)
  obtain ⟨s,hs,inside⟩ := List.mem_flatten.mp was
  obtain ⟨root,_,ready⟩ := List.mem_flatMap.mp hs
  have q : r ∈ TwoTerminal.localRows f s := mem_local.mpr ⟨inF,l,hl,inside⟩
  obtain ⟨a,yes,no⟩ := complementary_models (List.mem_filter.mp ready).2
  obtain ⟨x,hx,bitA⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r q)
  obtain ⟨y,hy,bitB⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp no r q)
  have first : (l.1,a l.1) ∈ r := by
    have eq : x = (l.1,a l.1) := Prod.ext (only x hx) (by simpa only [only x hx] using bitA.symm)
    exact eq ▸ hx
  have second : (l.1,!a l.1) ∈ r := by
    have eq : y = (l.1,!a l.1) := Prod.ext (only y hy) (by simpa only [only y hy] using bitB.symm)
    exact eq ▸ hy
  cases bit : a l.1
  · rw [bit] at first second
    exact ⟨l.1,only,second,first⟩
  · rw [bit] at first second
    exact ⟨l.1,only,first,second⟩

theorem clean_absorbs_subbatch {f : Rows} {picked : List Names} (clean : Clean f)
    (subset : picked ⊆ areas f) : prepare (outsideRows f picked.flatten) = prepare f := by
  let g := outsideRows f picked.flatten
  have exact_r : ∀ r, r ∈ prepare g ↔ r ∈ prepare f := by
    intro r
    refine ⟨fun h => ?_,fun h => full_kept_after_subbatch subset h⟩
    by_contra absent
    exact clean r (mem_outside.mp (mem_outside.mp h).1).1 (extra_after_subbatch_unary h absent)
  change outsideRows (outsideRows f picked.flatten) (areas g).flatten = outsideRows f (areas f).flatten
  rw [CanonicalResidual.SemanticSupport.NeutralFlood.outside_append]
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  have h := exact_r r
  change r ∈ outsideRows (outsideRows f picked.flatten) (areas g).flatten ↔
    r ∈ outsideRows f (areas f).flatten at h
  rw [CanonicalResidual.SemanticSupport.NeutralFlood.outside_append] at h
  simpa only [outsideRows,List.mem_filter,hr,true_and] using h

def Erases (f g : Rows) : Prop := ∃ s ∈ areas f,g = outsideRows f s

theorem step_preserves_normal_form {f g : Rows} (clean : Clean f) (step : Erases f g) :
    prepare g = prepare f := by
  obtain ⟨s,used,rfl⟩ := step
  have subset : [s] ⊆ areas f := fun _ h => (List.mem_singleton.mp h).symm ▸ used
  simpa using clean_absorbs_subbatch clean subset

theorem sequence_preserves_normal_form {f g : Rows} (clean : Clean f)
    (steps : Relation.ReflTransGen Erases f g) : Clean g ∧ prepare g = prepare f := by
  induction steps with
  | refl => exact ⟨clean,rfl⟩
  | tail _ step ih =>
    obtain ⟨good,same⟩ := ih
    constructor
    · intro r hr
      obtain ⟨s,_,eq⟩ := step
      rw [eq] at hr
      exact good r (mem_outside.mp hr).1
    · exact (step_preserves_normal_form good step).trans same

theorem erases_strict {f g : Rows} (step : Erases f g) : g.length < f.length := by
  obtain ⟨s,hs,rfl⟩ := step
  obtain ⟨root,_,h⟩ := List.mem_flatMap.mp hs
  have region := (List.mem_filter.mp h).1
  obtain ⟨v,seen,eq⟩ := block_cases (discover_mem.mp region)
  have chosen : v ∈ s := eq ▸ seed_hit seen
  have live := (region_live region chosen).1
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  by_contra no
  have sub : (outsideRows f s).Sublist f := List.filter_sublist
  have same := sub.eq_of_length_le (Nat.le_of_not_gt no)
  have inG : r ∈ outsideRows f s := same.symm ▸ hr
  exact (mem_outside.mp inG).2 (v,b) hl chosen

theorem exists_terminal (f : Rows) : ∃ g,Relation.ReflTransGen Erases f g ∧ areas g = [] := by
  suffices main : ∀ n,∀ f : Rows,f.length = n → ∃ g,Relation.ReflTransGen Erases f g ∧ areas g = [] from
    main f.length f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n smaller =>
    intro f size
    cases list : areas f with
    | nil => exact ⟨f,.refl,list⟩
    | cons s rest =>
      let g := outsideRows f s
      have first : Erases f g := ⟨s,list.symm ▸ List.mem_cons_self,rfl⟩
      have decrease : g.length < n := size ▸ erases_strict first
      obtain ⟨last,path,done⟩ := smaller g.length decrease g rfl
      exact ⟨last,(Relation.ReflTransGen.single first).trans path,done⟩

theorem terminal_unique {f g : Rows} (clean : Clean f) (steps : Relation.ReflTransGen Erases f g)
    (terminal : areas g = []) : g = prepare f := by
  have result := (sequence_preserves_normal_form clean steps).2
  unfold prepare at result
  rw [terminal,List.flatten_nil,outside_nil] at result
  exact result

theorem prepare_reachable {f : Rows} (clean : Clean f) :
    Relation.ReflTransGen Erases f (prepare f) := by
  obtain ⟨g,path,done⟩ := exists_terminal f
  exact terminal_unique clean path done ▸ path

theorem nonunary_sequence {f g : Rows} (steps : Relation.ReflTransGen Erases f g)
    {r : Clause'} (plain : ¬ UnaryTautology r) : r ∈ prepare g ↔ r ∈ prepare f := by
  induction steps with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨s,used,rfl⟩ := step
    have subset : [s] ⊆ areas _ := fun _ h => (List.mem_singleton.mp h).symm ▸ used
    apply Iff.trans ?_ ih
    have next : [s].flatten = s := by simp
    rw [← next]
    refine ⟨fun yes => ?_,fun yes => full_kept_after_subbatch subset yes⟩
    by_contra absent
    exact plain (extra_after_subbatch_unary yes absent)

theorem terminal_nonunary_iff {f g : Rows} (steps : Relation.ReflTransGen Erases f g)
    (terminal : areas g = []) {r : Clause'} (plain : ¬ UnaryTautology r) : r ∈ g ↔ r ∈ prepare f := by
  have valid := nonunary_sequence steps plain
  unfold prepare at valid
  rw [terminal,List.flatten_nil,outside_nil] at valid
  exact valid

#print axioms full_removal_survives_subbatch
#print axioms full_kept_after_subbatch
#print axioms extra_after_subbatch_unary
#print axioms clean_absorbs_subbatch
#print axioms sequence_preserves_normal_form
#print axioms erases_strict
#print axioms exists_terminal
#print axioms terminal_unique
#print axioms prepare_reachable
#print axioms terminal_nonunary_iff

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed
