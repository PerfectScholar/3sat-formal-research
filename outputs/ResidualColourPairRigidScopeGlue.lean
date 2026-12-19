import ResidualColourPairRigidForestTopology

/-! Exact gluing when all local tint models agree with one rigid assignment. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest

open Cslib.Logic.PL
open Erase (Pattern erase)
open TwoPortProjection.Discovery (mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def ScopedAt (p : Pattern) (ns : List Nat) (boundary : Nat → Bool) : Prop :=
  ∃ z d, ProjectedModel (p,ns) z d ∧ ∀ v ∈ ns, v ∈ rigid (prepare p) → d v = boundary v

theorem zone_key {g : Graph} {r v : Nat} (root : r ∈ keys g) (seen : v ∈ zone g r) :
    key g v = r := by
  obtain ⟨u,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp root)
  obtain ⟨vLive,path⟩ := mem_component.mp seen
  exact (same_key live vLive ((key_walk live).trans path)).symm

theorem incident_iff {s : Prepared} {r t : Nat} : t ∈ atMobile s r ↔ (r,t) ∈ seams s := by
  constructor
  · intro hit
    obtain ⟨e,seen,eq⟩ := List.mem_map.mp hit
    have h : e ∈ seams s ∧ e.1 = r := by simpa [atMobile,incident] using (List.mem_filter.mp seen)
    have pair : e = (r,t) := Prod.ext h.2 eq
    exact pair ▸ h.1
  · intro hit
    exact List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.mpr ⟨hit,by simp⟩)

private theorem off_mem {ns : List Nat} {z : Nat → Bool} {v : Nat} :
    v ∈ localOff ns z ↔ v ∈ ns ∧ z v = false := by simp [localOff]

theorem glue_scopes_at {p : Pattern} (sat : (frame p).Satisfiable) (boundary : Nat → Bool)
    (each : ∀ ns ∈ board (prepare p), ScopedAt p ns boundary) :
    ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  classical
  let s := prepare p
  let g := mobileGraph s
  let h := rigidGraph s
  obtain ⟨base,baseFit⟩ := sat
  have witnesses (ns : List Nat) (used : ns ∈ board s) :
      ∃ m : (Nat → Bool) × (Nat → Bool), ProjectedModel (p,ns) m.1 m.2 ∧
        ∀ v ∈ ns, v ∈ rigid s → m.2 v = boundary v := by
    obtain ⟨z,d,fit,agrees⟩ := each ns used
    exact ⟨(z,d),fit,agrees⟩
  let model (ns : List Nat) := if used : ns ∈ board s then Classical.choose (witnesses ns used)
    else (base,boundary)
  have good (ns : List Nat) (used : ns ∈ board s) :
      ProjectedModel (p,ns) (model ns).1 (model ns).2 ∧
        ∀ v ∈ ns, v ∈ rigid s → (model ns).2 v = boundary v := by
    simpa [model,used] using Classical.choose_spec (witnesses ns used)
  let z (v : Nat) := if v ∈ mobile s then (model (patch s (key g v))).1 v else base v
  let d (v : Nat) := if v ∈ mobile s then (model (patch s (key g v))).2 v else boundary v
  have agreeBase {a : Nat → Bool} (fit : (frame p).eval a = true) {v : Nat}
      (live : v ∈ (erase p).1) (notMobile : v ∉ mobile s) : base v = a v := by
    by_cases r : v ∈ rigid s
    · exact (rigid_false r baseFit).trans (rigid_false r fit).symm
    · have removed : v ∉ remaining s := fun hv => (remaining_cases hv).elim notMobile r
      exact (removed_is_selected live removed baseFit).trans (removed_is_selected live removed fit).symm
  have rigidOfOff {v : Nat} (live : v ∈ (erase p).1) (notMobile : v ∉ mobile s)
      (off : z v = false) : v ∈ rigid s := by
    have kept : v ∈ remaining s := by
      by_contra removed
      have pin := removed_is_selected live removed baseFit
      simp only [z,ite_eq_right notMobile,pin,Bool.true_eq_false] at off
    exact (remaining_cases kept).resolve_left notMobile
  let Match (ns : List Nat) (a b : Nat → Bool) (v : Nat) :=
    z v = a v ∧ (z v = false → v ∈ localOff ns a ∧ d v = b v)
  have outsideMatch {ns : List Nat} {v : Nat} (listed : ns ∈ board s)
      (live : v ∈ (erase p).1) (notMobile : v ∉ mobile s) (covers : v ∈ rigid s → v ∈ ns) :
      Match ns (model ns).1 (model ns).2 v := by
    have paint : z v = (model ns).1 v :=
      (ite_eq_right notMobile).trans (agreeBase (good ns listed).1.1 live notMobile)
    refine ⟨paint,fun off => ?_⟩
    have fixed := rigidOfOff live notMobile off
    exact ⟨off_mem.mpr ⟨covers fixed,paint.symm.trans off⟩,
      (ite_eq_right notMobile).trans ((good ns listed).2 v (covers fixed) fixed).symm⟩
  have mobileMatch {r v : Nat} (valid : r ∈ keys g) (live : v ∈ (erase p).1)
      (co : v ∈ mobile s → r = key g v) (touch : v ∈ rigid s → (r,key h v) ∈ seams s) :
      Match (patch s r) (model (patch s r)).1 (model (patch s r)).2 v := by
    by_cases moving : v ∈ mobile s
    · have eq := co moving
      have paint : z v = (model (patch s r)).1 v := by simp only [z,ite_eq_left moving,eq]
      have shade : d v = (model (patch s r)).2 v := by simp only [d,ite_eq_left moving,eq]
      exact ⟨paint,fun off => ⟨off_mem.mpr ⟨mobile_in_patch (eq.symm ▸ owns moving),paint.symm.trans off⟩,shade⟩⟩
    · exact outsideMatch (mobile_on_board valid) live moving (fun fixed =>
        seam_in_patch (touch fixed) (owns fixed))
  have emptyFit : ProjectedModel (p,[]) base boundary := by
    refine ⟨baseFit,(Feedback.system_exact ..).mpr ⟨?_,?_⟩⟩
    all_goals
      intro e _ used _
      exact (List.not_mem_nil (off_mem.mp used).1).elim
  have emptyMatch {v : Nat} (live : v ∈ (erase p).1) (notMobile : v ∉ mobile s) (notRigid : v ∉ rigid s) :
      Match [] base boundary v :=
    ⟨ite_eq_right notMobile,fun off => (notRigid (rigidOfOff live notMobile off)).elim⟩
  have canPair (u v : Nat) (left : u ∈ (erase p).1) (right : v ∈ (erase p).1)
      (edge : (u,v) ∈ (joint p).2 ∨ (v,u) ∈ (joint p).2) :
      ∃ ns a b, ProjectedModel (p,ns) a b ∧ Match ns a b u ∧ Match ns a b v := by
    have movingPair {a b : Nat} (aLive : a ∈ (erase p).1) (bLive : b ∈ (erase p).1)
        (aMoving : a ∈ mobile s) (e : (a,b) ∈ (joint p).2 ∨ (b,a) ∈ (joint p).2) :
        ∃ ns x y, ProjectedModel (p,ns) x y ∧ Match ns x y a ∧ Match ns x y b := by
      have used : key g a ∈ keys g := listed_key aMoving
      have co (bMoving : b ∈ mobile s) : key g a = key g b :=
        e.elim (edge_between_keys aMoving bMoving) (fun yes => (edge_between_keys bMoving aMoving yes).symm)
      exact ⟨_,_,_,(good _ (mobile_on_board used)).1,mobileMatch used aLive (fun _ => rfl)
          (fun fixed => (mobile_not_rigid aMoving fixed).elim),mobileMatch used bLive co
          (fun bRigid => edge_seam aMoving bRigid e)⟩
    have rigidPair {a b : Nat} (aLive : a ∈ (erase p).1) (bLive : b ∈ (erase p).1)
        (aRigid : a ∈ rigid s) (bStill : b ∉ mobile s)
        (e : (a,b) ∈ (joint p).2 ∨ (b,a) ∈ (joint p).2) :
        ∃ ns x y, ProjectedModel (p,ns) x y ∧ Match ns x y a ∧ Match ns x y b := by
      have used : zone h (key h a) ∈ board s := rigid_on_board (listed_key aRigid)
      have covers (bRigid : b ∈ rigid s) : b ∈ zone h (key h a) := by
        have eq : key h a = key h b :=
          e.elim (edge_between_keys aRigid bRigid) (fun yes => (edge_between_keys bRigid aRigid yes).symm)
        exact eq.symm ▸ owns bRigid
      exact ⟨_,_,_,(good _ used).1,outsideMatch used aLive (fun moving => mobile_not_rigid moving aRigid)
        (fun _ => owns aRigid),outsideMatch used bLive bStill covers⟩
    by_cases a : u ∈ mobile s
    · exact movingPair left right a edge
    · by_cases b : v ∈ mobile s
      · obtain ⟨ns,x,y,fit,j,k⟩ := movingPair right left b edge.symm
        exact ⟨ns,x,y,fit,k,j⟩
      · by_cases ru : u ∈ rigid s
        · exact rigidPair left right ru b edge
        · by_cases rv : v ∈ rigid s
          · obtain ⟨ns,x,y,fit,j,k⟩ := rigidPair right left rv a edge.symm
            exact ⟨ns,x,y,fit,k,j⟩
          · exact ⟨_,_,_,emptyFit,emptyMatch left a ru,emptyMatch right b rv⟩
  have oddPair {e : Edge} (used : e ∈ (erase p).2) :
      ∃ ns a b, ProjectedModel (p,ns) a b ∧ Match ns a b e.1 ∧ Match ns a b e.2 := by
    obtain ⟨left,right⟩ := exterior_edge_names used
    exact canPair _ _ left right (.inl (List.mem_append_left _ used))
  have evenPair {e : Edge} (used : e ∈ table p) :
      ∃ ns a b, ProjectedModel (p,ns) a b ∧ Match ns a b e.1 ∧ Match ns a b e.2 := by
    obtain ⟨left,right⟩ := table_names used
    exact canPair _ _ left right (.inl (List.mem_append_right _ used))
  refine ⟨z,d,(frame_exact p z).mpr ⟨?_,?_⟩,?_,?_⟩
  · intro e used
    obtain ⟨_,a,_,fit,l,r⟩ := oddPair used
    rw [l.1,r.1]
    exact ((frame_exact p a).mp fit.1).1 e used
  · intro e used
    obtain ⟨_,a,_,fit,l,r⟩ := evenPair (List.mem_filter.mp used).1
    rw [l.1,r.1]
    exact ((frame_exact p a).mp fit.1).2 e used
  · intro e used x y
    obtain ⟨_,_,_,fit,l,r⟩ := oddPair used
    obtain ⟨a,b⟩ := l.2 x
    obtain ⟨c,k⟩ := r.2 y
    rw [b,k]
    exact ((Feedback.system_exact ..).mp fit.2).1 e used a c
  · intro e used x y
    obtain ⟨_,_,_,fit,l,r⟩ := evenPair used
    obtain ⟨a,b⟩ := l.2 x
    obtain ⟨c,k⟩ := r.2 y
    rw [b,k]
    exact ((Feedback.system_exact ..).mp fit.2).2 e used a c

theorem coherent_board_exact (p : Pattern) :
    (frame p).Satisfiable ∧ (∃ a, ∀ ns ∈ board (prepare p), ScopedAt p ns a) ↔
      ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d :=
  ⟨fun ⟨sat,a,each⟩ => glue_scopes_at sat a each,
    fun ⟨z,d,fit,signs⟩ => ⟨⟨z,fit⟩,d,fun ns _ => ⟨z,d,restrict_model fit signs ns,fun _ _ _ => rfl⟩⟩⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest
