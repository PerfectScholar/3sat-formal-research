import ResidualPhaseRelativeBorderPortChainMixedClosure

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

private theorem above_origin {g f : Tables} (h : Below g f) {d : Constraint Table Nat}
    (used : d∈f) : ∃ c∈g, FewerRows c d := by
  induction h with
  | nil => simp at used
  | @cons c' d' gt ft base tail ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨c',List.mem_cons_self,base⟩
    · obtain ⟨c,hc,h⟩ := ih later
      exact ⟨c,List.mem_cons_of_mem _ hc,h⟩

private theorem localShadow_grows {c d : Constraint Table Nat} (h : FewerRows c d) :
    ProjectedPins.localShadow d ⊆ ProjectedPins.localShadow c := by
  intro r used
  obtain ⟨i,hi,there⟩ := List.mem_flatMap.mp used
  obtain ⟨j,hj,atPair⟩ := List.mem_flatMap.mp there
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp atPair
  have next : b∈ProjectedPins.bitPairs.filter (fun k => !ProjectedPins.seen c i j k) := by
    obtain ⟨offered,absent⟩ := List.mem_filter.mp hb
    refine List.mem_filter.mpr ⟨offered,?_⟩
    cases found : ProjectedPins.seen c i j b
    · rfl
    · obtain ⟨w,hw,check⟩ := List.any_eq_true.mp found
      have bad : ProjectedPins.seen d i j b=true :=
        List.any_eq_true.mpr ⟨w,h.rows.subset hw,check⟩
      simp [bad] at absent
  exact List.mem_flatMap.mpr ⟨i,by simpa only [h.scope] using hi,
    List.mem_flatMap.mpr ⟨j,by simpa only [h.scope] using hj,List.mem_map_of_mem next⟩⟩

theorem shadow_grows {g f : Tables} (h : Below g f) : ProjectedPins.shadow f ⊆ ProjectedPins.shadow g := by
  intro r used
  obtain ⟨d,hd,items⟩ := List.mem_flatMap.mp used
  obtain ⟨c,hc,sub⟩ := above_origin h hd
  exact List.mem_flatMap.mpr ⟨c,hc,localShadow_grows sub items⟩

private theorem block_grows {c d : Constraint Table Nat} (h : FewerRows c d) :
    AffineFrame.block d ⊆ AffineFrame.block c := by
  intro e used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  have present : s∈AffineFrame.laws c := by
    obtain ⟨offered,holds⟩ := List.mem_filter.mp hs
    refine List.mem_filter.mpr ⟨by simpa only [AffineFrame.candidates,h.scope] using offered,?_⟩
    exact List.all_eq_true.mpr fun w hw => List.all_eq_true.mp holds w (h.rows.subset hw)
  exact List.mem_map.mpr ⟨s,present,by simp only [AffineFrame.equation,h.scope]⟩

theorem board_grows {g f : Tables} (h : Below g f) : AffineFrame.board f ⊆ AffineFrame.board g := by
  intro e used
  obtain ⟨d,hd,items⟩ := List.mem_flatMap.mp used
  obtain ⟨c,hc,sub⟩ := above_origin h hd
  exact List.mem_flatMap.mpr ⟨c,hc,block_grows sub items⟩

private theorem filter_below {A : Type} {l m : List A} (sub : l.Sublist m) {p q : A → Bool}
    (imp : ∀ w∈l, p w=true → q w=true) : (l.filter p).Sublist (m.filter q) := by
  have fixed : (l.filter p).filter q=l.filter p := List.filter_eq_self.mpr fun w hw =>
    imp w (List.mem_filter.mp hw).1 (List.mem_filter.mp hw).2
  have rows : (l.filter p).Sublist m := List.filter_sublist.trans sub
  rw [← fixed]
  exact rows.filter q

private theorem map_below {g f : Tables} (h : Below g f) {p q : Constraint Table Nat → Constraint Table Nat}
    (each : ∀ {c d}, FewerRows c d → FewerRows (p c) (q d)) : Below (g.map p) (f.map q) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons base _ ih => exact List.Forall₂.cons (each base) ih

theorem binary_mono {g f : Tables} (h : Below g f) : Below (byBinary g) (byBinary f) := by
  apply map_below h
  intro c d sub
  refine ⟨sub.scope,sub.arity,filter_below sub.rows (fun w _ yes => ?_)⟩
  obtain ⟨a,model,pins⟩ :=
    (ProjectedPins.viable_exact (ProjectedPins.shadow_binary g) (c.scope.zip w)).mp yes
  apply (ProjectedPins.viable_exact (ProjectedPins.shadow_binary f) (d.scope.zip w)).mpr
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp model r (shadow_grows h used),by simpa only [sub.scope] using pins⟩

theorem affine_mono {g f : Tables} (h : Below g f) : Below (byAffine g) (byAffine f) := by
  apply map_below h
  intro c d sub
  refine ⟨sub.scope,sub.arity,filter_below sub.rows (fun w _ yes => ?_)⟩
  obtain ⟨a,model,pins⟩ := (AffineFrame.viable_exact (AffineFrame.board g) (c.scope.zip w)).mp yes
  apply (AffineFrame.viable_exact (AffineFrame.board f) (d.scope.zip w)).mpr
  exact ⟨a,fun e used => model e (board_grows h used),by simpa only [sub.scope] using pins⟩

theorem close_greatest {g f : Tables} (sub : Below g f)
    (bin : byBinary g=g) (aff : byAffine g=g) : Below g (close f) := by
  have iterates (n : Nat) : Below g (step^[n] f) := by
    induction n with
    | zero => exact sub
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change Below g (byAffine (byBinary (step^[n] f)))
      simpa only [bin,aff] using affine_mono (binary_mono ih)
  exact iterates _

def schedule (f : Tables) (turns : List Bool) : Tables :=
  turns.foldl (fun state aff => if aff then byAffine state else byBinary state) f

theorem schedule_below (f : Tables) (turns : List Bool) : Below (schedule f turns) f := by
  induction turns generalizing f with
  | nil => exact below_refl _
  | cons aff rest ih =>
    cases aff
    · exact below_trans (ih (byBinary f)) (binary_below f)
    · exact below_trans (ih (byAffine f)) (affine_below f)

private theorem fixed_survives {g f : Tables} (sub : Below g f)
    (bin : byBinary g=g) (aff : byAffine g=g) (turns : List Bool) : Below g (schedule f turns) := by
  induction turns generalizing f with
  | nil => exact sub
  | cons useAffine tail ih =>
    cases useAffine
    · change Below g (schedule (byBinary f) tail)
      exact ih (by simpa only [bin] using binary_mono sub)
    · change Below g (schedule (byAffine f) tail)
      exact ih (by simpa only [aff] using affine_mono sub)

theorem schedule_same_at_fixed {f : Tables} {turns : List Bool}
    (bin : byBinary (schedule f turns)=schedule f turns)
    (aff : byAffine (schedule f turns)=schedule f turns) : schedule f turns=close f := by
  have a := close_greatest (schedule_below f turns) bin aff
  have b := fixed_survives (close_below f) (close_fixed f).1 (close_fixed f).2 turns
  exact eq_of_same_volume a (Nat.le_antisymm (volume_le a) (volume_le b))

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure
