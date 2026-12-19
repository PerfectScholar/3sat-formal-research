import ResidualGuardedParityDelayedSyndromeReduced

/-! Track support for individual options through the actual guard descent. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Equations)
open Cslib.Logic.PL Cslib.Complexity

def LocalSpan (f : Factor) (a : Assignment) : Prop :=
  ∀ P : Assignment → Prop,
    (∀ x y z, P x → P y → P z → P (fun v => x v + y v + z v)) →
    (∀ x, Local f x → P x) → P a

theorem localSpan_of_local {f : Factor} {a : Assignment} (model : Local f a) : LocalSpan f a :=
  fun _ _ includeModel => includeModel a model

private theorem span_holds {f : Factor} {a : Assignment} (span : LocalSpan f a) {G : Equations}
    (consequence : ∀ w, Local f w → G.Holds w) : G.Holds a :=
  span _ (fun _ _ _ px py pz => AffineWidthTwo.mix3 px py pz) consequence

/-- Each option has a witness in the guard and in every local affine span. -/
def OptionsSupported (G : Equations) (fs : Body) : Prop :=
  (∀ f ∈ fs, f.2 ≠ []) ∧
  (∃ a, G.Holds a ∧ ∀ f ∈ fs, LocalSpan f a) ∧
  ∀ f ∈ fs, ∀ F ∈ f.2, ∃ a, G.Holds a ∧ F.Holds a ∧ ∀ g ∈ fs, LocalSpan g a

theorem OptionsSupported.relax {G H : Equations} {fs : Body} (supported : OptionsSupported G fs)
    (weaker : ∀ a, G.Holds a → H.Holds a) : OptionsSupported H fs := by
  obtain ⟨a,ga,span⟩ := supported.2.1
  refine ⟨supported.1,⟨a,weaker a ga,span⟩,?_⟩
  intro f hf F hF
  obtain ⟨x,gx,fx,lx⟩ := supported.2.2 f hf F hF
  exact ⟨x,weaker x gx,fx,lx⟩

private theorem free_local (G : Equations) (fs : Body) (a : Assignment) : Local (free G fs) a :=
  ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩

private theorem complete_support {G : Equations} {fs : Body} (supported : OptionsSupported G fs) :
    OptionsSupported G (SignatureImage.complete G fs) := by
  have retain (a : Assignment) (spans : ∀ f ∈ fs, LocalSpan f a) :
      ∀ g ∈ SignatureImage.complete G fs, LocalSpan g a := by
    intro g used
    rcases List.mem_append.mp used with old | new
    · exact spans _ old
    · obtain rfl := List.mem_singleton.mp new
      exact localSpan_of_local (free_local _ _ _)
  obtain ⟨a,okay,span⟩ := supported.2.1
  refine ⟨?_,⟨a,okay,retain a span⟩,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with old | new
    · exact supported.1 _ old
    · obtain rfl := List.mem_singleton.mp new
      simp [free]
  · intro f hf F hF
    rcases List.mem_append.mp hf with old | new
    · obtain ⟨x,guard,witness,spans⟩ := supported.2.2 _ old _ hF
      exact ⟨x,guard,witness,retain x spans⟩
    · obtain rfl := List.mem_singleton.mp new
      obtain rfl := List.mem_singleton.mp hF
      exact ⟨a,okay,by simp [AffineSystem.Holds],retain a span⟩

private theorem coordinates_mix (G : Equations) (fs : Body) (a b c : Assignment) :
    SignatureImage.coordinatesOf G fs (fun v => a v + b v + c v) =
      fun v => SignatureImage.coordinatesOf G fs a v + SignatureImage.coordinatesOf G fs b v +
        SignatureImage.coordinatesOf G fs c v := by
  funext v
  simp only [SignatureImage.coordinatesOf]
  split <;> simp [value,List.sum_map_add,Bool.zero_eq_false]

private theorem compile_support {G : Equations} {fs : Body} (valid : Valid fs)
    (supported : OptionsSupported G fs) : OptionsSupported (SignatureImage.compile G fs).1
      (SignatureImage.compile G fs).2 := by
  let ls := SignatureImage.complete G fs
  let chart := SignatureImage.coordinatesOf G ls
  have retained : OptionsSupported G ls := complete_support supported
  have guard (a : Assignment) (old : G.Holds a) : (SignatureImage.compile G fs).1.Holds (chart a) :=
    (SignatureImage.guard_exact G fs valid _ _ (SignatureImage.coordinates_describe G ls a)).mpr old
  have localSpans (a : Assignment) (spans : ∀ f ∈ ls, LocalSpan f a) :
      ∀ g ∈ (SignatureImage.compile G fs).2, LocalSpan g (chart a) := by
    intro g used P closed includeModel
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    apply spans p.1 (List.fst_mem_of_mem_zipIdx hp) (fun x => P (chart x))
    · intro x y z hx hy hz
      change P (SignatureImage.coordinatesOf G ls (fun v => x v + y v + z v))
      rw [coordinates_mix]
      exact closed _ _ _ hx hy hz
    · intro x hx
      apply includeModel
      exact (SignatureImage.factor_exact ..).mpr ⟨x,hx,SignatureImage.coordinates_describe G ls x p hp⟩
  obtain ⟨a,ga,sa⟩ := retained.2.1
  refine ⟨?_,⟨chart a,guard a ga,localSpans a sa⟩,?_⟩
  · intro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    have nonempty := retained.1 _ (List.fst_mem_of_mem_zipIdx hp)
    simpa [SignatureImage.factor] using nonempty
  · intro g hg U hU
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hU
    obtain ⟨x,gx,fx,sx⟩ := retained.2.2 p.1 (List.fst_mem_of_mem_zipIdx hp) F hF
    exact ⟨chart x,guard x gx,(SignatureImage.image_exact ..).mpr
      ⟨x,fx,SignatureImage.coordinates_describe G ls x p hp⟩,localSpans x sx⟩

private theorem within_relaxes (G : Equations) (fs : Body) (a : Assignment)
    (guard : G.Holds a) : (checkRowsWithinAlternatives G fs).Holds a := by
  unfold checkRowsWithinAlternatives
  dsimp only
  split
  · exact (GuardBasis.compact_exact _ a).mpr (Periods.saturate_relaxes G fs a guard)
  · exact (GuardBasis.compact_exact _ a).mpr guard

theorem checkRows_relaxes (G : Equations) (fs : Body) (a : Assignment)
    (guard : G.Holds a) : (checkRows G fs).Holds a := by
  unfold checkRows
  dsimp only
  split
  · exact within_relaxes _ _ a guard
  · split <;> exact within_relaxes _ _ a guard

private theorem select_support {G : Equations} {fs : Body} (valid : Valid fs)
    (supported : OptionsSupported G fs) : OptionsSupported (selectBlock G fs).1 (selectBlock G fs).2 := by
  unfold selectBlock
  dsimp only
  split
  · exact supported.relax (checkRows_relaxes G fs)
  · split
    · exact (compile_support valid supported).relax (checkRows_relaxes _ _)
    · exact supported.relax (checkRows_relaxes G fs)

theorem Descent.optionsSupported {p q : BlockPacket} {k : Nat} (path : Descent p k q)
    (valid : Valid p.2) (supported : OptionsSupported p.1 p.2) : OptionsSupported q.1 q.2 := by
  induction path with
  | fixed => exact supported
  | step p _ _ ih => exact ih (selectBlock_valid p.1 p.2 valid) (select_support valid supported)

theorem settle_optionsSupported (G : Equations) (fs : Body) (valid : Valid fs)
    (supported : OptionsSupported G fs) : OptionsSupported (settle (G,fs)).1 (settle (G,fs)).2 := by
  obtain ⟨_,desc⟩ := settle_descent (G,fs)
  exact desc.optionsSupported valid supported

private theorem supports_context {G : Equations} {fs : Body} {a : Assignment}
    (guard : G.Holds a) (spans : ∀ f ∈ fs, LocalSpan f a) : (Target.context G fs).Holds a := by
  intro e he
  rcases List.mem_append.mp he with old | new
  · exact guard e old
  · obtain ⟨g,hg,common⟩ := List.mem_flatMap.mp new
    exact span_holds (spans _ hg) (fun _ => Target.common_holds) e common

private theorem supported_prune {G : Equations} {fs : Body} (supported : OptionsSupported G fs) :
    Target.prune G fs = fs := by
  unfold Target.prune
  conv_rhs => rw [← List.map_id fs]
  apply List.map_congr_left
  intro f hf
  have keeps : f.2.filter (fun F => XORSAT.solve (Target.context G fs ++ F)) = f.2 := by
    apply List.filter_eq_self.mpr
    intro F hF
    obtain ⟨a,ga,fa,sa⟩ := supported.2.2 f hf F hF
    apply (XORSAT.solve_eq_true_iff ..).mpr
    refine ⟨a,?_⟩
    simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro (supports_context ga sa) fa
  simp [Target.filterOptions,keeps]

theorem supported_target_route (G : Equations) (fs : Body) (supported : OptionsSupported G fs)
    (bad : ¬ ∃ a, Holds fs a ∧ G.Holds a) :
    Target.close G fs = fs ∧ Target.probe G fs = none ∧ checkWithTarget G fs = acceptsRows G fs := by
  have close : Target.close G fs = fs := by
    rw [Target.close,supported_prune supported]
    simp
  obtain ⟨a,guard,spans⟩ := supported.2.1
  have live : XORSAT.solve (Target.context G fs) = true :=
    (XORSAT.solve_eq_true_iff ..).mpr ⟨a,supports_context guard spans⟩
  have nonempty : (fs.any fun f => f.2.isEmpty) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨f,hf,zero⟩ := List.any_eq_true.mp hit
    exact supported.1 f hf (List.isEmpty_iff.mp zero)
  have unused : Target.probe G fs = none := by
    cases hit : Target.probe G fs with
    | none => rfl
    | some b =>
      exfalso
      cases b
      · simp only [Target.probe,live,nonempty,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at hit
        split at hit <;> cases hit
      · obtain ⟨w,g,f⟩ := (Target.probe_exact G fs hit).mp rfl
        exact bad ⟨w,f,g⟩
  exact ⟨close,unused,by simp [checkWithTarget,close,unused]⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.settle_optionsSupported
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.supported_target_route
