import ResidualSemanticSupportSignedLearning
import ResidualPhaseCommonQuotient

/-! Share the signed equations entailed by the entire binary background before rescanning cuts. -/
namespace CanonicalResidual.SemanticSupport.BinaryQuotient

open Cslib.Logic.PL SignedSaturation
open ProjectionWidth
open SignedPropagationSubstitution (signedValue)
open ParityReach (Edge)

def background (f : CNF Nat) : Unate.Phases := (smallRows f,smallRows f)

private theorem core_subset (f : CNF Nat) : (smallRows f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,lit⟩

private theorem binary (f : CNF Nat) : Implicate.Binary (background f) := by
  have h : ∀ r ∈ smallRows f, r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  exact ⟨h,h⟩

private theorem mem_active {f : CNF Nat} {u : Nat} :
    u ∈ CommonQuotient.active (background f) ↔ u ∈ (smallRows f).vars := by
  rw [CommonQuotient.mem_active]
  simp [Unate.names,background,CNF.mem_distinctVars]

def edges (f : CNF Nat) : List Edge :=
  (CommonQuotient.plan (background f)).filter fun e => e.1 != e.2.1

theorem edges_count (f : CNF Nat) : (edges f).length ≤ f.numVars := by
  have inCore : (CommonQuotient.active (background f)).toFinset ⊆ f.vars.toFinset := fun _ h =>
    List.mem_toFinset.mpr (core_subset f (mem_active.mp (List.mem_toFinset.mp h)))
  have count := Finset.card_le_card inCore
  have unique : (CommonQuotient.active (background f)).Nodup := CNF.nodup_distinctVars _
  rw [List.toFinset_card_of_nodup unique] at count
  exact (List.length_filter_le _ _).trans (by simpa only [CommonQuotient.plan,List.length_map,CNF.numVars] using count)

private theorem edge_live {f : CNF Nat} {e : Edge} (used : e ∈ edges f) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 ≠ e.2.1 := by
  obtain ⟨listed,apart⟩ := List.mem_filter.mp used
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp listed
  exact ⟨core_subset f (mem_active.mp hu),core_subset f (mem_active.mp (CommonQuotient.choose_valid (binary f) hu).1),
    by simpa using apart⟩

theorem edge_core_sound {f : CNF Nat} (a : Nat → Bool) (core : (smallRows f).eval a = true) {e : Edge}
    (used : e ∈ edges f) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  let p := background f
  have value := (CommonQuotient.key_exact (binary f) u (CommonQuotient.choose p u).1 (CommonQuotient.choose p u).2).mp
    (CommonQuotient.choose_valid (binary f) hu).2 a (Or.inl core)
  change (a u ^^ a (CommonQuotient.choose p u).1) = (CommonQuotient.choose p u).2
  rw [value]
  cases a (CommonQuotient.choose p u).1 <;> cases (CommonQuotient.choose p u).2 <;> rfl

private theorem edge_sound {f : CNF Nat} (a : Nat → Bool) (model : f.eval a = true) {e : Edge}
    (used : e ∈ edges f) : (a e.1 ^^ a e.2.1) = e.2.2 :=
  edge_core_sound a ((CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)) used

private theorem representative_edge {f : CNF Nat} {u : Nat} (hu : u ∈ CommonQuotient.active (background f))
    (moved : CommonQuotient.representative (background f) u ≠ u) :
    (u,CommonQuotient.choose (background f) u) ∈ edges f :=
  List.mem_filter.mpr ⟨List.mem_map_of_mem hu,by simpa [CommonQuotient.choose] using Ne.symm moved⟩

theorem edge_exists_of_relation {f : CNF Nat} {u v : Nat} {b : Bool}
    (hu : u ∈ (smallRows f).vars) (hv : v ∈ (smallRows f).vars) (apart : u ≠ v)
    (forced : ∀ a, (smallRows f).eval a = true → a u = signedValue (a v) b) : edges f ≠ [] := by
  let p := background f
  have uLive : u ∈ CommonQuotient.active p := mem_active.mpr hu
  have vLive : v ∈ CommonQuotient.active p := mem_active.mpr hv
  have relation := (CommonQuotient.related_exact (binary f) u v).mpr
    ⟨b,fun a h => h.elim (forced a) (forced a)⟩
  have same := (CommonQuotient.representative_same (binary f) uLive vLive).mpr relation
  intro none
  have stays (x : Nat) (hx : x ∈ CommonQuotient.active p) : CommonQuotient.representative p x = x := by
    by_contra moved
    have inEdges := representative_edge hx moved
    rw [none] at inEdges
    exact List.not_mem_nil inEdges
  exact apart ((stays u uLive).symm.trans (same.trans (stays v vLive)))

theorem shared_representative {f : CNF Nat} {u v : Nat} {b : Bool}
    (hu : u ∈ (smallRows f).vars) (hv : v ∈ (smallRows f).vars)
    (forced : ∀ a, (smallRows f).eval a = true → a u = signedValue (a v) b) :
    HornPair.representative f (edges f) u = HornPair.representative f (edges f) v := by
  let p := background f
  have uLive : u ∈ CommonQuotient.active p := mem_active.mpr hu
  have vLive : v ∈ CommonQuotient.active p := mem_active.mpr hv
  have related := (CommonQuotient.related_exact (binary f) u v).mpr
    ⟨b,fun a h => h.elim (forced a) (forced a)⟩
  have shared := (CommonQuotient.representative_same (binary f) uLive vLive).mpr related
  have agrees (x : Nat) (hx : x ∈ CommonQuotient.active p) :
      HornPair.representative f (edges f) x =
        HornPair.representative f (edges f) (CommonQuotient.representative p x) := by
    by_cases same : CommonQuotient.representative p x = x
    · rw [same]
    · exact HornPair.same_representative (representative_edge hx same) (core_subset f (mem_active.mp hx))
  rw [agrees u uLive,agrees v vLive,shared]

def contract (f : CNF Nat) (es : List Edge) : CNF Nat := (HornPair.clean (HornPair.quotientWith f es)).dedup

def prepare (f : CNF Nat) : CNF Nat := contract f (edges f)

theorem prepare_strict {f : CNF Nat} (found : edges f ≠ []) : (prepare f).numVars < f.numVars := by
  obtain ⟨⟨u,v,b⟩,used⟩ := List.exists_mem_of_ne_nil _ found
  obtain ⟨hu,hv,apart⟩ := edge_live used
  have names : (prepare f).vars ⊆ (HornPair.quotientWith f (edges f)).vars := fun _ h =>
    HornPair.clean_names _ (dedup_names _ h)
  exact (vars_bound names).trans_lt (HornPair.quotientWith_strict used hu hv apart)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  refine (PairComponents.Barrier.dedup_sat _).trans ?_
  rw [show (HornPair.clean (HornPair.quotientWith f (edges f))).Satisfiable ↔
      (HornPair.quotientWith f (edges f)).Satisfiable from
    exists_congr (fun a => by rw [HornPair.clean_eval])]
  exact HornPair.quotientWith_sat (fun a model _ used => edge_sound a model used)

theorem prepare_width {f : CNF Nat} {w : Nat} (width : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ prepare f, r.length ≤ w := fun r hr =>
  HornPair.clean_width _ w (HornPair.quotientWith_width f (edges f) w width) r (List.mem_dedup.mp hr)

private theorem prepare_bound {f g : CNF Nat} (h : StateBound f g) :
    StateBound f (prepare g) ∧ (prepare g).Nodup := by
  let raw := HornPair.quotientWith g (edges g)
  have names : (prepare g).vars ⊆ f.vars := fun _ hit =>
    h.names (HornPair.quotientWith_names _ _ (HornPair.clean_names _ (dedup_names _ hit)))
  have clean : (wideRows (HornPair.clean raw)).length ≤ (wideRows raw).length :=
    wide_map _ _ (fun r => (List.dedup_sublist r).length_le)
  have wide : (wideRows (prepare g)).length ≤ (wideRows f).length :=
    (wide_sublist (List.dedup_sublist _)).trans (clean.trans ((wide_quotient g (edges g)).trans h.wide))
  have unique : (prepare g).Nodup := List.nodup_dedup _
  exact ⟨⟨names,wide,canonical_rows names wide unique,prepare_width h.width⟩,unique⟩

def advance (k : Nat) (f : CNF Nat) : CNF Nat :=
  let es := edges f
  if es.isEmpty then SignedLearning.advance k f else contract f es

theorem advance_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g ∧ g.Nodup) :
    StateBound f (advance k g) ∧ (advance k g).Nodup := by
  unfold advance
  dsimp only
  split
  · exact SignedLearning.advance_bound k h
  · exact prepare_bound h.1

theorem advance_rank {k B : Nat} {f : CNF Nat} (inside : (advance k f).length ≤ B)
    (changed : advance k f ≠ f) : SignedLearning.rank B (advance k f) < SignedLearning.rank B f := by
  by_cases empty : (edges f).isEmpty = true
  · simp only [advance,empty,ite_true] at inside changed ⊢
    exact SignedLearning.advance_rank inside changed
  · have ne : edges f ≠ [] := fun eq => empty (by simp [eq])
    simpa only [advance,empty,Bool.false_eq_true,ite_false,prepare] using
      SignedLearning.rank_of_names_drop B (prepare_strict ne)

theorem advance_sat (k : Nat) (f : CNF Nat) : (advance k f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  dsimp only
  split
  · exact SignedLearning.advance_sat k f
  · exact prepare_sat f

theorem advance_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w) (width : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ advance k f, r.length ≤ w := by
  unfold advance
  dsimp only
  split
  · exact SignedLearning.advance_width k two width
  · exact prepare_width width

def saturate (k : Nat) (f : CNF Nat) : CNF Nat :=
  (advance k)^[SignedLearning.fuel f] (SignedLearning.initial k f)

theorem iterate_bound (k n : Nat) (f : CNF Nat) :
    let g := (advance k)^[n] (SignedLearning.initial k f)
    StateBound f g ∧ g.Nodup := by
  induction n with
  | zero => exact SignedLearning.initial_bound k f
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using advance_bound k ih

theorem saturate_fixed (k : Nat) (f : CNF Nat) : advance k (saturate k f) = saturate k f :=
  SignedLearning.stable_with (advance k) (fun h => advance_bound k h) (fun h => advance_rank h)
    (SignedLearning.fuel f) (SignedLearning.initial_bound k f) (SignedLearning.initial_rank k f)

theorem fixed_characterization {k : Nat} {f : CNF Nat} :
    advance k f = f ↔ edges f = [] ∧ SignedLearning.advance k f = f := by
  by_cases empty : edges f = []
  · simp [advance,empty]
  · have test : (edges f).isEmpty = false := Bool.eq_false_iff.mpr (fun h => empty (List.isEmpty_iff.mp h))
    constructor
    · intro same
      have hit : prepare f = f := by simpa only [advance,test,Bool.false_eq_true,ite_false,prepare] using same
      have falls := prepare_strict empty
      rw [hit] at falls
      omega
    · exact fun h => (empty h.1).elim

theorem saturate_sat (k : Nat) (f : CNF Nat) : (saturate k f).Satisfiable ↔ f.Satisfiable := by
  unfold saturate
  generalize SignedLearning.fuel f = n
  induction n with
  | zero => exact (PairComponents.Barrier.dedup_sat _).trans ((FloodClosure.saturate_sat k _).trans
      (PairComponents.Barrier.dedup_sat f))
  | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]

theorem saturate_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ saturate k f, r.length ≤ w := by
  unfold saturate
  generalize SignedLearning.fuel f = n
  induction n with
  | zero =>
    exact fun r hr => FloodClosure.saturate_width k
      (fun q hq => width q (List.mem_dedup.mp hq)) r (List.mem_dedup.mp hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width k two ih

end CanonicalResidual.SemanticSupport.BinaryQuotient
