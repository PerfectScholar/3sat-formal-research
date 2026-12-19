import ResidualTwoTerminalEquality

/-! A bounded region with one boundary name can be deleted if both boundary values extend.
    All individually certified interiors can be deleted together, even when they overlap. -/
namespace CanonicalResidual.SemanticSupport.NeutralFlood

open Cslib.Logic.PL
open TwoTerminal (Names Ends touches localRows outsideRows mem_local mem_outside flood)

def Neutral (f : CNF Nat) (inside : Names) : Prop :=
  ∀ a : Nat → Bool, ∃ w : Nat → Bool, (∀ v ∉ inside, w v = a v) ∧ (localRows f inside).eval w = true

theorem neutral_mono {f g : CNF Nat} {inside : Names} (sub : g ⊆ f) (h : Neutral f inside) :
    Neutral g inside := by
  intro a
  obtain ⟨w,agree,model⟩ := h a
  refine ⟨w,agree,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
  obtain ⟨seen,l,hl,hit⟩ := mem_local.mp hr
  exact (CNF.eval_eq_true_iff ..).mp model _ (mem_local.mpr ⟨sub seen,l,hl,hit⟩)

theorem erase_exact {f : CNF Nat} {inside : Names} (h : Neutral f inside) (a : Nat → Bool) :
    (outsideRows f inside).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ inside, w v = a v) ∧ f.eval w = true := by
  have single := TwoTerminal.combine_exact (f := f) (g := []) (inside := inside) a
    ⟨fun _ => h a,fun _ => rfl⟩
  simpa using single

theorem outside_append (f : CNF Nat) (x y : Names) :
    outsideRows (outsideRows f x) y = outsideRows f (x ++ y) := by
  rw [outsideRows,outsideRows,outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  have touch : touches (x ++ y) r = true ↔ touches x r = true ∨ touches y r = true := by
    simp [TwoTerminal.touches_iff,List.mem_append,exists_or, and_or_left]
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_comm.trans (not_or.symm.trans (not_congr touch).symm)

theorem erase_batch_exact {f : CNF Nat} {regions : List Names}
    (safe : ∀ ns ∈ regions, Neutral f ns) (a : Nat → Bool) :
    (outsideRows f regions.flatten).eval a = true ↔
      ∃ w : Nat → Bool, (∀ v ∉ regions.flatten, w v = a v) ∧ f.eval w = true := by
  induction regions generalizing f a with
  | nil =>
    have same : outsideRows f [] = f := by simp [outsideRows,TwoTerminal.touches]
    simp only [List.flatten_nil,same]
    refine ⟨fun ok => ⟨a,fun _ _ => rfl,ok⟩,?_⟩
    rintro ⟨w,agree,ok⟩
    exact (CNF.eval_congr fun v _ => agree v (by simp)).symm.trans ok
  | cons head tail ih =>
    have headSafe := safe head List.mem_cons_self
    have sub : outsideRows f head ⊆ f := fun _ h => (mem_outside.mp h).1
    have restSafe (ns : Names) (hn : ns ∈ tail) : Neutral (outsideRows f head) ns :=
      neutral_mono sub (safe ns (List.mem_cons_of_mem _ hn))
    simp only [List.flatten_cons,← outside_append]
    rw [ih restSafe]
    constructor
    · rintro ⟨b,agreeB,model⟩
      obtain ⟨w,agreeW,valid⟩ := (erase_exact headSafe b).mp model
      exact ⟨w,fun v hv => (agreeW v (fun seen => hv (List.mem_append_left _ seen))).trans
        (agreeB v (fun seen => hv (List.mem_append_right _ seen))),valid⟩
    · rintro ⟨w,agree,model⟩
      let b (v : Nat) := if v ∈ tail.flatten then w v else a v
      refine ⟨b,fun v away => by simp only [b,away,↓reduceIte],(erase_exact headSafe b).mpr ⟨w,?_,model⟩⟩
      intro v off
      by_cases here : v ∈ tail.flatten
      · simp only [b,here,↓reduceIte]
      · simpa only [b,here,↓reduceIte] using agree v (by simp [off,here])

def Fits (k : Nat) (f : CNF Nat) (border : Nat) (inside : Names) : Prop :=
  inside ≠ [] ∧ border ∉ inside ∧ inside.length ≤ k ∧ TwoTerminal.Closed f (border,border) inside

def layout (k : Nat) (f : CNF Nat) (border : Nat) (inside : Names) : Bool :=
  !inside.isEmpty && !inside.contains border && decide (inside.length ≤ k) &&
    (localRows f inside).all (TwoTerminal.insideRow (border,border) inside)

theorem layout_iff (k : Nat) (f : CNF Nat) (border : Nat) (inside : Names) :
    layout k f border inside = true ↔ Fits k f border inside := by
  have closed : (localRows f inside).all (TwoTerminal.insideRow (border,border) inside) = true ↔
      TwoTerminal.Closed f (border,border) inside := by
    simp only [TwoTerminal.Closed,TwoTerminal.insideRow,List.all_eq_true,Bool.or_eq_true,
      List.contains_iff_mem,beq_iff_eq,or_assoc]
  simp [layout,Fits,closed,and_assoc]

def pinned (f : CNF Nat) (border : Nat) (inside : Names) (b : Bool) : CNF Nat :=
  (localRows f inside).restrict border b

private theorem pinned_twice (f : CNF Nat) (border : Nat) (inside : Names) (b : Bool) :
    TwoTerminal.specification f (border,border) inside b b = pinned f border inside b := by
  exact CNF.restrict_eq_self_of_notMem_vars (CNF.notMem_vars_restrict (localRows f inside) border b)

theorem pinned_size {f : CNF Nat} {k border : Nat} {inside : Names}
    (h : Fits k f border inside) (b : Bool) : (pinned f border inside b).numVars ≤ k := by
  have uses := TwoTerminal.specification_vars h.2.2.2 b b
  rw [pinned_twice] at uses
  rw [← CNF.length_distinctVars,← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  exact (Finset.card_le_card (fun _ hv => List.mem_toFinset.mpr (uses (List.mem_toFinset.mp hv)))).trans
    ((List.toFinset_card_le _).trans h.2.2.1)

theorem pinned_extends {f : CNF Nat} {k border : Nat} {inside : Names}
    (h : Fits k f border inside) (a : Nat → Bool) :
    (pinned f border inside (a border)).Satisfiable ↔
      ∃ w : Nat → Bool, (∀ v ∉ inside, w v = a v) ∧ (localRows f inside).eval w = true := by
  constructor
  · rintro ⟨w,model⟩
    let b (v : Nat) := if v ∈ inside then w v else a v
    refine ⟨b,fun v away => by simp [b,away],?_⟩
    rw [pinned,CNF.eval_restrict] at model
    have agrees : ∀ v ∈ (localRows f inside).vars, b v = Function.update w border (a border) v := by
      intro v hv
      obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp hv
      have used : v ∈ inside ∨ v = border ∨ v = border := h.2.2.2 r hr (v,s) hl
      rcases used with within | same | same
      · have away : v ≠ border := fun eq => h.2.1 (eq ▸ within)
        simp [b,within,Function.update_of_ne away]
      · subst v
        simp [b,h.2.1]
      · subst v
        simp [b,h.2.1]
    exact (CNF.eval_congr agrees).trans model
  · rintro ⟨w,agree,model⟩
    refine ⟨w,?_⟩
    rw [pinned,CNF.eval_restrict,← agree border h.2.1,Function.update_eq_self]
    exact model

theorem neutral_iff_pinned {f : CNF Nat} {k border : Nat} {inside : Names}
    (h : Fits k f border inside) :
    Neutral f inside ↔ ∀ b, (pinned f border inside b).Satisfiable :=
  ⟨fun safe b => (pinned_extends h (fun _ => b)).mpr (safe (fun _ => b)),
    fun safe a => (pinned_extends h a).mp (safe (a border))⟩

def passes (k : Nat) (f : CNF Nat) (border : Nat) (inside : Names) : Bool :=
  layout k f border inside &&
    (!Probe.scan k (pinned f border inside false) && !Probe.scan k (pinned f border inside true))

theorem passes_iff (k : Nat) (f : CNF Nat) (border : Nat) (inside : Names) :
    passes k f border inside = true ↔ Fits k f border inside ∧ Neutral f inside := by
  simp only [passes,Bool.and_eq_true,layout_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨good,low,high⟩
    refine ⟨good,(neutral_iff_pinned good).mpr fun b => (TwoTerminal.scan_false_iff_sat
      (pinned_size good b)).mp ?_⟩
    cases b
    · exact low
    · exact high
  · rintro ⟨good,neutral⟩
    have sat (b : Bool) := (TwoTerminal.scan_false_iff_sat (pinned_size good b)).mpr
      ((neutral_iff_pinned good).mp neutral b)
    exact ⟨good,sat false,sat true⟩

def offer (k : Nat) (f : CNF Nat) (p : Ends) : Names :=
  let inside := flood k f (p.1,p.1) p.2
  if passes k f p.1 inside then inside else []

def plans (k : Nat) (f : CNF Nat) : List Names :=
  (TwoTerminal.endpointPairs f.distinctVars).map (offer k f)

def removed (k : Nat) (f : CNF Nat) : Names := (plans k f).flatten

def prepare (k : Nat) (f : CNF Nat) : CNF Nat := outsideRows f (removed k f)

theorem plans_length (k : Nat) (f : CNF Nat) : (plans k f).length = f.numVars ^ 2 := by
  simp [plans,TwoTerminal.endpointPairs,List.length_flatMap,List.map_const',CNF.length_distinctVars,pow_two]

theorem offer_neutral (k : Nat) (f : CNF Nat) (p : Ends) : Neutral f (offer k f p) := by
  unfold offer
  dsimp only
  split
  · exact ((passes_iff ..).mp (by assumption)).2
  · intro a
    exact ⟨a,fun _ _ => rfl,(CNF.eval_eq_true_iff ..).mpr (fun r hr => by
      obtain ⟨_,l,hl,hit⟩ := mem_local.mp hr
      exact (List.not_mem_nil hit).elim)⟩

theorem prepare_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) : (prepare k f).eval a = true ↔
    ∃ w : Nat → Bool, (∀ v ∉ removed k f, w v = a v) ∧ f.eval w = true := by
  apply erase_batch_exact (regions := plans k f) _ a
  intro ns h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact offer_neutral k f p

theorem prepare_sat (k : Nat) (f : CNF Nat) : (prepare k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,ok⟩ := (prepare_exact k f a).mp model
    exact ⟨w,ok⟩
  · rintro ⟨w,model⟩
    exact ⟨w,(prepare_exact k f w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

theorem prepare_sublist (k : Nat) (f : CNF Nat) : (prepare k f).Sublist f := List.filter_sublist

theorem neutral_subregion {f : CNF Nat} {port : Nat} {small large : Names}
    (sub : small ⊆ large) (off : port ∉ large) (closed : TwoTerminal.Closed f (port,port) small)
    (safe : Neutral f large) : Neutral f small := by
  intro a
  obtain ⟨w,agree,holds⟩ := safe a
  let b (v : Nat) := if v ∈ small then w v else a v
  refine ⟨b,fun v hv => by simp [b,hv],?_⟩
  have localAgree : ∀ v ∈ (localRows f small).vars, b v = w v := by
    intro v hv
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp hv
    have atPort : v ∈ small ∨ v = port ∨ v = port := closed r hr (v,s) lit
    rcases atPort with inSmall | same | same
    · simp [b,inSmall]
    · subst v
      simp [b,agree port off]
    · subst v
      simp [b,agree port off]
  rw [CNF.eval_congr localAgree]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨used,l,here,inSmall⟩ := mem_local.mp hr
  exact (CNF.eval_eq_true_iff ..).mp holds _ (mem_local.mpr ⟨used,l,here,sub inSmall⟩)

theorem removed_contains {k : Nat} {f : CNF Nat} {port seed : Nat} {inside : Names}
    (activePort : port ∈ f.distinctVars) (active : inside ⊆ f.distinctVars)
    (fit : Fits k f port inside) (neutral : Neutral f inside) (start : seed ∈ inside) :
    seed ∈ removed k f := by
  have away : seed ≠ port := fun eq => fit.2.1 (eq ▸ start)
  obtain ⟨found,_,off,unique⟩ := TwoTerminal.flood_spec (k := k) (f := f) (border := (port,port))
    (active start) ⟨away,away⟩
  let out := flood k f (port,port) seed
  have within : out ⊆ inside := TwoTerminal.flood_least fit.2.2.2 start
  have outBound : out.length ≤ k := by
    have sub : out.toFinset ⊆ inside.toFinset :=
      fun _ h => List.mem_toFinset.mpr (within (List.mem_toFinset.mp h))
    rw [← List.toFinset_card_of_nodup unique]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans fit.2.2.1)
  have bound : inside.toFinset.card ≤ k + ([seed] : Names).toFinset.card :=
    (List.toFinset_card_le _).trans (by have h := fit.2.2.1; omega)
  have closed : TwoTerminal.Closed f (port,port) out :=
    TwoTerminal.grow_enough fit.2.2.2 k [seed] (by simpa) (by simpa using active start) bound
  have accepted : passes k f port out = true :=
    (passes_iff ..).mpr ⟨⟨List.ne_nil_of_mem found,fun h => (off _ h).1 rfl,outBound,closed⟩,
      neutral_subregion within fit.2.1 closed neutral⟩
  have p : (port,seed) ∈ TwoTerminal.endpointPairs f.distinctVars :=
    List.mem_flatMap.mpr ⟨port,activePort,List.mem_map_of_mem (active start)⟩
  apply List.mem_flatten.mpr
  refine ⟨offer k f (port,seed),List.mem_map_of_mem p,?_⟩
  simpa [offer,accepted,out] using found

end CanonicalResidual.SemanticSupport.NeutralFlood
