import ResidualSemanticSupportTwoPortNeutralNative
import ResidualPairProjectionSupportNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PairProjectionSupport (lists mem_lists)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

def Closed (f : CNF Nat) (border inside : Names) : Prop :=
  ∀ r ∈ localRows f inside,∀ l ∈ r,l.1 ∈ inside ∨ l.1 ∈ border

def Pays (f : CNF Nat) (inside : Names) : Prop :=
  ∃ w : Nat → Bool,∀ r ∈ localRows f inside,∃ l ∈ r,l.1 ∈ inside ∧ w l.1 = l.2

def trim (f : CNF Nat) (inside : Names) : CNF Nat :=
  (localRows f inside).map (fun r => r.filter (fun l => inside.contains l.1))

theorem trim_sat {f : CNF Nat} {inside : Names} :
    (trim f inside).Satisfiable ↔ Pays f inside := by
  constructor
  · rintro ⟨w,yes⟩
    refine ⟨w,fun r hr => ?_⟩
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem hr))
    obtain ⟨on,kept⟩ := List.mem_filter.mp hl
    exact ⟨l,on,List.contains_iff_mem.mp kept,value⟩
  · rintro ⟨w,safe⟩
    refine ⟨w,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨r,source,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,insideLit,value⟩ := safe _ source
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr insideLit⟩,value⟩

private theorem lit_in_names {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem trim_names (f : CNF Nat) (inside : Names) : (trim f inside).distinctVars ⊆ inside := by
  intro v seen
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  exact List.contains_iff_mem.mp (List.mem_filter.mp hl).2

theorem trim_count {f : CNF Nat} {inside : Names} {k : Nat} (fit : inside.length ≤ k) :
    (trim f inside).numVars ≤ k := by
  rw [← CNF.length_distinctVars,← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  have sub : (trim f inside).distinctVars.toFinset ⊆ inside.toFinset :=
    fun _ h => List.mem_toFinset.mpr (trim_names f inside (List.mem_toFinset.mp h))
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans fit)

theorem pays_neutral {f : CNF Nat} {inside : Names} (safe : Pays f inside) :
    NeutralFlood.Neutral f inside := by
  rintro a
  obtain ⟨w,works⟩ := safe
  let v (x : Nat) := if x ∈ inside then w x else a x
  refine ⟨v,fun x off => by simp [v,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨l,hl,on,value⟩ := works r hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [v,on] using value⟩

theorem pays_subregion {f : CNF Nat} {border small large : Names} (sub : small ⊆ large)
    (off : ∀ v ∈ large,v ∉ border) (closed : Closed f border small) (paid : Pays f large) :
    Pays f small := by
  obtain ⟨w,safe⟩ := paid
  refine ⟨w,?_⟩
  intro r hr
  obtain ⟨old,x,hx,touch⟩ := mem_local.mp hr
  obtain ⟨l,hl,part,value⟩ := safe r (mem_local.mpr ⟨old,x,hx,sub touch⟩)
  exact ⟨l,hl,(closed r hr l hl).resolve_right (off _ part),value⟩

def grow (f : CNF Nat) (border seen : Names) : Names :=
  let neighbours := (localRows f seen).distinctVars
  f.distinctVars.filter (fun v => seen.contains v || (!border.contains v && neighbours.contains v))

theorem mem_grow {f : CNF Nat} {border seen : Names} {v : Nat} :
    v ∈ grow f border seen ↔ v ∈ f.distinctVars ∧
      (v ∈ seen ∨ (v ∉ border ∧ v ∈ (localRows f seen).distinctVars)) := by
  simp [grow]

private theorem grow_keeps {f : CNF Nat} {border seen : Names} (active : seen ⊆ f.distinctVars) :
    seen ⊆ grow f border seen := fun _ h => mem_grow.mpr ⟨active h,Or.inl h⟩

private theorem grow_within {f : CNF Nat} {border seen inside : Names} (closed : Closed f border inside)
    (sub : seen ⊆ inside) : grow f border seen ⊆ inside := by
  intro v hv
  rcases (mem_grow.mp hv).2 with old | ⟨off,near⟩
  · exact sub old
  · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
    obtain ⟨original,l,lit,hit⟩ := mem_local.mp hr
    exact (closed r (mem_local.mpr ⟨original,l,lit,sub hit⟩) (v,b) hl).resolve_right off

private theorem stable_closed {f : CNF Nat} {border seen : Names} (stable : grow f border seen ⊆ seen) :
    Closed f border seen := by
  intro r hr l hl
  by_cases h : l.1 ∈ border
  · exact Or.inr h
  · exact Or.inl (stable (mem_grow.mpr ⟨lit_in_names (mem_local.mp hr).1 hl,Or.inr ⟨h,lit_in_names hr hl⟩⟩))

private theorem finset_mono {a b : Names} (sub : a ⊆ b) : a.toFinset ⊆ b.toFinset :=
  fun _ used => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp used))


private theorem closed_grow {f : CNF Nat} {border seen : Names}
    (active : seen ⊆ f.distinctVars) (closed : Closed f border seen) : Closed f border (grow f border seen) := by
  exact stable_closed (fun _ hv => grow_keeps active
    (grow_within closed (grow_within closed (fun _ h => h)) hv))

private theorem grow_enough {f : CNF Nat} {border inside : Names} (closed : Closed f border inside)
    (k : Nat) {seen : Names} (sub : seen ⊆ inside) (active : seen ⊆ f.distinctVars)
    (enough : inside.toFinset.card ≤ k + seen.toFinset.card) :
    Closed f border ((grow f border)^[k] seen) := by
  have closedLoop (i : Nat) {start : Names} (live : start ⊆ f.distinctVars) (done : Closed f border start) :
      Closed f border ((grow f border)^[i] start) := by
    induction i generalizing start with
    | zero => exact done
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact ih (fun _ h => (mem_grow.mp h).1) (closed_grow live done)
  induction k generalizing seen with
  | zero =>
    apply stable_closed
    have upper := Finset.card_le_card (finset_mono (grow_within closed sub))
    have same := Finset.eq_of_subset_of_card_le (finset_mono (grow_keeps active))
      (show (grow f border seen).toFinset.card ≤ seen.toFinset.card by omega)
    intro v used
    exact List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr used)
  | succ k ih =>
    by_cases done : Closed f border seen
    · exact closedLoop _ active done
    · have diff : seen.toFinset ≠ (grow f border seen).toFinset := by
        intro same
        apply done
        apply stable_closed
        intro v used
        exact List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr used)
      have increase := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨finset_mono (grow_keeps active),diff⟩)
      rw [Function.iterate_succ_apply]
      exact ih (grow_within closed sub) (fun _ h => (mem_grow.mp h).1) (by omega)

def flood (k : Nat) (f : CNF Nat) (border : Names) (seed : Nat) : Names :=
  (grow f border)^[k] [seed]

theorem flood_bounds {k : Nat} {f : CNF Nat} {border inside : Names} {seed : Nat}
    (closed : Closed f border inside) (start : seed ∈ inside) (active : seed ∈ f.distinctVars)
    (size : inside.length ≤ k) :
    let found := flood k f border seed
    seed ∈ found ∧ found ⊆ inside ∧ found.length ≤ k ∧ Closed f border found := by
  have inv (j : Nat) : let got := flood j f border seed
      seed ∈ got ∧ got ⊆ inside ∧ got ⊆ f.distinctVars ∧ got.Nodup := by
    induction j with
    | zero =>
      exact ⟨by simp [flood],by simpa [flood],by simpa [flood],by simp [flood]⟩
    | succ j ih =>
      have same : flood (j+1) f border seed = grow f border (flood j f border seed) :=
        Function.iterate_succ_apply' (grow f border) j [seed]
      rw [same]
      exact ⟨grow_keeps ih.2.2.1 ih.1,grow_within closed ih.2.1,
        fun _ h => (mem_grow.mp h).1,(CNF.nodup_distinctVars f).filter _⟩
  have state := inv k
  refine ⟨state.1,state.2.1,?_,?_⟩
  · rw [← List.toFinset_card_of_nodup state.2.2.2]
    exact (Finset.card_le_card (finset_mono state.2.1)).trans ((List.toFinset_card_le _).trans size)
  · exact grow_enough closed k (seen := [seed]) (by simpa)
      (by simpa) ((List.toFinset_card_le _).trans (size.trans (Nat.le_add_right ..)))

def layout (k : Nat) (f : CNF Nat) (border inside : Names) : Bool :=
  !inside.isEmpty && decide (inside.length ≤ k) && inside.all (fun v => !border.contains v) &&
    (localRows f inside).all (fun r => r.all (fun l => inside.contains l.1 || border.contains l.1))

theorem layout_exact {k : Nat} {f : CNF Nat} {border inside : Names} :
    layout k f border inside = true ↔ inside ≠ [] ∧ inside.length ≤ k ∧
      (∀ v ∈ inside,v ∉ border) ∧ Closed f border inside := by
  simp [layout,Closed,List.all_eq_true,and_assoc]

def passes (k : Nat) (f : CNF Nat) (border inside : Names) : Bool :=
  layout k f border inside && !Probe.scan k (trim f inside)

theorem passes_exact {k : Nat} {f : CNF Nat} {border inside : Names} :
    passes k f border inside = true ↔ layout k f border inside = true ∧ Pays f inside := by
  rw [passes,Bool.and_eq_true_iff]
  apply and_congr_right
  intro okay
  have fits := trim_count (f := f) (layout_exact.mp okay).2.1
  simpa only [Bool.not_eq_true'] using (TwoTerminal.scan_false_iff_sat fits).trans trim_sat

abbrev Region := Names × Names
abbrev Query := CNF Nat × Region

def offer (k : Nat) (f : CNF Nat) (border : Names) (seed : Nat) : Names :=
  let inside := flood k f border seed
  if passes k f border inside then inside else []

def atBorder (k : Nat) (f : CNF Nat) (border : Names) : List Names :=
  f.distinctVars.map (offer k f border)

def regions (p k : Nat) (f : CNF Nat) : List Names :=
  (lists p f.distinctVars).flatMap (atBorder k f)

def removed (p k : Nat) (f : CNF Nat) : Names := (regions p k f).flatten

def prepare (p k : Nat) (f : CNF Nat) : CNF Nat := outsideRows f (removed p k f)

theorem prepare_exact (p k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (prepare p k f).eval a = true ↔
      ∃ w : Nat → Bool,(∀ v ∉ removed p k f,w v = a v) ∧ f.eval w = true := by
  apply NeutralFlood.erase_batch_exact (regions := regions p k f) _ a
  intro ns h
  obtain ⟨border,_,used⟩ := List.mem_flatMap.mp h
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp used
  by_cases accepted : passes k f border (flood k f border seed) = true
  · simpa [offer,accepted] using pays_neutral (passes_exact.mp accepted).2
  · simp only [offer,ite_eq_right accepted]
    intro a
    refine ⟨a,fun _ _ => rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨_,_,_,impossible⟩ := mem_local.mp used
    exact (List.not_mem_nil impossible).elim

theorem prepare_sat (p k : Nat) (f : CNF Nat) :
    (prepare p k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,yes⟩ := (prepare_exact p k f a).mp model
    exact ⟨w,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(prepare_exact p k f a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem prepare_sublist (p k : Nat) (f : CNF Nat) : (prepare p k f).Sublist f := List.filter_sublist

theorem removed_contains {p k : Nat} {f : CNF Nat} {border inside : Names}
    (listed : border ⊆ f.distinctVars) (ports : border.length ≤ p) (insideLive : inside ⊆ f.distinctVars)
    (size : inside.length ≤ k) (off : ∀ v ∈ inside,v ∉ border)
    (closed : Closed f border inside) (paid : Pays f inside) {seed : Nat} (start : seed ∈ inside) :
    seed ∈ removed p k f := by
  obtain ⟨here,sub,len,done⟩ := flood_bounds closed start (insideLive start) size
  have fit : layout k f border (flood k f border seed) = true := layout_exact.mpr
    ⟨List.ne_nil_of_mem here,len,fun v hv => off v (sub hv),done⟩
  have accepted := passes_exact.mpr ⟨fit,pays_subregion sub off done paid⟩
  have keeps : seed ∈ offer k f border seed := by simpa [offer,accepted] using here
  exact List.mem_flatten.mpr ⟨_,List.mem_flatMap.mpr ⟨border,(mem_lists ..).mpr ⟨ports,listed⟩,
    List.mem_map_of_mem (insideLive start)⟩,keeps⟩

end CanonicalResidual.SemanticSupport.PrivateWitness
