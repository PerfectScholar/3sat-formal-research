import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverRealization

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit Binary)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 1900000
set_option maxRecDepth 4500

def learned (p : Input) : CNF Nat :=
  collect (build (background p)) (catalogue (background p ++ [wide p]).distinctVars) (wide p)

def Countermodel (p : Input) : Prop :=
  ∃ a : Assignment,(background p).eval a = true ∧ (learned p).eval a = true ∧ (wide p).eval a = false

def renamed (d : Clause Nat) : Clause Nat := d.map fun l => (coord l.1,l.2)

def step (i k : Nat) : Clause Nat := [(flag i (k+1),false),(flag i k,true),(trigger k,true)]

def guard (p : Input) (i : Nat) : Clause Nat :=
  renamed (linkAt p i) ++ [(flag i (stages p),true)]

theorem short_entails {p : Input} {d : Clause Nat} (width : d.length ≤ 3)
    (scope : ∀ l ∈ d,l.1 ∈ names p) (holds : BinarySubclause.Entails (background p ++ [wide p]) d)
    {a : Assignment} (base : (background p).eval a = true) (all : (learned p).eval a = true) :
    d.eval a = true := by
  by_cases falsifiable : BinaryClauseMinimum.Falsifiable (background p) d
  · have match_ := (covers_iff (background_thin p) (wide p) d falsifiable).mpr holds
    have inside : d ∈ learned p := List.mem_filter.mpr
      ⟨(catalogue_exact ..).mpr ⟨width,fun l hl => names_exact.mpr (scope l hl)⟩,match_⟩
    exact (CNF.eval_eq_true_iff ..).mp all d inside
  · by_contra off
    exact falsifiable ((BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨a,base,Bool.eq_false_iff.mpr off⟩)

private theorem chosen {p : Input} {a : Assignment} (model : (background p ++ [wide p]).eval a = true) :
    ∃ e ∈ entries p, a (trigger e.2) = true ∧ ∀ l ∈ payload p e,a l.1 = l.2 := by
  obtain ⟨base,on⟩ : (background p).eval a = true ∧ (wide p).eval a = true := by
    simpa [CNF.eval_append,CNF.eval_cons] using model
  exact selected base on

theorem renamed_eval (d : Clause Nat) (a : Assignment) : (renamed d).eval a = d.eval (a ∘ coord) := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨q,hq,on⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact ⟨l,hl,on⟩
  · rintro ⟨l,hl,on⟩
    exact ⟨(coord l.1,l.2),List.mem_map_of_mem hl,on⟩

private theorem samples_accept {p : Input} {e : Entry} (used : e ∈ entries p) :
    p.1.eval (sample e.1) = true := (List.mem_filter.mp (entry_seed used)).2

theorem learned_positive {p : Input} (width : ∀ d ∈ p.1,d.length ≤ 3)
    {a : Assignment} (base : (background p).eval a = true) (all : (learned p).eval a = true) :
    p.1.eval (a ∘ coord) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  rw [← renamed_eval]
  apply short_entails (by simpa [renamed] using width d hd) ?_ ?_ base all
  · intro l hl
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hl
    exact coord_in_names (coord_in_pool (List.mem_append_left _ hd) ho)
  · intro b model
    obtain ⟨e,he,_,values⟩ := chosen model
    have good := (CNF.eval_eq_true_iff ..).mp (samples_accept he) d hd
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp good
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(coord l.1,l.2),List.mem_map_of_mem hl,
      (selected_coord values (coord_in_pool (List.mem_append_left _ hd) hl)).trans on⟩

private theorem step_entails {p : Input} {i k : Nat} (hi : i < p.2.length) (hk : k < stages p) :
    BinarySubclause.Entails (background p ++ [wide p]) (step i k) := by
  intro a model
  obtain ⟨e,_,on,values⟩ := chosen model
  have next := selected_flag values hi (show k+1 ≤ stages p by omega)
  have prev := selected_flag values hi (show k ≤ stages p by omega)
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases off : a (flag i (k+1)) = false
  · exact ⟨(flag i (k+1),false),by simp [step],off⟩
  · have parts := Bool.and_eq_true_iff.mp (next.symm.trans (Bool.eq_true_of_not_eq_false off))
    have lt : e.2 < k+1 := of_decide_eq_true parts.1
    by_cases earlier : e.2 < k
    · have prevOn : a (flag i k) = true := prev.trans (by simp [prefixValue,earlier,parts.2])
      exact ⟨(flag i k,true),by simp [step],prevOn⟩
    · have same : e.2 = k := by omega
      exact ⟨(trigger k,true),by simp [step],by simpa [same] using on⟩

private theorem no_flags {p : Input} {a : Assignment} (base : (background p).eval a = true)
    (all : (learned p).eval a = true) (off : (wide p).eval a = false)
    {i : Nat} (hi : i < p.2.length) (k : Nat) (hk : k ≤ stages p) : a (flag i k) = false := by
  induction k with
  | zero =>
    have yes : Clause.eval a [(flag i 0,false)] = true := short_entails
      (d := [(flag i 0,false)]) (by simp) (by
        intro l hl
        obtain rfl := List.mem_singleton.mp hl
        exact flag_in_names hi (Nat.zero_le _))
      (by
        intro b model
        obtain ⟨e,_,_,values⟩ := chosen model
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(flag i 0,false),by simp,
          (selected_flag values hi (Nat.zero_le _)).trans (by simp [prefixValue])⟩) base all
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain rfl := List.mem_singleton.mp hl
    exact value
  | succ k ih =>
    have live : k < stages p := by omega
    have pos : a (flag i k) = false := ih (by omega)
    have noTrigger : a (trigger k) = false := by
      by_cases used : (trigger k,true) ∈ wide p
      · exact Bool.eq_false_iff.mpr (fun on => Bool.false_ne_true
          (off.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨_,used,on⟩)))
      ·
        -- For each stage k, division by four identifies a seed and a copy.
        have index : k/4 < (seeds p).length := by unfold stages at live; omega
        let e : Entry := ((seeds p)[k/4],k)
        have entry : e ∈ entries p := mem_entries.mpr ⟨k/4,k%4,by simp [e,index],by omega,by dsimp [e]; omega⟩
        exact (used (List.mem_map_of_mem entry)).elim
    have yes := short_entails (d := step i k) (by simp [step]) (by
      intro l hl
      simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact flag_in_names hi (by omega)
      · exact flag_in_names hi (by omega)
      · exact trigger_in_names live) (step_entails hi live) base all
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact value
    · simp [pos] at value
    · simp [noTrigger] at value

theorem learned_links {p : Input} (thin : Binary p.2) {a : Assignment}
    (base : (background p).eval a = true) (all : (learned p).eval a = true) (off : (wide p).eval a = false) :
    p.2.eval (a ∘ coord) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp hd
  have hi : i < p.2.length := (List.getElem?_eq_some_iff.mp index).1
  have link : linkAt p i = d := by simp [linkAt,index]
  have yes := short_entails (d := guard p i) (by have size := thin d hd; simp [guard,renamed,link]; omega) (by
    intro l hl
    rcases List.mem_append.mp hl with occurrence | gate
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp occurrence
      exact coord_in_names (coord_in_pool (List.mem_append_right _ (linkAt_mem hi)) hq)
    · obtain rfl := List.mem_singleton.mp gate
      exact flag_in_names hi le_rfl) (by
    intro b model
    obtain ⟨e,he,_,values⟩ := chosen model
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases linkOK : (linkAt p i).eval (sample e.1) = true
    · obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp linkOK
      exact ⟨(coord l.1,l.2),List.mem_append_left _ (List.mem_map_of_mem hl),
        (selected_coord values (coord_in_pool (List.mem_append_right _ (linkAt_mem hi)) hl)).trans on⟩
    · have value := selected_flag values hi (show stages p ≤ stages p from le_rfl)
      exact ⟨(flag i (stages p),true),List.mem_append_right _ List.mem_cons_self,
        value.trans (by simp [prefixValue,entry_stage he,Bool.eq_false_iff.mpr linkOK])⟩) base all
  obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
  rcases List.mem_append.mp used with occurrence | gate
  · rw [← renamed_eval,← link]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,occurrence,on⟩
  · obtain rfl := List.mem_singleton.mp gate
    rw [no_flags base all off hi (stages p) le_rfl] at on
    contradiction

def needs (p : Input) (v : Nat) : List Nat :=
  if v%3 = 0 then [v/3] else if v%3 = 1 then [] else (linkAt p (Nat.unpair (v/3)).1).map Prod.fst

theorem needs_coord (p : Input) (x : Nat) : needs p (coord x) = [x] := by
  have rem : coord x % 3 = 0 := by unfold coord; omega
  have quo : coord x / 3 = x := by unfold coord; omega
  simp [needs,rem,quo]

theorem needs_flag (p : Input) (i k : Nat) : needs p (flag i k) = (linkAt p i).map Prod.fst := by
  have rem : flag i k % 3 = 2 := by unfold flag; omega
  have quo : flag i k / 3 = Nat.pair i k := by unfold flag; omega
  simp [needs,rem,quo,Nat.unpair_pair]

private theorem needs_length {p : Input} (thin : Binary p.2) (v : Nat) : (needs p v).length ≤ 2 := by
  unfold needs
  split
  · simp
  · split
    · simp
    · let i := (Nat.unpair (v/3)).1
      change ((linkAt p i).map Prod.fst).length ≤ 2
      by_cases hi : i < p.2.length
      · simpa only [List.length_map] using thin _ (linkAt_mem hi)
      · simp [linkAt,List.getElem?_eq_none_iff.mpr (by omega : p.2.length ≤ i)]

private theorem queries_length {p : Input} (thin : Binary p.2) (d : Clause Nat) :
    (d.flatMap fun l => needs p l.1).length ≤ 2*d.length := by
  induction d with
  | nil => simp
  | cons l ls ih =>
    have one := needs_length thin l.1
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem spare (j : Nat) (d : Clause Nat) (width : d.length ≤ 3) :
    ∃ c < 4, trigger (4*j+c) ∉ d.map Prod.fst := by
  by_contra none
  push Not at none
  let copies := (List.range 4).map fun c => trigger (4*j+c)
  have inj : Function.Injective (fun c : Nat => trigger (4*j+c)) := by
    intro a b same
    change trigger (4*j+a) = trigger (4*j+b) at same
    unfold trigger at same
    omega
  have distinct : copies.Nodup := List.nodup_range.map inj
  have sub : copies ⊆ d.map Prod.fst := by
    intro v hv
    obtain ⟨c,used,rfl⟩ := List.mem_map.mp hv
    exact none c (List.mem_range.mp used)
  have tooMany := distinct.length_le_of_subset sub
  simp [copies] at tooMany
  omega

def Positive (f : CNF Nat) : Prop := ∀ d ∈ f, ∀ l ∈ d,l.2 = true

private theorem sample_positive {p : Input} (positive : Positive p.1) {a : Assignment}
    (holds : p.1.eval a = true) (zs : List Nat) (compatible : ∀ u ∈ zs, a u = false) :
    p.1.eval (sample zs) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d used
  obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp holds d used)
  have sign := positive d used l hl
  have skip : l.1 ∉ zs := fun covered => Bool.false_ne_true ((compatible _ covered).symm.trans (on.trans sign))
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [sample,skip,sign]⟩

theorem lifted_model {p : Input} (positive : Positive p.1) (thin : Binary p.2) {a : Assignment}
    (holds : p.1.eval a = true) (links : p.2.eval a = true) :
    (learned p).eval (state p a none) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  have info := List.mem_filter.mp hd
  have scope := (catalogue_exact ..).mp info.1
  let queries := d.flatMap fun l => needs p l.1
  let zs := queries.filter fun x => (pool p).contains x && !a x
  have compatible : ∀ u ∈ zs,a u = false := by
    intro u hu
    simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).2
  have covered : zs ⊆ pool p := by
    intro u hu
    simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).1
  have bound : zs.length ≤ 6 :=
    (List.length_filter_le _ _).trans ((queries_length thin d).trans (by omega : 2*d.length ≤ 6))
  have seed : zs ∈ seeds p := List.mem_filter.mpr
    ⟨(PairProjectionSupport.mem_lists 6 (pool p) zs).mpr ⟨bound,covered⟩,sample_positive positive holds zs compatible⟩
  have agrees (u : Nat) (used : u ∈ queries) (valid : u ∈ pool p) : sample zs u = a u := by
    cases hu : a u
    · have hz : u ∈ zs := List.mem_filter.mpr ⟨used,by simp [valid,hu]⟩
      simp [sample,hz]
    · have hz : u ∉ zs := fun where_ => Bool.false_ne_true ((compatible _ where_).symm.trans hu)
      simp [sample,hz]
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp seed
  obtain ⟨c,hc,fresh⟩ := spare j d scope.1
  let e : Entry := (zs,4*j+c)
  have entry : e ∈ entries p := mem_entries.mpr ⟨j,c,atIndex,hc,rfl⟩
  have equalOn (l : Lit) (hl : l ∈ d) :
      state p (sample zs) (some e.2) l.1 = state p a none l.1 := by
    have q (u : Nat) (found : u ∈ needs p l.1) : u ∈ queries := List.mem_flatMap.mpr ⟨l,hl,found⟩
    rcases names_cases (names_exact.mp (scope.2 l hl)) with ⟨u,hu,name⟩ | ⟨k,_,name⟩ | ⟨i,hi,k,_,name⟩
    · rw [name,state_coord,state_coord]
      exact agrees u (q u (by rw [name,needs_coord]; exact List.mem_cons_self)) hu
    · have different : e.2 ≠ k := by
        intro same
        apply fresh
        change 4*j+c = k at same
        rw [same,← name]
        exact List.mem_map_of_mem hl
      simp [name,state_trigger,different]
    · have hit : (linkAt p i).eval (sample zs) = true := by
        have good := (CNF.eval_eq_true_iff ..).mp links _ (linkAt_mem hi)
        obtain ⟨w,hw,on⟩ := (Clause.eval_eq_true_iff ..).mp good
        have own : w.1 ∈ queries := q _ (by rw [name,needs_flag]; exact List.mem_map_of_mem hw)
        have original := coord_in_pool (List.mem_append_right _ (linkAt_mem hi)) hw
        exact (Clause.eval_eq_true_iff ..).mpr ⟨w,hw,(agrees _ own original).trans on⟩
      simp [name,state_flag,prefixValue,hit]
  have sound := covers_sound (background_thin p) info.2 _ (active_model entry)
  obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp sound
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(equalOn l hl).symm.trans on⟩

theorem countermodel_iff {p : Input} (positive : Positive p.1) (width : ∀ d ∈ p.1,d.length ≤ 3)
    (thin : Binary p.2) : Countermodel p ↔ (p.1 ++ p.2).Satisfiable := by
  constructor
  · rintro ⟨a,base,all,off⟩
    exact ⟨a ∘ coord,by simp [CNF.eval_append,learned_positive width base all,learned_links thin base all off]⟩
  · rintro ⟨a,model⟩
    obtain ⟨holds,links⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
    refine ⟨state p a none,inactive_background p a,lifted_model positive thin holds links,?_⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hl
    simp [state_trigger] at on

theorem no_countermodel_iff (p : Input) : ¬ Countermodel p ↔
    ∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 3 ∧ ∀ l ∈ d,l.1 ∈ (background p ++ [wide p]).distinctVars) ∧
      ∀ a : Assignment,(background p).eval a = true → (g.eval a = true ↔ (wide p).eval a = true) := by
  rw [catalogue_representation (background_thin p)]
  constructor
  · intro no a base
    refine ⟨fun learnedTrue => ?_,?_⟩
    · by_contra off
      exact no ⟨a,base,learnedTrue,Bool.eq_false_iff.mpr off⟩
    · intro on
      have model : (background p ++ [wide p]).eval a = true := by simp [CNF.eval_append,CNF.eval_cons,base,on]
      exact (CNF.eval_eq_true_iff ..).mpr fun d hd =>
        covers_sound (background_thin p) (List.mem_filter.mp hd).2 _ model
  · rintro exact_ ⟨a,base,yes,off⟩
    exact Bool.false_ne_true (off.symm.trans ((exact_ a base).mp yes))

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization
