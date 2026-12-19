import ModThreeMixedAbsorptionOrder
import ModThreeMixedPairFeedback

/-! Realize the abstract absorption order by the actual mixed-clause solver.
The tracked model set is the binary context, including its exterior labels. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Order

open Cslib.Logic.PL
open GuardedCoreProjection (Agree)
open Relative.Feedback (State setup absorb)
open BoundaryStates (MajorityClosed)
open BoundedMajorityAbsorption (majority_congr majority_inter)
open PinSummary.ExteriorScope

abbrev Clauses := Finset (Clause Nat)

def root (base : System) (a : Nat → Bool) : Prop := (PairMasks.Contract.core base).eval a = true

def relation (base : System) (c : Clause Nat) := BinaryBankHull.Models (Split.banks base c)

def eligibleSet (base : System) (f : CNF Nat) : Clauses := (f.filter (Split.ready base)).toFinset

def handled (f : CNF Nat) (s : State) : Clauses := f.toFinset \ s.2.toFinset

private abbrev Logical (base : System) := BoundedMajorityAbsorption.Models (root base) (relation base)

structure Realizes (n : Nat) (base : System) (f : CNF Nat) (s : State) : Prop where
  pending : s.2.Sublist f
  storage : s.1.Sublist (setup n base).1
  eligible : handled f s ⊆ eligibleSet base f
  models : ∀ a : Nat → Bool, (context (setup n base) s).eval a = true ↔ Logical base (handled f s) a

theorem eligible_mem {base : System} {f : CNF Nat} {c : Clause Nat} :
    c ∈ eligibleSet base f ↔ c ∈ f ∧ Split.ready base c = true := by
  simp only [eligibleSet,List.mem_toFinset,List.mem_filter]

theorem start_realizes (n : Nat) (base : System) (f : CNF Nat) : Realizes n base f ([],f) := by
  have empty : handled f ([],f) = ∅ := Finset.sdiff_self _
  refine ⟨List.Sublist.refl _,List.nil_sublist _,?_,fun a => ?_⟩
  · rw [empty]
    exact Finset.empty_subset _
  · change CNF.eval a (PairMasks.Contract.core base ++ []) = true ↔ Logical base (handled f ([],f)) a
    simp [empty,BoundedMajorityAbsorption.Models,root]

private theorem context_with_block {n : Nat} {base : System} {f : CNF Nat} {s : State}
    (real : Realizes n base f s) (items : Clauses) (a : Nat → Bool) :
    Logical base (handled f s ∪ items) a ↔
      (context (setup n base) s).eval a = true ∧ ∀ c ∈ items,relation base c a := by
  change BoundedMajorityAbsorption.Models (root base) (relation base) (handled f s ∪ items) a ↔ _
  rw [BoundedMajorityAbsorption.models_union (root base) (relation base)]
  constructor
  · exact fun ⟨h,_,done⟩ => ⟨(real.models a).mpr h,done⟩
  · rintro ⟨h,all⟩
    have tracked := (real.models a).mp h
    exact ⟨tracked,tracked.1,all⟩

private theorem handled_union {f : CNF Nat} {s t : State} {items : Clauses} (sub : s.2.Sublist f)
    (here : ∀ c ∈ items,c ∈ s.2) (drop : ∀ c : Clause Nat,c ∈ t.2 ↔ c ∈ s.2 ∧ c ∉ items) :
    handled f t = handled f s ∪ items := by
  ext c
  simp only [handled,Finset.mem_union,Finset.mem_sdiff,List.mem_toFinset,drop]
  have belongs : c ∈ items → c ∈ f := fun hc => sub.subset (here c hc)
  tauto

private theorem certify_update {n : Nat} {base : System} {f : CNF Nat} {s t : State}
    (real : Realizes n base f s) (items : Clauses) (ready : items ⊆ eligibleSet base f)
    (here : ∀ c ∈ items,c ∈ s.2) (drop : ∀ c : Clause Nat,c ∈ t.2 ↔ c ∈ s.2 ∧ c ∉ items)
    (sub : t.2.Sublist s.2) (store : t.1.Sublist (setup n base).1)
    (eval : ∀ a : Nat → Bool,(context (setup n base) t).eval a = true ↔
      (context (setup n base) s).eval a = true ∧ ∀ c ∈ items,relation base c a)
    (covers : ∀ c ∈ items,∃ packet : Clauses,c ∈ packet ∧ packet ⊆ items ∧ packet.card ≤ 2 ∧
      MajorityClosed (fun a => (context (setup n base) s).eval a = true ∧ ∀ d ∈ packet,relation base d a)) :
    Realizes n base f t ∧ BoundedMajorityAbsorption.Move (root base) (relation base) (eligibleSet base f) 2
      (handled f s) (handled f t) := by
  have union := handled_union real.pending here drop
  have inside : handled f t ⊆ eligibleSet base f := by
    rw [union]
    intro c hc
    exact (Finset.mem_union.mp hc).elim (fun h => real.eligible h) (fun h => ready h)
  refine ⟨⟨sub.trans real.pending,store,inside,fun a => ?_⟩,⟨?_,inside,?_⟩⟩
  · rw [union]
    exact (eval a).trans (context_with_block real items a).symm
  · rw [union]
    exact Finset.subset_union_left
  · intro c hc fresh
    rw [union] at hc
    have onlyNew := (Finset.mem_union.mp hc).resolve_left fresh
    obtain ⟨packet,hp,subPacket,size,good⟩ := covers c onlyNew
    refine ⟨packet,hp,?_,size,(majority_congr (context_with_block real packet)).mpr good⟩
    intro d hd
    have seen := subPacket hd
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · rw [union]
      exact Finset.mem_union_right _ seen
    · intro old
      exact (Finset.mem_sdiff.mp old).2 (List.mem_toFinset.mpr (here d seen))

theorem relative_on_model {g : CNF Nat} {fs : BinaryBankHull.Banks} {a : Nat → Bool} (yes : g.eval a = true) :
    RelativeModels g fs a ↔ BinaryBankHull.Models fs a := by
  constructor
  · rintro ⟨b,_,ok,same⟩
    exact (BinaryBankHull.agrees_on_names same).mp ok
  · exact fun ok => ⟨a,yes,ok,fun _ _ => rfl⟩

theorem projection_closed_iff {g : CNF Nat} {fs : BinaryBankHull.Banks} (thin : ∀ c ∈ g,c.length ≤ 2) :
    MajorityClosed (RelativeModels g fs) ↔ MajorityClosed (fun a => g.eval a = true ∧ BinaryBankHull.Models fs a) := by
  constructor
  · intro h a b c ha hb hc
    have ctx := BinaryCoreSummary.widthTwo_majority g thin a b c ha.1 hb.1 hc.1
    have kept := h a b c ((relative_on_model ha.1).mpr ha.2) ((relative_on_model hb.1).mpr hb.2)
      ((relative_on_model hc.1).mpr hc.2)
    exact ⟨ctx,(relative_on_model ctx).mp kept⟩
  · intro h a b c ha hb hc
    obtain ⟨x,hx,mx,sx⟩ := ha
    obtain ⟨y,hy,my,sy⟩ := hb
    obtain ⟨z,hz,mz,sz⟩ := hc
    obtain ⟨gmaj,mmaj⟩ := h x y z ⟨hx,mx⟩ ⟨hy,my⟩ ⟨hz,mz⟩
    refine ⟨_,gmaj,mmaj,fun i hi => ?_⟩
    change BoundaryStates.majority (x i) (y i) (z i) = BoundaryStates.majority (a i) (b i) (c i)
    rw [sx i hi,sy i hi,sz i hi]

private theorem offer_ready {n : Nat} {base : System} {s : State} {c : Clause Nat} {r : CNF Nat}
    (hit : Relative.Feedback.offer (setup n base) s c = some r) : Split.ready base c = true := by
  unfold Relative.Feedback.offer Relative.plan at hit
  split at hit
  · assumption
  · contradiction

private theorem offer_on_model {n : Nat} {base : System} {s : State} {c : Clause Nat} {r : CNF Nat}
    (store : s.1.Sublist (setup n base).1) (hit : Relative.Feedback.offer (setup n base) s c = some r)
    {a : Nat → Bool} (yes : (context (setup n base) s).eval a = true) : (r.eval a = true ↔ relation base c a) :=
  (Relative.plan_exact (context_width store) hit a).trans (relative_on_model yes)

private theorem single_admissible {n : Nat} {base : System} {s : State} {c : Clause Nat}
    (store : s.1.Sublist (setup n base).1) (ready : Split.ready base c = true) :
    (∃ r,Relative.Feedback.offer (setup n base) s c = some r) ↔
      MajorityClosed (fun a => (context (setup n base) s).eval a = true ∧ relation base c a) :=
  (Relative.plan_iff (g := context (setup n base) s) (base := base) (c := c) (context_width store) ready).trans
    (projection_closed_iff (context_width store))

private theorem pair_size {base : System} {c d : Clause Nat} (hc : Split.ready base c = true)
    (hd : Split.ready base d = true) : (Split.banks base c).length * (Split.banks base d).length ≤ 4 :=
  Nat.mul_le_mul (bins_small hc) (bins_small hd)

private theorem pair_admissible {n : Nat} {base : System} {s : State} {c d : Clause Nat}
    (store : s.1.Sublist (setup n base).1) (hc : Split.ready base c = true) (hd : Split.ready base d = true) :
    (∃ r,PairHull.plan (GuardImplicationTable.build (context (setup n base) s))
      (Split.banks base c) (Split.banks base d) = some r) ↔
      MajorityClosed (fun a => (context (setup n base) s).eval a = true ∧ relation base c a ∧ relation base d a) := by
  have narrow := context_width store
  refine (PairHull.plan_iff (g := context (setup n base) s) (left := Split.banks base c) (right := Split.banks base d)
    narrow (pair_size hc hd) (Split.banks_width base c) (Split.banks_width base d)).trans ?_
  exact (projection_closed_iff narrow).trans (majority_congr fun a => and_congr_right (fun _ => meet_models ..))

private theorem absorb_eval {catalog old extra : CNF Nat} (a : Nat → Bool)
    (fromOld : old ⊆ catalog) (fromExtra : extra ⊆ catalog) :
    (absorb catalog old extra).eval a = true ↔ old.eval a = true ∧ extra.eval a = true := by
  simp only [CNF.eval_eq_true_iff,absorb,List.mem_filter,List.contains_iff_mem,Bool.or_eq_true]
  constructor
  · intro h
    exact ⟨fun r hr => h r ⟨fromOld hr,Or.inl hr⟩,fun r hr => h r ⟨fromExtra hr,Or.inr hr⟩⟩
  · rintro ⟨old,extra⟩ r ⟨_,hr⟩
    exact hr.elim (old r) (extra r)

private theorem context_absorb {n : Nat} {base : System} {s t : State} {extra : CNF Nat}
    (old : s.1.Sublist (setup n base).1) (more : extra ⊆ (setup n base).1)
    (store : t.1 = absorb (setup n base).1 s.1 extra) (a : Nat → Bool) :
    (context (setup n base) t).eval a = true ↔ (context (setup n base) s).eval a = true ∧ extra.eval a = true := by
  change CNF.eval a (PairMasks.Contract.core base ++ t.1) = true ↔
    CNF.eval a (PairMasks.Contract.core base ++ s.1) = true ∧ extra.eval a = true
  simp only [store,CNF.eval_append,Bool.and_eq_true,absorb_eval a old.subset more]
  exact and_assoc.symm

private def singles (n : Nat) (base : System) (s : State) : Clauses :=
  s.2.toFinset.filter fun c => (Relative.Feedback.offer (setup n base) s c).isSome

private theorem singles_mem {n : Nat} {base : System} {s : State} {c : Clause Nat} :
    c ∈ singles n base s ↔ c ∈ s.2 ∧ ∃ r,Relative.Feedback.offer (setup n base) s c = some r := by
  simp only [singles,Finset.mem_filter,List.mem_toFinset,Option.isSome_iff_exists]

private theorem updated_singles {n : Nat} {base : System} {f : CNF Nat} {s : State} (w : Width n base)
    (real : Realizes n base f s) :
    let rs := Relative.Feedback.report (setup n base) s
    let next : State := (absorb (setup n base).1 s.1 (Relative.Feedback.grants rs),Relative.Feedback.pending rs)
    Realizes n base f next ∧ BoundedMajorityAbsorption.Move (root base) (relation base) (eligibleSet base f) 2
      (handled f s) (handled f next) := by
  let p := setup n base
  let rs := Relative.Feedback.report p s
  let next : State := (absorb p.1 s.1 (Relative.Feedback.grants rs),Relative.Feedback.pending rs)
  have goes : Relative.Feedback.grants rs ⊆ p.1 := by
    intro d hd
    obtain ⟨c,_,r,pick,hr⟩ := Relative.Feedback.grants_spec.mp hd
    exact Relative.Feedback.offer_scope w pick hr
  have ready : singles n base s ⊆ eligibleSet base f := by
    intro c hc
    obtain ⟨inside,r,hit⟩ := singles_mem.mp hc
    exact eligible_mem.mpr ⟨real.pending.subset inside,offer_ready hit⟩
  have reduced : ∀ c : Clause Nat,c ∈ next.2 ↔ c ∈ s.2 ∧ c ∉ singles n base s := by
    intro c
    change c ∈ Relative.Feedback.pending (Relative.Feedback.report p s) ↔ _
    rw [Relative.Feedback.pending_spec,singles_mem]
    cases Relative.Feedback.offer p s c <;> simp
  have sub : next.2.Sublist s.2 := by
    change (Relative.Feedback.pending (Relative.Feedback.report p s)).Sublist s.2
    rw [Relative.Feedback.pending_filter]
    exact List.filter_sublist
  have semantics (a : Nat → Bool) (old : (context p s).eval a = true) :
      (Relative.Feedback.grants rs).eval a = true ↔ ∀ c ∈ singles n base s,relation base c a := by
    constructor
    · intro all c hc
      obtain ⟨oldPending,r,hit⟩ := singles_mem.mp hc
      apply (offer_on_model real.storage hit old).mp
      apply (CNF.eval_eq_true_iff ..).mpr
      intro d hd
      exact (CNF.eval_eq_true_iff ..).mp all d (Relative.Feedback.grants_spec.mpr ⟨c,oldPending,r,hit,hd⟩)
    · intro all
      apply (CNF.eval_eq_true_iff ..).mpr
      intro d hd
      obtain ⟨c,hc,r,hit,inRow⟩ := Relative.Feedback.grants_spec.mp hd
      exact (CNF.eval_eq_true_iff ..).mp
        ((offer_on_model real.storage hit old).mpr (all c (singles_mem.mpr ⟨hc,r,hit⟩))) d inRow
  have eval (a : Nat → Bool) : (context p next).eval a = true ↔
      (context p s).eval a = true ∧ ∀ c ∈ singles n base s,relation base c a :=
    (context_absorb real.storage goes rfl a).trans (and_congr_right (semantics a))
  refine certify_update (t := next) real (singles n base s) ready (fun _ hc => (singles_mem.mp hc).1)
    reduced sub List.filter_sublist eval ?_
  intro c hc
  obtain ⟨_,out,hit⟩ := singles_mem.mp hc
  have closed := (single_admissible (c := c) real.storage (offer_ready hit)).mp ⟨out,hit⟩
  refine ⟨{c},Finset.mem_singleton_self c,Finset.singleton_subset_iff.mpr hc,by simp,?_⟩
  have eq (a : Nat → Bool) : ((context p s).eval a = true ∧ relation base c a) ↔
      (context p s).eval a = true ∧ ∀ d ∈ ({c} : Clauses),relation base d a := by
    simp only [Finset.mem_singleton,forall_eq]
  exact (majority_congr eq).mp closed

private theorem all_two (rel : Clause Nat → Prop) (c d : Clause Nat) :
    (∀ r ∈ ({c,d} : Clauses),rel r) ↔ rel c ∧ rel d := by
  simp [Finset.mem_insert,forall_eq_or_imp]

private theorem updated_pair {n : Nat} {base : System} {f : CNF Nat} {s : State} {c d : Clause Nat} {g : CNF Nat}
    (w : Width n base) (real : Realizes n base f s) (hit : select (setup n base) s = some (c,d,g)) :
    Realizes n base f (install (setup n base) s (c,d,g)) ∧
      BoundedMajorityAbsorption.Move (root base) (relation base) (eligibleSet base f) 2
        (handled f s) (handled f (install (setup n base) s (c,d,g))) := by
  let p := setup n base
  let t := install p s (c,d,g)
  let chosen : Clauses := {c,d}
  obtain ⟨cIn,dIn,_,rc,rd,picked⟩ := select_spec hit
  have ready : chosen ⊆ eligibleSet base f := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | other
    · exact eligible_mem.mpr ⟨real.pending.subset cIn,rc⟩
    · obtain rfl := Finset.mem_singleton.mp other
      exact eligible_mem.mpr ⟨real.pending.subset dIn,rd⟩
  have here : ∀ r ∈ chosen,r ∈ s.2 := (all_two (· ∈ s.2) c d).mpr ⟨cIn,dIn⟩
  have remove : ∀ r : Clause Nat,r ∈ t.2 ↔ r ∈ s.2 ∧ r ∉ chosen := by
    intro r
    simp [t,install,chosen,discard_mem,Finset.mem_insert,not_or]
  have meaning (a : Nat → Bool) (prior : (context p s).eval a = true) :
      g.eval a = true ↔ ∀ r ∈ chosen,relation base r a := by
    have proof := PairHull.plan_exact (context_width real.storage) (pair_size rc rd)
      (Split.banks_width base c) (Split.banks_width base d) picked a
    exact proof.trans ((relative_on_model prior).trans
      ((meet_models ..).trans (all_two (fun r => relation base r a) c d).symm))
  have eval (a : Nat → Bool) : (context p t).eval a = true ↔
      (context p s).eval a = true ∧ ∀ r ∈ chosen,relation base r a :=
    (context_absorb real.storage (selected_scope w hit) rfl a).trans (and_congr_right (meaning a))
  refine certify_update (t := t) real chosen ready here remove (install_pending p s _) (install_store p s _) eval ?_
  intro r hr
  have closed := (pair_admissible (c := c) (d := d) real.storage rc rd).mp ⟨g,picked⟩
  refine ⟨chosen,hr,fun _ h => h,Finset.card_le_two,?_⟩
  exact (majority_congr (fun a => and_congr_right fun _ => (all_two (fun d => relation base d a) c d).symm)).mp closed

theorem step_realizes {n : Nat} {base : System} {f : CNF Nat} {s : State} (w : Width n base)
    (real : Realizes n base f s) : Realizes n base f (step (setup n base) s) ∧
      BoundedMajorityAbsorption.Move (root base) (relation base) (eligibleSet base f) 2
        (handled f s) (handled f (step (setup n base) s)) := by
  let p := setup n base
  by_cases single : (Relative.Feedback.pending (Relative.Feedback.report p s)).length < s.2.length
  · have growth : (Relative.Feedback.step p s).2.length < s.2.length := by
      simp only [Relative.Feedback.step,single,ite_true]
    have stage : step p s = (absorb p.1 s.1 (Relative.Feedback.grants (Relative.Feedback.report p s)),
        Relative.Feedback.pending (Relative.Feedback.report p s)) := by
      unfold step
      rw [ite_eq_left growth]
      unfold Relative.Feedback.step
      rw [ite_eq_left single]
    change Realizes n base f (step p s) ∧ BoundedMajorityAbsorption.Move (root base) (relation base)
      (eligibleSet base f) 2 (handled f s) (handled f (step p s))
    rw [stage]
    exact updated_singles w real
  · have fixed : Relative.Feedback.step p s = s := by simp only [Relative.Feedback.step,single,ite_false]
    have no : ¬ (Relative.Feedback.step p s).2.length < s.2.length := by rw [fixed]; exact Nat.lt_irrefl _
    have stage : step p s = pairStep p s := by simp only [step,no,ite_false]
    change _ ∧ BoundedMajorityAbsorption.Move (root base) (relation base) (eligibleSet base f) 2
      (handled f s) (handled f (step p s))
    rw [stage]
    cases h : select p s with
    | none =>
      simpa only [pairStep,h,Option.elim_none] using
        (⟨real,⟨fun _ hz => hz,real.eligible,fun _ hz notIn => (notIn hz).elim⟩⟩ :
          Realizes n base f s ∧ BoundedMajorityAbsorption.Move (root base) (relation base) (eligibleSet base f) 2
            (handled f s) (handled f s))
    | some t =>
      rcases t with ⟨c,d,g⟩
      simpa only [pairStep,h,Option.elim_some] using updated_pair w real h

theorem rounds_realize {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (k : Nat) :
    let s := (step (setup n base))^[k] ([],f)
    Realizes n base f s ∧ BoundedMajorityAbsorption.Reach (root base) (relation base) (eligibleSet base f) 2 (handled f s) := by
  induction k with
  | zero =>
    refine ⟨start_realizes n base f,?_⟩
    simpa only [Function.iterate_zero_apply,handled,Finset.sdiff_self] using
      (BoundedMajorityAbsorption.Reach.start : BoundedMajorityAbsorption.Reach (root base) (relation base)
        (eligibleSet base f) 2 ∅)
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    have upd := step_realizes w ih.1
    exact ⟨upd.1,.advance ih.2 upd.2⟩

theorem realizes_terminal {n : Nat} {base : System} {f : CNF Nat} {s : State}
    (real : Realizes n base f s) (one : Relative.Feedback.step (setup n base) s = s)
    (two : select (setup n base) s = none) :
    BoundedMajorityAbsorption.Terminal (root base) (relation base) (eligibleSet base f) 2 (handled f s) := by
  have maj := BinaryCoreSummary.widthTwo_majority (context (setup n base) s) (context_width real.storage)
  refine ⟨real.eligible,(majority_congr real.models).mp maj,?_⟩
  intro block stays nonempty size closed
  have live (c : Clause Nat) (hc : c ∈ block) : c ∈ s.2 ∧ Split.ready base c = true := by
    obtain ⟨valid,unhandled⟩ := Finset.mem_sdiff.mp (stays hc)
    obtain ⟨orig,can⟩ := eligible_mem.mp valid
    refine ⟨?_,can⟩
    by_contra absent
    exact unhandled (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr orig,fun h => absent (List.mem_toFinset.mp h)⟩)
  have next := (majority_congr (context_with_block real block)).mp closed
  by_cases isOne : block.card = 1
  · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp isOne
    obtain ⟨present,ready⟩ := live c (Finset.mem_singleton_self c)
    have canLearn : MajorityClosed (fun a => (context (setup n base) s).eval a = true ∧ relation base c a) := by
      simpa only [Finset.mem_singleton,forall_eq] using next
    obtain ⟨out,pick⟩ := (single_admissible (c := c) real.storage ready).mpr canLearn
    have no := (Relative.Feedback.step_stuck (setup n base) s).mp one c present
    rw [no] at pick
    contradiction
  · have positive := Finset.card_pos.mpr nonempty
    have isTwo : block.card = 2 := by omega
    obtain ⟨c,d,ne,rfl⟩ := Finset.card_eq_two.mp isTwo
    obtain ⟨pc,rc⟩ := live c (Finset.mem_insert_self _ _)
    obtain ⟨pd,rd⟩ := live d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have eq (a : Nat → Bool) := and_congr_right (fun (_ : (context (setup n base) s).eval a = true) =>
      all_two (fun r => relation base r a) c d)
    obtain ⟨out,pick⟩ := (pair_admissible (c := c) (d := d) real.storage rc rd).mpr ((majority_congr eq).mp next)
    have found := select_finds pc pd ne rc rd pick
    rw [two] at found
    contradiction

theorem close_summary {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) :
    let s := close (setup n base) f
    Realizes n base f s ∧
      BoundedMajorityAbsorption.Reach (root base) (relation base) (eligibleSet base f) 2 (handled f s) ∧
      BoundedMajorityAbsorption.Terminal (root base) (relation base) (eligibleSet base f) 2 (handled f s) := by
  obtain ⟨real,trace⟩ := rounds_realize w f f.length
  obtain ⟨one,two⟩ := close_stuck (setup n base) f
  exact ⟨real,trace,realizes_terminal real one two⟩

theorem greatest_handled {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) {seen : Clauses}
    (reachable : BoundedMajorityAbsorption.Reach (root base) (relation base) (eligibleSet base f) 2 seen) :
    seen ⊆ handled f (close (setup n base) f) :=
  BoundedMajorityAbsorption.reachable_subset_terminal reachable (close_summary w f).2.2

theorem alternative_terminal {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) {seen : Clauses}
    (reachable : BoundedMajorityAbsorption.Reach (root base) (relation base) (eligibleSet base f) 2 seen)
    (fixed : BoundedMajorityAbsorption.Terminal (root base) (relation base) (eligibleSet base f) 2 seen) :
    seen = handled f (close (setup n base) f) :=
  BoundedMajorityAbsorption.terminal_unique reachable (close_summary w f).2.1 fixed (close_summary w f).2.2

theorem stronger_binary_context {base : System} {f g : CNF Nat} {seen : Clauses}
    (thin : ∀ r ∈ g,r.length ≤ 2)
    (reachable : BoundedMajorityAbsorption.Reach (root base) (relation base) (eligibleSet base f) 2 seen) :
    BoundedMajorityAbsorption.Reach (fun a => root base a ∧ g.eval a = true) (relation base)
      (eligibleSet base f) 2 seen := by
  have baseClosed : MajorityClosed (root base) :=
    BinaryCoreSummary.widthTwo_majority (PairMasks.Contract.core base) (PairMasks.Contract.core_width base)
  exact BoundedMajorityAbsorption.strengthen_trace (fun _ h => h.1)
    (majority_inter baseClosed (BinaryCoreSummary.widthTwo_majority g thin)) reachable

private theorem waiting_iff {f : CNF Nat} {s : State} {c : Clause Nat} (sub : s.2.Sublist f) :
    c ∈ s.2 ↔ c ∈ f ∧ c ∉ handled f s := by
  simp only [handled,Finset.mem_sdiff,List.mem_toFinset]
  have original : c ∈ s.2 → c ∈ f := fun h => sub.subset h
  tauto

theorem close_same_clauses {n : Nat} {base : System} {f g : CNF Nat} (w : Width n base) (same : f.toFinset = g.toFinset) :
    let p := setup n base
    let s := close p f
    let t := close p g
    (∀ a : Nat → Bool,(context p s).eval a = true ↔ (context p t).eval a = true) ∧ s.2.toFinset = t.2.toFinset := by
  let p := setup n base
  let s := close p f
  let t := close p g
  have sameMem (c : Clause Nat) : c ∈ f ↔ c ∈ g := by
    rw [← List.mem_toFinset,← List.mem_toFinset,same]
  have equalEligible : eligibleSet base f = eligibleSet base g := by
    ext c
    rw [eligible_mem,eligible_mem,sameMem c]
  obtain ⟨ls,lr,lf⟩ := close_summary w f
  obtain ⟨rs,rr,rf⟩ := close_summary w g
  have rightReach : BoundedMajorityAbsorption.Reach (root base) (relation base) (eligibleSet base f) 2 (handled g t) := by
    rw [equalEligible]
    exact rr
  have rightFixed : BoundedMajorityAbsorption.Terminal (root base) (relation base) (eligibleSet base f) 2 (handled g t) := by
    rw [equalEligible]
    exact rf
  have equalDone := BoundedMajorityAbsorption.terminal_unique lr rightReach lf rightFixed
  refine ⟨fun a => ?_,?_⟩
  · have bridge : Logical base (handled f s) a ↔ Logical base (handled g t) a := by rw [equalDone]
    exact (ls.models a).trans (bridge.trans (rs.models a).symm)
  · ext c
    simp only [List.mem_toFinset]
    rw [waiting_iff ls.pending,waiting_iff rs.pending,sameMem c,equalDone]

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Order
