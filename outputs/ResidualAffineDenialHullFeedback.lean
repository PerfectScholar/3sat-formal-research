import ResidualAffinePreparedDenialTerminal
import ResidualAffineFrameCompactHull
import ResidualAffineReadoutSeparation

namespace CanonicalResidual.AffineDenialHullFeedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope
open AffineSharedElimination.Update (Book prepare)
open scoped List

set_option maxRecDepth 22500
set_option maxHeartbeats 4700000

abbrev Denials := List XORSAT.System
abbrev Agenda := CNF Nat × Denials
abbrev Plan := List (XORSAT.System × Option (CNF Nat))
abbrev Work := Bool × Agenda
abbrev Thin (f : CNF Nat) := ∀ r ∈ f,r.length ≤ 2

def Models (s : Agenda) (a : Nat → Bool) : Prop :=
  s.1.eval a = true ∧ ∀ d ∈ s.2, ¬ d.Holds a

def lower (b : Book) (d : XORSAT.System) : XORSAT.System :=
  (AffineSharedElimination.Update.project b d).map fun r => ⟨Readout.support b.1 r.coeffs,r.rhs⟩

theorem lower_exact {es d : XORSAT.System} (scope : AffineSharedElimination.Update.Covered es d)
    {a : Nat → Bool} (model : es.Holds a) :
    (lower (prepare es) d).Holds a ↔ d.Holds a := by
  rw [← AffineSharedElimination.Update.project_model scope model]
  simp only [lower,AffineSystem.Holds,XORSAT.Dense.Holds,List.forall_mem_map]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  change ((Readout.support (XORSAT.labels es) r.coeffs).map a).sum = r.rhs ↔
    XORSAT.Dense.dot r.coeffs ((XORSAT.labels es).map a) = r.rhs
  rw [Readout.dot_support]

theorem lower_scope (b : Book) (d : XORSAT.System) :
    XORSAT.labels (lower b d) ⊆ b.1 := by
  intro v present
  obtain ⟨e,used,seen⟩ := XORSAT.mem_labels.mp present
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp used
  exact (Readout.support_sublist ..).subset seen

def frame (s : Agenda) : XORSAT.System :=
  AffineFrameConsequences.Compact.build s.1 ++ (XORSAT.labels s.2.flatten).map SeedBinary.visible

theorem frame_model {s : Agenda} (thin : Thin s.1) {a : Nat → Bool}
    (model : s.1.eval a = true) : (frame s).Holds a := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  have first : (AffineFrameConsequences.Compact.build s.1).Holds a := by
    intro e he
    exact AffineFrameConsequences.hull_holds thin model e
      (AffineFrameConsequences.Compact.build_sub thin he)
  refine ⟨first,?_⟩
  intro e he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  change a v + (a v + 0) = false
  cases a v <;> rfl

theorem frame_covers {s : Agenda} {d : XORSAT.System} (used : d ∈ s.2) :
    AffineSharedElimination.Update.Covered (frame s) d := by
  intro e he v hv
  have named : v ∈ XORSAT.labels s.2.flatten :=
    XORSAT.mem_labels.mpr ⟨e,List.mem_flatten.mpr ⟨d,used,he⟩,hv⟩
  exact XORSAT.mem_labels.mpr ⟨SeedBinary.visible v,
    List.mem_append_right _ (List.mem_map_of_mem named),by simp [SeedBinary.visible]⟩

theorem frame_scope {s : Agenda} (thin : Thin s.1) :
    ∀ v ∈ XORSAT.labels (frame s),v ∈ s.1.vars ∨ v ∈ XORSAT.labels s.2.flatten := by
  intro v present
  obtain ⟨e,used,seen⟩ := XORSAT.mem_labels.mp present
  rcases List.mem_append.mp used with hull | pad
  · exact .inl (AffineFrameConsequences.hull_scope s.1
      (AffineFrameConsequences.Compact.build_sub thin hull) seen)
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp pad
    have eq : v = u := by simpa [SeedBinary.visible] using seen
    exact .inr (eq.symm ▸ hu)

def planWith (fn : XORSAT.System → Option (CNF Nat)) (ds : Denials) : Plan :=
  ds.map fun d => (d,fn d)

def pending (p : Plan) : Denials := (p.filter fun x => x.2.isNone).map Prod.fst

def additions (p : Plan) : CNF Nat := AffinePreparedDenialTerminal.packed (p.map Prod.snd)

def consume (f : CNF Nat) (p : Plan) : Agenda := (f ++ additions p,pending p)

theorem pending_mem {ds : Denials} {fn : XORSAT.System → Option (CNF Nat)} {d : XORSAT.System} :
    d ∈ pending (planWith fn ds) ↔ d ∈ ds ∧ fn d = none := by
  constructor
  · intro hd
    obtain ⟨p,hp,atName⟩ := List.mem_map.mp hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    change q = d at atName
    subst q
    exact ⟨hq,Option.isNone_iff_eq_none.mp (List.mem_filter.mp hp).2⟩
  · rintro ⟨hd,none⟩
    exact List.mem_map.mpr ⟨(d,fn d),
      List.mem_filter.mpr ⟨List.mem_map_of_mem hd,by simp [none]⟩,rfl⟩

theorem pending_sublist (fn : XORSAT.System → Option (CNF Nat)) (ds : Denials) :
    pending (planWith fn ds) <+ ds := by
  have sub := (List.filter_sublist (l := planWith fn ds) (p := fun x => x.2.isNone)).map Prod.fst
  simpa [pending,planWith,List.map_map,Function.comp_def] using sub

private theorem additions_mem {p : Plan} {r : Clause Nat} (used : r ∈ additions p) :
    ∃ item ∈ p,∃ out : CNF Nat,item.2 = some out ∧ r ∈ out := by
  obtain ⟨o,ho,hr⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ho
  cases hit : d.2 with
  | none => simp [hit] at hr
  | some out => exact ⟨d,hd,out,hit,by simpa [hit] using hr⟩

private theorem additions_exact {a : Nat → Bool} {p : Plan} :
    (additions p).eval a = true ↔ ∀ item ∈ p,∀ out : CNF Nat,item.2 = some out → out.eval a = true := by
  simp only [additions,AffinePreparedDenialTerminal.packed,CNF.eval_eq_true_iff,
    List.mem_dedup,List.forall_mem_flatMap,List.forall_mem_map]
  refine forall_congr' fun item => forall_congr' fun _ => ?_
  cases item.2 <;> simp

theorem consume_exact {f : CNF Nat} {ds : Denials} {fn : XORSAT.System → Option (CNF Nat)} (a : Nat → Bool)
    (exactness : f.eval a = true → ∀ d ∈ ds,∀ out,fn d = some out →
      (out.eval a = true ↔ ¬ d.Holds a)) :
    Models (consume f (planWith fn ds)) a ↔ Models (f,ds) a := by
  simp only [Models,consume,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨on,compiled⟩,todo⟩
    refine ⟨on,fun d hd => ?_⟩
    cases hit : fn d with
    | none => exact todo d (pending_mem.mpr ⟨hd,hit⟩)
    | some out =>
      exact (exactness on d hd out hit).mp
        (additions_exact.mp compiled (d,fn d) (List.mem_map_of_mem hd) out hit)
  · rintro ⟨on,rows⟩
    refine ⟨⟨on,additions_exact.mpr ?_⟩,fun d hd => rows d (pending_mem.mp hd).1⟩
    intro item hi out yes
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
    exact (exactness on d hd out yes).mpr (rows d hd)

private theorem balance (p : Plan)
    (limit : ∀ item ∈ p, (item.2.getD []).length ≤ 4) :
    (additions p).length + 4 * (pending p).length ≤ 4 * p.length := by
  have h (q : Plan) (within : q ⊆ p) :
      ((q.map Prod.snd).flatMap (fun o => o.getD [])).length + 4 * (pending q).length ≤ 4 * q.length := by
    induction q with
    | nil => simp [pending]
    | cons item q ih =>
      have tail := ih (fun _ used => within (List.mem_cons_of_mem _ used))
      have piece := limit item (within List.mem_cons_self)
      rcases item with ⟨d,o⟩
      cases o <;>
        simp only [pending,List.filter_cons,List.map_cons,List.flatMap_cons,
          List.length_append,Option.getD_none,Option.getD_some,
          Option.isNone_none,Option.isNone_some,ite_true,Bool.false_eq_true,ite_false,
          List.length_cons,List.length_nil,Nat.mul_succ] at tail piece ⊢ <;> omega
  have shrink : (additions p).length ≤ ((p.map Prod.snd).flatMap (fun o => o.getD [])).length :=
    (List.dedup_sublist _).length_le
  exact (Nat.add_le_add_right shrink _).trans (h p (fun _ h => h))

private theorem encode_scope {d : XORSAT.System} {out : CNF Nat}
    (hit : SeedBinary.encode d = some out) :
    ∀ r ∈ out,∀ l ∈ r,l.1 ∈ XORSAT.labels d := by
  unfold SeedBinary.encode at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    simp
  · split at hit
    · obtain rfl := Option.some.inj hit
      intro r hr l hl
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact hv
    · cases hit

def initial (ds : Denials) : Agenda := consume [] (planWith SeedBinary.encode ds)

def roundFn (s : Agenda) (d : XORSAT.System) : Option (CNF Nat) :=
  SeedBinary.encode (lower (prepare (frame s)) d)

def advance (s : Agenda) : Agenda :=
  let book := prepare (frame s)
  consume s.1 (planWith (fun d => SeedBinary.encode (lower book d)) s.2)

theorem initial_exact (ds : Denials) (a : Nat → Bool) :
    Models (initial ds) a ↔ ∀ d ∈ ds, ¬ d.Holds a := by
  refine (consume_exact a (fun _ _ _ _ hit => SeedBinary.encode_exact hit a)).trans ?_
  simp [Models]

theorem advance_exact {s : Agenda} (thin : Thin s.1) (a : Nat → Bool) :
    Models (advance s) a ↔ Models s a := by
  apply consume_exact a
  intro model d hd out hit
  exact (SeedBinary.encode_exact hit a).trans
    (not_congr (lower_exact (frame_covers hd) (frame_model thin model)))

private theorem addition_width (f : XORSAT.System → XORSAT.System) (ds : Denials) :
    Thin (additions (planWith (fun d => SeedBinary.encode (f d)) ds)) := by
  intro r hr
  obtain ⟨item,hi,out,hit,used⟩ := additions_mem hr
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  exact SeedBinary.encode_width hit r used

theorem initial_width (ds : Denials) : Thin (initial ds).1 :=
  addition_width id ds

theorem advance_width {s : Agenda} (thin : Thin s.1) : Thin (advance s).1 := by
  intro r hr
  rcases List.mem_append.mp hr with old | learned
  · exact thin r old
  · exact addition_width (lower (prepare (frame s))) s.2 r learned

private theorem encode_size (d : XORSAT.System) : ((SeedBinary.encode d).getD []).length ≤ 4 := by
  cases hit : SeedBinary.encode d with
  | none => simp
  | some out => exact SeedBinary.encode_count hit

private theorem batch_budget (f : XORSAT.System → XORSAT.System) (ds : Denials) :
    (additions (planWith (fun d => SeedBinary.encode (f d)) ds)).length +
      4 * (pending (planWith (fun d => SeedBinary.encode (f d)) ds)).length ≤ 4 * ds.length := by
  have h := balance (planWith (fun d => SeedBinary.encode (f d)) ds) (fun item hi => by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hi
    exact encode_size (f d))
  simpa only [planWith,List.length_map] using h

def budget (s : Agenda) : Nat := s.1.length + 4 * s.2.length

theorem initial_budget (ds : Denials) : budget (initial ds) ≤ 4 * ds.length :=
  batch_budget id ds

theorem advance_budget (s : Agenda) : budget (advance s) ≤ budget s := by
  have bound := batch_budget (lower (prepare (frame s))) s.2
  change (s.1 ++ additions (planWith (roundFn s) s.2)).length +
    4 * (pending (planWith (roundFn s) s.2)).length ≤ budget s
  rw [List.length_append]
  unfold budget
  change (additions (planWith (roundFn s) s.2)).length +
    4 * (pending (planWith (roundFn s) s.2)).length ≤ 4 * s.2.length at bound
  omega

theorem initial_pending (ds : Denials) : (initial ds).2 <+ ds := pending_sublist _ _

theorem advance_pending (s : Agenda) : (advance s).2 <+ s.2 := pending_sublist _ _

theorem initial_scope (ds : Denials) :
    (initial ds).1.vars ⊆ XORSAT.labels ds.flatten := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨item,hi,out,hit,seen⟩ := additions_mem hr
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp (encode_scope hit r seen (v,b) hl)
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_flatten.mpr ⟨d,hd,he⟩,hv⟩

theorem advance_scope {s : Agenda} (thin : Thin s.1) :
    ∀ v ∈ (advance s).1.vars,v ∈ s.1.vars ∨ v ∈ XORSAT.labels s.2.flatten := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with old | learned
  · exact .inl (CNF.mem_vars.mpr ⟨r,old,b,hl⟩)
  · obtain ⟨item,hi,out,hit,seen⟩ := additions_mem learned
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
    have on : v ∈ XORSAT.labels (lower (prepare (frame s)) d) := encode_scope hit r seen (v,b) hl
    exact frame_scope thin v (lower_scope _ _ on)

#print axioms lower_exact
#print axioms lower_scope
#print axioms frame_model
#print axioms frame_covers
#print axioms frame_scope
#print axioms pending_mem
#print axioms consume_exact
#print axioms initial_exact
#print axioms advance_exact
#print axioms initial_width
#print axioms advance_width
#print axioms initial_budget
#print axioms advance_budget
#print axioms initial_pending
#print axioms advance_pending
#print axioms initial_scope
#print axioms advance_scope

end CanonicalResidual.AffineDenialHullFeedback
