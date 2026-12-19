import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusClosure
import ResidualPhaseCommonQuotient

/-! Find a signed equality in the saved reports and identify its endpoints before elimination. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.ProjectionWidth
open SignedPropagationSubstitution (Substitution signedValue)
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1500000

abbrev Link := Nat × Nat × Bool

def Holds (p : Link) (a : Nat → Bool) : Prop := a p.1 = signedValue (a p.2.1) p.2.2

def equation (p : Link) : CNF Nat := CommonQuotient.rows p.1 p.2.1 p.2.2

theorem equation_exact (p : Link) (a : Nat → Bool) : (equation p).eval a = true ↔ Holds p a :=
  CommonQuotient.rows_eval a p.1 p.2.1 p.2.2

def pairs (ns : Names) : List Link :=
  ns.flatMap fun u => (ns.filter (· < u)).flatMap fun v => [(u,v,false),(u,v,true)]

theorem pairs_order {ns : Names} {p : Link} (hp : p ∈ pairs ns) : p.2.1 < p.1 := by
  obtain ⟨u,_,here⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,used⟩ := List.mem_flatMap.mp here
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using used :
      p = (u,v,false) ∨ p = (u,v,true)) with rfl | rfl <;>
    exact of_decide_eq_true (List.mem_filter.mp hv).2

theorem pairs_names {ns : Names} {p : Link} (hp : p ∈ pairs ns) : p.1 ∈ ns ∧ p.2.1 ∈ ns := by
  obtain ⟨u,hu,here⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,used⟩ := List.mem_flatMap.mp here
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using used :
      p = (u,v,false) ∨ p = (u,v,true)) with rfl | rfl <;> exact ⟨hu,(List.mem_filter.mp hv).1⟩

def reads (p : Link) (pins : Pins) (b : Bool) : Bool :=
  pins.contains (p.1,signedValue b p.2.2) && pins.contains (p.2.1,b)

def direct (p : Link) (r : Report) : Bool :=
  r.2.2.all fun pins => reads p pins false || reads p pins true

def entails (base : CNF Nat) (p : Link) : Bool := JointPivot.implies (base,equation p)

theorem entails_exact {base : CNF Nat} (thin : ProjectedPins.Binary base) (p : Link) :
    entails base p = true ↔ ∀ a, base.eval a = true → Holds p a := by
  simp only [entails,JointPivot.implies_spec _ _ thin,equation_exact]

def conditional (batch : Batch) (p : Link) : Bool :=
  entails batch.1 p ||
    batch.2.any fun r => r.2.2.all fun pins => entails (condition batch.1 pins) p

def localPairs (batch : Batch) : List Link := batch.2.flatMap fun r => pairs r.1

def seenDirect (batch : Batch) (p : Link) : Bool := batch.2.any (direct p)

def find (batch : Batch) : Option Link :=
  ((localPairs batch).find? (seenDirect batch)).orElse fun _ =>
    (pairs (Closure.names batch).dedup).find? (conditional batch)

private theorem stamp_value {ns : Names} {a : Nat → Bool} {v : Nat} {b : Bool}
    (h : (v,b) ∈ stamp ns a) : a v = b := by
  obtain ⟨w,_,same⟩ := List.mem_map.mp h
  have key : w = v := congrArg Prod.fst same
  subst w
  exact congrArg Prod.snd same

theorem direct_sound {p : Link} {r : Report} {a : Nat → Bool}
    (hit : direct p r = true) (accepted : stamp r.1 a ∈ r.2.2) : Holds p a := by
  obtain ⟨b,hb⟩ : ∃ b, reads p (stamp r.1 a) b = true := by
    have hitRow := List.all_eq_true.mp hit _ accepted
    simp only [Bool.or_eq_true] at hitRow
    rcases hitRow with low | high
    · exact ⟨false,low⟩
    · exact ⟨true,high⟩
  simp only [reads,Bool.and_eq_true] at hb
  obtain ⟨hu,hv⟩ := hb
  unfold Holds
  rw [stamp_value (List.contains_iff_mem.mp hu),stamp_value (List.contains_iff_mem.mp hv)]

theorem conditional_sound {batch : Batch} {p : Link} {a : Nat → Bool}
    (thin : ProjectedPins.Binary batch.1) (hit : conditional batch p = true)
    (model : Model batch a) : Holds p a := by
  simp only [conditional,Bool.or_eq_true] at hit
  rcases hit with base | shared
  · exact (entails_exact thin p).mp base a model.1
  · obtain ⟨r,hr,proved⟩ := List.any_eq_true.mp shared
    have rule := List.all_eq_true.mp proved _ (model.2 r hr)
    apply (entails_exact (condition_binary thin (stamp r.1 a)) p).mp rule
    exact (condition_exact ..).mpr ⟨model.1,fun l hl => by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      rfl⟩

theorem find_sound {batch : Batch} {p : Link} (thin : ProjectedPins.Binary batch.1)
    (picked : find batch = some p) : p.2.1 < p.1 ∧ ∀ a, Model batch a → Holds p a := by
  cases h : (localPairs batch).find? (seenDirect batch) with
  | none =>
    have found : (pairs (Closure.names batch).dedup).find? (conditional batch) = some p := by
      simpa [find,h] using picked
    exact ⟨pairs_order (List.mem_of_find?_eq_some found),
      fun _ model => conditional_sound thin (List.find?_some found) model⟩
  | some q =>
    have same : q = p := by simpa [find,h] using picked
    subst q
    obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
    have matched : seenDirect batch p = true := List.find?_some h
    obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp matched
    exact ⟨pairs_order hp,fun _ model => direct_sound hit (model.2 t ht)⟩

theorem find_names {batch : Batch} {p : Link} (picked : find batch = some p) :
    p.1 ∈ Closure.names batch ∧ p.2.1 ∈ Closure.names batch := by
  cases h : (localPairs batch).find? (seenDirect batch) with
  | none =>
    have found : (pairs (Closure.names batch).dedup).find? (conditional batch) = some p := by
      simpa [find,h] using picked
    obtain ⟨u,v⟩ := pairs_names (List.mem_of_find?_eq_some found)
    exact ⟨List.mem_dedup.mp u,List.mem_dedup.mp v⟩
  | some q =>
    have same : q = p := by simpa [find,h] using picked
    subst q
    obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
    obtain ⟨u,v⟩ := pairs_names hp
    have live (x : Nat) (hx : x ∈ r.1) : x ∈ Closure.names batch :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,hx⟩)
    exact ⟨live _ u,live _ v⟩

def substitution (p : Link) : Substitution Nat :=
  fun v => if v = p.1 then p.2 else (v,false)

private theorem restores {p : Link} {a : Nat → Bool} (fixed : Holds p a) :
    SignedPropagationSubstitution.restore (substitution p) a = a := by
  funext v
  by_cases h : v = p.1
  · subst v
    simpa [SignedPropagationSubstitution.restore,substitution] using fixed.symm
  · simp [SignedPropagationSubstitution.restore,substitution,signedValue,h]

private theorem restored_holds {p : Link} (apart : p.2.1 ≠ p.1) (a : Nat → Bool) :
    Holds p (SignedPropagationSubstitution.restore (substitution p) a) := by
  simp [Holds,SignedPropagationSubstitution.restore,substitution,signedValue,apart]

def restricted (base : CNF Nat) (p : Link) : CNF Nat := base ++ equation p

theorem restricted_binary {base : CNF Nat} (thin : ProjectedPins.Binary base) (p : Link) :
    ProjectedPins.Binary (restricted base p) := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact thin r old
  · rcases (by simpa only [equation,CommonQuotient.rows,List.mem_cons,List.not_mem_nil,or_false] using new :
        r = [(p.1,false),(p.2.1,!p.2.2)] ∨ r = [(p.1,true),(p.2.1,p.2.2)]) with rfl | rfl <;> simp

theorem restricted_exact (base : CNF Nat) (p : Link) (a : Nat → Bool) :
    (restricted base p).eval a = true ↔ base.eval a = true ∧ Holds p a := by
  simp only [restricted,CNF.eval_append,Bool.and_eq_true,equation_exact]

def transform (base : CNF Nat) (p : Link) (r : Report) : Report :=
  let feasible := r.2.1.filter (ProjectedPins.viable (restricted base p))
  let accept := feasible.filter r.2.2.contains
  (r.1.map (fun v => (substitution p v).1),
    feasible.map (List.map (SignedPropagationSubstitution.rename (substitution p))),
    accept.map (List.map (SignedPropagationSubstitution.rename (substitution p))))

def merge (batch : Batch) (p : Link) : Batch :=
  (SignedPropagationSubstitution.rewrite (substitution p) batch.1,batch.2.map (transform batch.1 p))

private theorem stamp_transport (s : Substitution Nat) (ns : Names) (a : Nat → Bool) :
    (stamp ns (SignedPropagationSubstitution.restore s a)).map (SignedPropagationSubstitution.rename s) = stamp (ns.map fun v => (s v).1) a := by
  simp only [stamp,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro v _
  change ((s v).1,signedValue (signedValue (a (s v).1) (s v).2) (s v).2) = _
  cases (s v).2 <;> cases a (s v).1 <;> rfl

private theorem stamp_of_transport {s : Substitution Nat} {ns : Names} {a b : Nat → Bool}
    (same : stamp (ns.map fun v => (s v).1) a = stamp (ns.map fun v => (s v).1) b) :
    stamp ns (SignedPropagationSubstitution.restore s a) = stamp ns (SignedPropagationSubstitution.restore s b) := by
  apply List.map_congr_left
  intro v hv
  have h : ((s v).1,a (s v).1) ∈ stamp (ns.map fun w => (s w).1) a :=
    List.mem_map_of_mem (List.mem_map_of_mem hv)
  rw [same] at h
  exact congrArg (v,·) (congrArg (signedValue · (s v).2) (stamp_value h).symm)

private theorem old_stamp {base : CNF Nat} {p : Link} {r : Report} {pins : Pins}
    (thin : ProjectedPins.Binary base)
    (table : ∀ q, q ∈ r.2.1 ↔ q ∈ ProjectedPins.projection base r.1)
    (old : pins ∈ r.2.1) (ok : ProjectedPins.viable (restricted base p) pins = true) :
    ∃ b, (restricted base p).eval b = true ∧ pins = stamp r.1 b := by
  obtain ⟨a,_,shape⟩ := (ProjectedPins.projection_exact thin r.1 pins).mp ((table pins).mp old)
  obtain ⟨b,hb,agrees⟩ := (ProjectedPins.viable_exact (restricted_binary thin p) pins).mp ok
  refine ⟨b,hb,shape.trans ?_⟩
  apply List.map_congr_left
  intro v hv
  exact congrArg (v,·) (agrees (v,a v) (shape.symm ▸ List.mem_map_of_mem hv)).symm

private theorem lift_viable {base : CNF Nat} {p : Link} {r : Report} {a : Nat → Bool}
    (thin : ProjectedPins.Binary base) (apart : p.2.1 ≠ p.1)
    (ha : (SignedPropagationSubstitution.rewrite (substitution p) base).eval a = true) :
    ProjectedPins.viable (restricted base p) (stamp r.1 (SignedPropagationSubstitution.restore (substitution p) a)) = true := by
  refine (ProjectedPins.viable_exact (restricted_binary thin p) _).mpr
    ⟨SignedPropagationSubstitution.restore (substitution p) a,?_,?_⟩
  · exact (restricted_exact ..).mpr
      ⟨(SignedPropagationSubstitution.rewrite_eval ..).symm.trans ha,restored_holds apart a⟩
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    rfl

theorem merge_ready {batch : Batch} {p : Link} (ready : Ready batch) (apart : p.2.1 ≠ p.1) :
    Ready (merge batch p) := by
  have thin := SignedPropagationSubstitution.rewrite_width (substitution p) batch.1 2 ready.1
  refine ⟨thin,?_⟩
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨table,_⟩ := ready.2 r hr
  constructor
  · intro q
    change q ∈ (transform batch.1 p r).2.1 ↔
      q ∈ ProjectedPins.projection (SignedPropagationSubstitution.rewrite (substitution p) batch.1)
        (transform batch.1 p r).1
    rw [ProjectedPins.projection_exact thin]
    constructor
    · intro listed
      obtain ⟨pins,hp,rfl⟩ := List.mem_map.mp listed
      obtain ⟨old,ok⟩ := List.mem_filter.mp hp
      obtain ⟨b,hb,rfl⟩ := old_stamp ready.1 table old ok
      obtain ⟨base,h⟩ := (restricted_exact ..).mp hb
      refine ⟨b,?_,?_⟩
      · rwa [SignedPropagationSubstitution.rewrite_eval,restores h]
      · have eq := stamp_transport (substitution p) r.1 b
        rw [restores h] at eq
        exact eq
    · rintro ⟨a,ha,rfl⟩
      let pins := stamp r.1 (SignedPropagationSubstitution.restore (substitution p) a)
      have old := (table pins).mpr ((ProjectedPins.projection_exact ready.1 r.1 _).mpr
        ⟨_,(SignedPropagationSubstitution.rewrite_eval ..).symm.trans ha,rfl⟩)
      exact List.mem_map.mpr ⟨pins,List.mem_filter.mpr ⟨old,lift_viable ready.1 apart ha⟩,
        stamp_transport (substitution p) r.1 a⟩
  · intro q hq
    obtain ⟨pins,hp,rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (List.mem_filter.mp hp).1

private theorem transform_exact {base : CNF Nat} {r : Report} {p : Link} {a : Nat → Bool}
    (thin : ProjectedPins.Binary base) (apart : p.2.1 ≠ p.1)
    (table : ∀ q, q ∈ r.2.1 ↔ q ∈ ProjectedPins.projection base r.1)
    (sub : r.2.2 ⊆ r.2.1)
    (ha : (SignedPropagationSubstitution.rewrite (substitution p) base).eval a = true) :
    stamp (transform base p r).1 a ∈ (transform base p r).2.2 ↔
      stamp r.1 (SignedPropagationSubstitution.restore (substitution p) a) ∈ r.2.2 := by
  constructor
  · intro listed
    obtain ⟨pins,hp,same⟩ := List.mem_map.mp listed
    obtain ⟨viable,accept⟩ := List.mem_filter.mp hp
    obtain ⟨old,ok⟩ := List.mem_filter.mp viable
    obtain ⟨b,hb,shape⟩ := old_stamp thin table old ok
    have h := ((restricted_exact ..).mp hb).2
    have renamed : stamp (transform base p r).1 b = stamp (transform base p r).1 a := by
      rw [shape] at same
      have eq := stamp_transport (substitution p) r.1 b
      rw [restores h] at eq
      exact eq.symm.trans same
    have back := stamp_of_transport (s := substitution p) (ns := r.1) renamed
    rw [restores h,← shape] at back
    rw [← back]
    exact List.contains_iff_mem.mp accept
  · intro accepted
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨sub accepted,lift_viable thin apart ha⟩,List.contains_iff_mem.mpr accepted⟩,
      stamp_transport (substitution p) r.1 a⟩

theorem merge_model {batch : Batch} {p : Link} (ready : Ready batch)
    (apart : p.2.1 ≠ p.1) (a : Nat → Bool) :
    Model (merge batch p) a ↔ Model batch (SignedPropagationSubstitution.restore (substitution p) a) := by
  have base := SignedPropagationSubstitution.rewrite_eval (substitution p) batch.1 a
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨base.symm.trans ha,?_⟩
    intro r hr
    exact (transform_exact ready.1 apart (ready.2 r hr).1 (ready.2 r hr).2 ha).mp
      (h _ (List.mem_map_of_mem hr))
  · rintro ⟨ha,h⟩
    refine ⟨base.trans ha,?_⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact (transform_exact ready.1 apart (ready.2 r hr).1 (ready.2 r hr).2 (base.trans ha)).mpr (h r hr)

theorem merge_exact {batch : Batch} {p : Link} (ready : Ready batch)
    (apart : p.2.1 ≠ p.1) (forced : ∀ a, Model batch a → Holds p a) :
    (∃ a, Model (merge batch p) a) ↔ ∃ a, Model batch a := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(merge_model ready apart a).mp ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(merge_model ready apart a).mpr ?_⟩
    rwa [restores (forced a ha)]

theorem dropped {batch : Batch} {p : Link} (apart : p.2.1 ≠ p.1) :
    p.1 ∉ Closure.names (merge batch p) := by
  have no (u : Nat) : (substitution p u).1 ≠ p.1 := by
    by_cases h : u = p.1
    · simp [substitution,h,apart]
    · simp [substitution,h]
  intro used
  rcases List.mem_append.mp used with base | rows
  · obtain ⟨l,hl,eq⟩ := List.mem_map.mp base
    obtain ⟨r,hr,found⟩ := List.mem_flatten.mp hl
    obtain ⟨prior,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    exact no x.1 eq
  · obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp rows
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,_,eq⟩ := List.mem_map.mp hv
    exact no x eq

def withAlias (held width : Nat) (batch : Batch) : Option Bool :=
  (find batch).bind fun p => Tables.decide held width (merge batch p)

theorem with_alias_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (found : withAlias held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  obtain ⟨p,picked,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨order,sound⟩ := find_sound ready.1 picked
  exact (Tables.decide_exact (merge_ready ready (Nat.ne_of_lt order)) answer).trans
    (merge_exact ready (Nat.ne_of_lt order) sound)

def atClosure (held width : Nat) (batch : Batch) : Option Bool :=
  (Tables.decide held width batch).orElse fun _ => withAlias held width batch

def afterFirst (held width : Nat) (first : Batch) : Option Bool :=
  (Tables.decide held width first).orElse fun _ => atClosure held width (Closure.close first)

def decide (held width : Nat) (batch : Batch) : Option Bool :=
  (Tables.decide held width batch).orElse fun _ => afterFirst held width (compact batch)

theorem at_closure_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (found : atClosure held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases prior : Tables.decide held width batch with
  | none => exact with_alias_exact ready (by simpa [atClosure,prior] using found)
  | some a =>
    have eq : a = b := by simpa [atClosure,prior] using found
    exact eq ▸ Tables.decide_exact ready prior

theorem after_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (found : afterFirst held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases prior : Tables.decide held width batch with
  | none =>
    obtain ⟨next,law,_⟩ := Closure.close_spec ready
    exact (at_closure_exact next (by simpa [afterFirst,prior] using found)).trans law
  | some a =>
    have same : a = b := by simpa [afterFirst,prior] using found
    exact same ▸ Tables.decide_exact ready prior

theorem decide_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (found : decide held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases prior : Tables.decide held width batch with
  | none =>
    obtain ⟨next,law⟩ := compact_spec ready
    exact (after_exact next (by simpa [decide,prior] using found)).trans law
  | some a =>
    have same : a = b := by simpa [decide,prior] using found
    exact same ▸ Tables.decide_exact ready prior

theorem decide_retains {held width : Nat} {batch : Batch} {b : Bool}
    (h : Closure.decide held width batch = some b) : decide held width batch = some b := by
  cases first : Tables.decide held width batch with
  | some a => simpa [Closure.decide,decide,first] using h
  | none =>
    cases second : Tables.decide held width (compact batch) with
    | some a => simpa [Closure.decide,Closure.afterFirst,decide,afterFirst,first,second] using h
    | none =>
      have last : Tables.decide held width (Closure.close (compact batch)) = some b := by
        simpa [Closure.decide,Closure.afterFirst,first,second] using h
      simp [decide,afterFirst,atClosure,first,second,last]

def attempt (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide held width)

theorem attempt_exact {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (found : attempt rankCap phaseCap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ready,law⟩ := collect_spec collected
  exact (decide_exact ready answer).trans law

theorem attempt_retains {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (h : Closure.attempt rankCap phaseCap held width s = some b) :
    attempt rankCap phaseCap held width s = some b := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp h
  simp [attempt,collected,decide_retains answer]

def solveMixed (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineRelativeBasis.solveRank rankCap s).orElse fun _ => attempt rankCap phaseCap held width s

theorem solve_mixed_exact {k cap held width : Nat} {s : Mixed} {b : Bool}
    (found : solveMixed k cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases prior : AffineRelativeBasis.solveRank k s with
  | none => exact attempt_exact (by simpa [solveMixed,prior] using found)
  | some a =>
    have eq : a = b := by simpa [solveMixed,prior] using found
    exact eq ▸ AffineRelativeBasis.solveRank_exact prior

def solveCNF (rankCap phaseCap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Affine.compile f).bind (solveMixed rankCap phaseCap held width)

theorem solve_cnf_exact {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF k cap held width f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_mixed_exact answer).trans (Affine.compile_exact compiled)

def fromSAT (rankCap phaseCap held width cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Horn.fromSAT cap oldCap f).orElse fun _ => solveCNF rankCap phaseCap held width f

theorem from_sat_exact {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : fromSAT k phases held width cap oldCap f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Horn.fromSAT cap oldCap f with
  | none => exact solve_cnf_exact (by simpa [fromSAT,prior] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,prior] using found
    exact eq ▸ Horn.from_sat_exact prior

theorem preserves_answer {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : Closure.fromSAT k phases held width cap oldCap f = some b) :
    fromSAT k phases held width cap oldCap f = some b := by
  cases prior : Horn.fromSAT cap oldCap f with
  | some a => simpa [Closure.fromSAT,fromSAT,prior] using old
  | none =>
    have viaRank : Closure.solveCNF k phases held width f = some b := by
      simpa [Closure.fromSAT,prior] using old
    obtain ⟨s,compiled,priorMixed⟩ := Option.bind_eq_some_iff.mp viaRank
    cases global : AffineRelativeBasis.solveRank k s with
    | some a =>
      have eq : a = b := by simpa [Closure.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,eq]
    | none =>
      have oldLocal : Closure.attempt k phases held width s = some b := by
        simpa [Closure.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,attempt_retains oldLocal]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias

