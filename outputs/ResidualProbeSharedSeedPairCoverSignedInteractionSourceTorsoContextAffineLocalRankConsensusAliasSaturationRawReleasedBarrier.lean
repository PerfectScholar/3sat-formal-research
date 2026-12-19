import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawFirstSteps
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationModelTrace
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CoverEliminate.Order.Interface (Clique clique_blocks_schedule schedule_valid)

set_option maxHeartbeats 800000
attribute [local irreducible] next Alias.find learn ProjectedPins.viable Tables.decide

def hubs : Names := [3,4,6,7]
private def zero : Nat → Bool := fun _ => false

private def permitted (p : Link) : Bool :=
  hubs.contains p.1 && hubs.contains p.2.1 && !p.2.2

private def allOnHubs (tail : CNF Nat) : Prop := ∀ row ∈ tail, ∀ l ∈ row, l.1 ∈ hubs

private structure Invariant (b : Batch) : Prop where
  ready : Ready b
  bound : ∀ v ∈ Closure.names b, v < 8
  models : ∀ a ∈ releasedWords, Model b (List.contains a)
  exterior : ∃ tail, b.1 = SourceControl.star ++ tail ∧ allOnHubs tail ∧ tail.eval zero = true
  choice : one ∈ b.2

private theorem initial : Invariant (SourceControl.concrete true) := by
  have names : (Closure.names (SourceControl.concrete true)).all
      (fun n => Decidable.decide (n < 8)) = true := by decide +kernel
  have classified : SourceControl.joins.all (fun row => row.all (fun l => hubs.contains l.1)) = true := by
    decide +kernel
  exact ⟨(collect_spec (SourceControl.concrete_collected true)).1,
    fun v used => of_decide_eq_true (List.all_eq_true.mp names v used),
    fun _ used => (released_root_word used).1,
    ⟨SourceControl.joins,rfl,fun r hr l hl =>
      List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp classified r hr) l hl),
    by decide +kernel⟩,by decide +kernel⟩

private theorem trace_quiet {b : Batch} (certified : Invariant b) : learn b = [] := by
  by_contra nonempty
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  let v : Fin 8 := ⟨l.1,certified.bound _ (Closure.learned_names certified.ready used)⟩
  have enough : (List.finRange 8).all (fun i => [false,true].all (fun bit =>
      releasedWords.any (fun a => a.contains i.val == !bit))) = true := by decide +kernel
  obtain ⟨a,listed,opposite⟩ := List.any_eq_true.mp (checked_bits (checked_indices enough v) l.2)
  have disagree : a.contains l.1 = !l.2 := beq_iff_eq.mp opposite
  have conflict := (learns_only_fixed (certified.models a listed) used).symm.trans disagree
  cases h : l.2 <;> rw [h] at conflict <;> cases conflict

private theorem trace_alias {b : Batch} {p : Link} (certified : Invariant b)
    (chosen : Alias.find b = some p) : hubs.contains p.1 = true ∧ hubs.contains p.2.1 = true ∧ p.2.2 = false := by
  obtain ⟨u,v⟩ := find_names chosen
  obtain ⟨order,sound⟩ := find_sound certified.ready.1 chosen
  let first : Fin 8 := ⟨p.1,certified.bound _ u⟩
  let second : Fin 8 := ⟨p.2.1,certified.bound _ v⟩
  have enough : (List.finRange 8).all (fun i => (List.finRange 8).all (fun j =>
      [false,true].all (fun bit => if j.val < i.val && !permitted (i.val,j.val,bit)
        then releasedWords.any (fun a =>
          a.contains i.val != SignedPropagationSubstitution.signedValue (a.contains j.val) bit)
        else true))) = true := by decide +kernel
  have allowed : permitted p = true := by
    by_contra no
    have rejected : permitted p = false := Bool.eq_false_iff.mpr no
    have found := checked_bits (checked_indices (checked_indices enough first) second) p.2.2
    have exactFound : releasedWords.any (fun a => a.contains p.1 !=
        SignedPropagationSubstitution.signedValue (a.contains p.2.1) p.2.2) = true := by
      simpa [first,second,order,rejected] using found
    obtain ⟨a,used,different⟩ := List.any_eq_true.mp exactFound
    have eq := sound a.contains (certified.models a used)
    unfold Holds at eq
    rw [eq] at different
    simp at different
  simpa [permitted,Bool.and_eq_true,Bool.not_eq_true,and_assoc] using allowed

private theorem tuple_eq_of_hub {v : Nat} (h : hubs.contains v = true) :
    v = 3 ∨ v = 4 ∨ v = 6 ∨ v = 7 := by
  simpa [hubs,List.contains_iff_mem] using h

private theorem star_rewrite {p : Link} (sourceHub : hubs.contains p.1 = true) :
    SignedPropagationSubstitution.rewrite (substitution p) SourceControl.star = SourceControl.star := by
  rcases tuple_eq_of_hub sourceHub with h | h | h | h <;>
    simp [SourceControl.star,SignedPropagationSubstitution.rewrite,
      SignedPropagationSubstitution.rename,substitution,SignedPropagationSubstitution.signedValue,h,
      SignedPropagationSubstitution.tautology,PropagationRepair.opposite]

private theorem exterior_rewrite {p : Link} {tail : CNF Nat}
    (u : hubs.contains p.1 = true) (v : hubs.contains p.2.1 = true) (flip : p.2.2 = false)
    (within : allOnHubs tail) (model : tail.eval zero = true) :
    let out := SignedPropagationSubstitution.rewrite (substitution p) tail
    SignedPropagationSubstitution.rewrite (substitution p) (SourceControl.star ++ tail) =
      SourceControl.star ++ out ∧ allOnHubs out ∧ out.eval zero = true := by
  constructor
  · simpa only [SignedPropagationSubstitution.rewrite,List.map_append,List.filter_append] using
      congrArg (fun r : CNF Nat => r ++ SignedPropagationSubstitution.rewrite (substitution p) tail) (star_rewrite u)
  · constructor
    · intro row used l hl
      obtain ⟨original,old,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
      obtain ⟨lit,hLit,rfl⟩ := List.mem_map.mp hl
      by_cases touch : lit.1 = p.1
      · simpa [SignedPropagationSubstitution.rename,substitution,touch] using List.contains_iff_mem.mp v
      · simpa [SignedPropagationSubstitution.rename,substitution,touch] using within original old lit hLit
    · have kept : SignedPropagationSubstitution.restore (substitution p) zero = zero := by
        funext x
        by_cases touch : x = p.1 <;>
          simp [SignedPropagationSubstitution.restore,substitution,SignedPropagationSubstitution.signedValue,
            touch,flip,zero]
      rwa [SignedPropagationSubstitution.rewrite_eval,kept]

private def extension (a : Nat → Bool) : Nat → Bool := SourceControl.attached a true false false

private theorem extension_base {tail : CNF Nat} (within : allOnHubs tail)
    (model : tail.eval zero = true) (a : Nat → Bool) :
    (SourceControl.star ++ tail).eval (extension a) = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · simp [SourceControl.star,extension,SourceControl.attached,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval]
  · have same : CNF.eval (extension a) tail = CNF.eval zero tail := by
      apply CNF.eval_congr
      intro name occurs
      obtain ⟨row,hr,bit,used⟩ := CNF.mem_vars.mp occurs
      have present := List.contains_iff_mem.mpr (within row hr (name,bit) used)
      rcases tuple_eq_of_hub present with rfl | rfl | rfl | rfl <;> rfl
    exact same.trans model

private theorem restricts_choice {tail : CNF Nat} {p : Link} (u : hubs.contains p.1 = true)
    (v : hubs.contains p.2.1 = true) (flip : p.2.2 = false)
    (within : allOnHubs tail) (model : tail.eval zero = true) (binary : ProjectedPins.Binary (SourceControl.star ++ tail)) :
    transform (SourceControl.star ++ tail) p one = one := by
  have cScope : one.1 = [0,1,2] := rfl
  have cFeasible : one.2.1 = allStamps [0,1,2] := by decide +kernel
  have outside {v : Nat} (inside : v ∈ one.1) : v ≠ p.1 := by
    intro same
    rw [cScope,same] at inside
    rcases tuple_eq_of_hub u with u' | u' | u' | u' <;> simp [u'] at inside
  have renameScope : one.1.map (fun x => (substitution p x).1) = one.1 := by
    calc
      _ = one.1.map id := List.map_congr_left fun x hx => by simp [substitution,outside hx]
      _ = one.1 := List.map_id _
  have renameRows {pins : Pins} (seen : pins ∈ one.2.1) :
      pins.map (SignedPropagationSubstitution.rename (substitution p)) = pins := by
    have shape : ∃ a, pins = stamp one.1 a :=
      allStamps_shape (ports := one.1) (by decide) ((cScope ▸ cFeasible) ▸ seen)
    obtain ⟨a,rfl⟩ := shape
    calc
      _ = (stamp one.1 a).map id := List.map_congr_left fun l used => by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
        simp [SignedPropagationSubstitution.rename,substitution,
          SignedPropagationSubstitution.signedValue,outside hx]
      _ = stamp one.1 a := List.map_id _
  have allKeep : one.2.1.filter (ProjectedPins.viable (restricted (SourceControl.star ++ tail) p)) =
      one.2.1 := by
    apply List.filter_eq_self.mpr
    intro pins seen
    rw [cFeasible] at seen
    obtain ⟨a,rfl⟩ := allStamps_shape (ports := [0,1,2]) (by decide) seen
    let witness := extension a
    have lo : witness p.1 = false := by
      rcases tuple_eq_of_hub u with h | h | h | h <;> rw [h] <;> rfl
    have hi : witness p.2.1 = false := by
      rcases tuple_eq_of_hub v with h | h | h | h <;> rw [h] <;> rfl
    apply (ProjectedPins.viable_exact (restricted_binary binary p) _).mpr
    refine ⟨witness,(restricted_exact _ _ _).mpr ⟨extension_base within model a,?_⟩,?_⟩
    · simp [Holds,SignedPropagationSubstitution.signedValue,lo,hi,flip]
    · intro l used
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
  have accepting : one.2.1.filter one.2.2.contains = one.2.2 := by decide +kernel
  have keptSubset : one.2.2 ⊆ one.2.1 := by
    intro pins hp
    rw [←accepting] at hp
    exact (List.mem_filter.mp hp).1
  change (one.1.map (fun x => (substitution p x).1),
    (one.2.1.filter (ProjectedPins.viable (restricted (SourceControl.star ++ tail) p))).map _,
    ((one.2.1.filter (ProjectedPins.viable (restricted (SourceControl.star ++ tail) p))).filter one.2.2.contains).map _) =
    one
  rw [renameScope,allKeep,accepting]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · calc
      _ = one.2.1.map id := List.map_congr_left fun _ h => renameRows h
      _ = one.2.1 := List.map_id _
  · calc
      _ = one.2.2.map id := List.map_congr_left fun _ h => renameRows (keptSubset h)
      _ = one.2.2 := List.map_id _

private theorem preserved_next {b after : Batch} (certified : Invariant b) (go : next b = some after) :
    Invariant after := by
  have before := go
  rw [next_empty (trace_quiet certified)] at go
  obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp go
  obtain ⟨u,v,flip⟩ := trace_alias certified chosen
  obtain ⟨tail,base,within,model⟩ := certified.exterior
  have binary := certified.ready.1
  rw [base] at binary
  obtain ⟨eq,within',model'⟩ := exterior_rewrite u v flip within model
  refine ⟨(next_spec certified.ready before).1,fun name h =>
    certified.bound name (next_names_subset before h),
    fun a used => next_preserves_model certified.ready before (certified.models a used),?_,?_⟩
  · refine ⟨_,?_,within',model'⟩
    unfold merge
    rw [base,eq]
  · have same := restricts_choice u v flip within model binary
    change one ∈ b.2.map (transform b.1 p)
    rw [base,←same]
    exact List.mem_map_of_mem certified.choice

private theorem preserved_tick {s : State} (certified : Invariant s.2) : Invariant (tick s).2 := by
  rcases s with ⟨done,b⟩
  cases done
  · cases go : next b with
    | none => simpa [tick,go] using certified
    | some after => simpa [tick,go] using preserved_next certified go
  · exact certified

private theorem closed_invariant {b : Batch} (certified : Invariant b) : Invariant (close b) := by
  unfold close
  have iter (n : Nat) : Invariant (tick^[n] (false,b)).2 := by
    induction n with
    | zero => exact certified
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact preserved_tick ih
  exact iter _

private theorem obstruction_of_star {b : Batch} (held : Nat)
    (frame : ∃ tail, b.1 = SourceControl.star ++ tail) (row : one ∈ b.2) :
    Tables.decide held 2 b = none := by
  obtain ⟨tail,frame⟩ := frame
  let labels : Names := [0,1,2,5]
  have small : Clique (CoverEliminate.Scope.erase (prices (SourceControl.star,[one]))) labels :=
    interface_clique rfl (by simp)
  have subset : CoverEliminate.Scope.erase (prices (SourceControl.star,[one])) ⊆
      CoverEliminate.Scope.erase (prices b) := by
    rw [erase_saved_prices,erase_saved_prices,frame,List.map_append]
    intro ss hs
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · have eq : ss = one.1 := List.mem_singleton.mp h
      exact List.mem_append_right _ (eq.symm ▸ List.mem_map_of_mem row)
  have clique : Clique (CoverEliminate.Scope.erase (prices b)) labels := by
    refine ⟨small.1,?_⟩
    intro x hx y hy
    obtain ⟨ss,used,xy⟩ := small.2 x hx y hy
    exact ⟨ss,subset used,xy⟩
  have decline : CoverEliminate.Order.Interface.schedule held 2 (CoverEliminate.Scope.erase (prices b)) = none := by
    cases h : CoverEliminate.Order.Interface.schedule held 2 (CoverEliminate.Scope.erase (prices b)) with
    | none => rfl
    | some order => exact (clique_blocks_schedule (by decide : 2 + 1 < labels.length)
        clique (schedule_valid h)).elim
  simp only [Tables.decide,blocked_summaries row,CoverEliminate.Order.Interface.solve,decline,Option.bind_none]

private theorem invariant_declines {b : Batch} (held : Nat) (certified : Invariant b) :
    Tables.decide held 2 b = none := by
  obtain ⟨tail,frame,_,_⟩ := certified.exterior
  exact obstruction_of_star held ⟨tail,frame⟩ certified.choice

theorem released_raw_width_two_declines (held : Nat) : attempt 2 8 held 2 (formula true) = none := by
  have middle := preserved_next initial (raw_first_move true)
  have root := invariant_declines held initial
  have merged := invariant_declines held middle
  have final := invariant_declines held (closed_invariant middle)
  have details := replay_at_alias (source_quiet true)
    (raw_alias_found (raw_concrete_collected true)) root merged
  simpa only [attempt,Saturation.attempt,raw_concrete_collected true,Option.bind_some,details.2,mid] using final

theorem released_raw_satisfiable : (formula true).Satisfiable := by
  apply (Raw.decode_sat _).mp
  have original := (released_root_word (a := [0]) (by decide)).1
  exact ((collect_spec (raw_concrete_collected true)).2).mp ⟨_,original⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
