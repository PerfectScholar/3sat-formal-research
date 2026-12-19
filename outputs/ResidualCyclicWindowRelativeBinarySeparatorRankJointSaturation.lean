import ResidualCyclicWindowRelativeBinarySeparatorRankPairContractionNative

/-! Restart exact unary and two-name projection after each productive reduction. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.JointSaturation

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names bits mem_outside)
open BinaryTorsoPath.TwoCut (Pins valueAt)
open TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open PairContraction (PairQuery Group)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair
  (orderedPairs ordered_mem)

set_option maxRecDepth 13500
set_option maxHeartbeats 2400000

abbrev PairChoice := Pins × List Group

theorem message_scope {p : Pins} {gs : List Group} {r : Clause Nat}
    (row : r ∈ PairContraction.message p gs) {l : Literal Nat} (used : l ∈ r) :
    PairContraction.onPins p l.1 := by
  change r ∈ (bits.filter fun b => valueAt b (PairContraction.combined gs) == some false).map
    (fun b => [(p.1,!b.1),(p.2,!b.2)]) at row
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp row
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem erased_info {q : PairQuery} {gs : List Group} (ok : PairContraction.Valid q gs)
    {v : Nat} (gone : v ∈ PairContraction.erased gs) :
    v ∈ candidates q.1 ∧ ¬ PairContraction.onPins q.2 v := by
  obtain ⟨ns,hs,seen⟩ := List.mem_flatten.mp gone
  obtain ⟨g,used,rfl⟩ := List.mem_map.mp hs
  have active := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp (ok g used).1) seen)
  have scope := (BinaryTorsoPath.TwoCut.hidden_exact (PairContraction.regionQuery q) v).mp active.2
  exact ⟨scope.1,fun h => h.elim scope.2.1 scope.2.2⟩

theorem pair_names {q : PairQuery} {gs : List Group}
    (left : q.2.1 ∈ candidates q.1) (right : q.2.2 ∈ candidates q.1) :
    candidates (PairContraction.replace (q,gs)) ⊆ candidates q.1 := by
  intro v used
  rcases Saturation.mem_names.mp used with ⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩
  · rcases List.mem_append.mp hr with front | rest
    · rcases message_scope front hb with h | h
      · change v = q.2.1 at h
        exact h.symm ▸ left
      · change v = q.2.2 at h
        exact h.symm ▸ right
    · exact Saturation.mem_names.mpr (.inl ⟨r,(mem_outside.mp rest).1,b,hb⟩)
  · exact Saturation.mem_names.mpr (.inr ⟨e,(List.mem_filter.mp he).1,hv⟩)

theorem pair_absent {q : PairQuery} {gs : List Group} (ok : PairContraction.Valid q gs)
    {v : Nat} (gone : v ∈ PairContraction.erased gs) :
    v ∉ candidates (PairContraction.replace (q,gs)) := by
  intro used
  rcases Saturation.mem_names.mp used with ⟨r,hr,b,hb⟩ | ⟨e,he,hv⟩
  · rcases List.mem_append.mp hr with front | rest
    · exact (erased_info ok gone).2 (message_scope front hb)
    · exact (mem_outside.mp rest).2 (v,b) hb gone
  · have hit : e.vars.any (PairContraction.erased gs).contains = true :=
      List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr gone⟩
    have keep := (List.mem_filter.mp he).2
    simp [hit] at keep

theorem pair_decreases {q : PairQuery} {gs : List Group}
    (left : q.2.1 ∈ candidates q.1) (right : q.2.2 ∈ candidates q.1)
    (ok : PairContraction.Valid q gs) (work : gs ≠ []) :
    (candidates (PairContraction.replace (q,gs))).length < (candidates q.1).length := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ work
  obtain ⟨v,active,eq⟩ := Blocks.block_cases (discover_mem.mp (ok g hg).1)
  have gone : v ∈ PairContraction.erased gs :=
    List.mem_flatten.mpr ⟨g.1,List.mem_map_of_mem hg,eq ▸ seed_hit active⟩
  have unique : (v :: candidates (PairContraction.replace (q,gs))).Nodup :=
    List.nodup_cons.mpr ⟨pair_absent ok gone,CNF.nodup_distinctVars _⟩
  apply unique.length_le_of_subset
  intro x used
  rcases List.mem_cons.mp used with rfl | kept
  · exact (erased_info ok gone).1
  · exact pair_names left right kept

theorem pair_projection {q : PairQuery} {gs : List Group} (ok : PairContraction.Valid q gs) (a : Nat → Bool) :
    Model (PairContraction.replace (q,gs)) a ↔
      ∃ b,Model q.1 b ∧ ∀ v ∈ candidates (PairContraction.replace (q,gs)),b v = a v := by
  constructor
  · intro model
    obtain ⟨b,holds,agrees⟩ := (PairContraction.replace_exact ok a).mp model
    exact ⟨b,holds,fun v used => agrees v (fun gone => pair_absent ok gone used)⟩
  · rintro ⟨b,holds,agrees⟩
    have witness := (PairContraction.replace_exact ok b).mpr ⟨b,holds,fun _ _ => rfl⟩
    exact (Saturation.model_agrees agrees).mp witness

def offer (cap : Nat) (q : PairQuery) : Option PairChoice :=
  let groups := PairContraction.selected cap q
  if groups.isEmpty then none else some (q.2,groups)

def pairPick (cap : Nat) (start cur : State) : Option PairChoice :=
  (orderedPairs (Saturation.eligible start cur)).findSome? fun p => offer cap (cur,p)

theorem pair_none_iff {cap : Nat} {start cur : State} :
    pairPick cap start cur = none ↔
      ∀ p ∈ orderedPairs (Saturation.eligible start cur),PairContraction.selected cap (cur,p) = [] := by
  rw [pairPick,List.findSome?_eq_none_iff]
  simp [offer]

theorem pair_pick_spec {cap : Nat} {start cur : State} {p : PairChoice} (found : pairPick cap start cur = some p) :
    p.1 ∈ orderedPairs (Saturation.eligible start cur) ∧
      p.2 = PairContraction.selected cap (cur,p.1) ∧ p.2 ≠ [] := by
  obtain ⟨ps,used,hit⟩ := List.exists_of_findSome?_eq_some found
  by_cases no : (PairContraction.selected cap (cur,ps)).isEmpty = true
  · simp [offer,no] at hit
  · have same : (ps,PairContraction.selected cap (cur,ps)) = p := by simpa [offer,no] using hit
    subst p
    exact ⟨used,rfl,fun eq => no (List.isEmpty_iff.mpr eq)⟩

def next (cap : Nat) (start cur : State) : Option State :=
  match Saturation.pick cap start cur with
  | some p => some (SeparatorRank.replace ((cur,p.1),p.2))
  | none => (pairPick cap start cur).map fun p => PairContraction.replace ((cur,p.1),p.2)

def step (cap : Nat) (start cur : State) : State := (next cap start cur).getD cur

def tick (cap : Nat) (start : State) (status : Saturation.Snapshot) : Saturation.Snapshot :=
  if status.1 then status else (next cap start status.2).elim (true,status.2) (fun s => (false,s))

def run (cap : Nat) (s : State) : State :=
  ((candidates s).foldl (fun status _ => tick cap s status) (false,s)).2

theorem next_none_iff {cap : Nat} {start cur : State} :
    next cap start cur = none ↔ Saturation.pick cap start cur = none ∧ pairPick cap start cur = none := by
  cases h : Saturation.pick cap start cur with
  | none => cases k : pairPick cap start cur <;> simp [next,h,k]
  | some p => simp [next,h]

theorem next_spec {cap : Nat} {start cur t : State} (found : next cap start cur = some t) :
    (∃ p,Saturation.pick cap start cur = some p ∧ t = SeparatorRank.replace ((cur,p.1),p.2)) ∨
    (∃ p,pairPick cap start cur = some p ∧ t = PairContraction.replace ((cur,p.1),p.2)) := by
  cases h : Saturation.pick cap start cur with
  | none =>
    cases k : pairPick cap start cur with
    | none => simp [next,h,k] at found
    | some p => exact .inr ⟨p,rfl,(by simpa [next,h,k] using found.symm)⟩
  | some p => exact .inl ⟨p,rfl,(by simpa [next,h] using found.symm)⟩

structure Reduction (s t : State) : Prop where
  subset : candidates t ⊆ candidates s
  smaller : (candidates t).length < (candidates s).length
  exactModel : ∀ a,Model t a ↔ ∃ b,Model s b ∧ ∀ v ∈ candidates t,b v = a v
  narrow : Small s.2 → Small t.2

theorem next_reduction {cap : Nat} {start cur t : State} (found : next cap start cur = some t) :
    Reduction cur t := by
  rcases next_spec found with ⟨p,h,rfl⟩ | ⟨p,h,rfl⟩
  · obtain ⟨used,eq,work⟩ := Saturation.pick_spec h
    have root := (Saturation.mem_eligible.mp used).2
    rw [eq]
    let ok := selected_valid cap (cur,p.1)
    exact ⟨Saturation.replace_names root,Saturation.replace_decreases root ok (eq ▸ work),
      Saturation.replace_projection ok,fun small => replace_width small _⟩
  · obtain ⟨used,eq,work⟩ := pair_pick_spec h
    obtain ⟨hx,hy,_⟩ := ordered_mem.mp used
    have x := (Saturation.mem_eligible.mp hx).2
    have y := (Saturation.mem_eligible.mp hy).2
    rw [eq]
    let ok := PairContraction.selected_valid cap (cur,p.1)
    exact ⟨pair_names x y,pair_decreases x y ok (eq ▸ work),pair_projection ok,fun width => PairContraction.replace_width (q := (cur,p.1)) width⟩

theorem step_names (cap : Nat) (start cur : State) :
    candidates (step cap start cur) ⊆ candidates cur := by
  cases found : next cap start cur with
  | none => simp [step,found]
  | some t => simpa only [step,found,Option.getD_some] using (next_reduction found).subset

theorem step_exact (cap : Nat) (start cur : State) (a : Nat → Bool) :
    Model (step cap start cur) a ↔ ∃ b,Model cur b ∧ ∀ v ∈ candidates (step cap start cur),b v = a v := by
  cases found : next cap start cur with
  | none =>
    simp only [step,found,Option.getD_none]
    exact ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,fun ⟨b,h,eq⟩ => (Saturation.model_agrees eq).mp h⟩
  | some t => simpa only [step,found,Option.getD_some] using (next_reduction found).exactModel a

private theorem step_width {cap : Nat} {start cur : State} (width : Small cur.2) :
    Small (step cap start cur).2 := by
  cases found : next cap start cur with
  | none => simpa only [step,found,Option.getD_none] using width
  | some t => simpa only [step,found,Option.getD_some] using (next_reduction found).narrow width

private theorem tick_flag {cap : Nat} {start : State} (status : Saturation.Snapshot)
    (valid : status.1 = true → next cap start status.2 = none) :
    (tick cap start status).1 = true → next cap start (tick cap start status).2 = none := by
  rcases status with ⟨done,cur⟩
  cases done
  · cases h : next cap start cur <;> simp [tick,h]
  · simpa [tick] using valid

private theorem tick_step {cap : Nat} {start : State} (status : Saturation.Snapshot)
    (valid : status.1 = true → next cap start status.2 = none) :
    (tick cap start status).2 = step cap start status.2 := by
  rcases status with ⟨done,cur⟩
  cases done
  · cases h : next cap start cur <;> simp [tick,step,h]
  · have h := valid rfl
    simp [tick,step,h]

private theorem fold_state {cap : Nat} {start : State} (xs : Names) (s : Saturation.Snapshot)
    (valid : s.1 = true → next cap start s.2 = none) :
    (xs.foldl (fun status _ => tick cap start status) s).2 =
      (step cap start)^[xs.length] s.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    rw [List.foldl_cons,List.length_cons,Function.iterate_succ_apply,ih _ (tick_flag s valid),tick_step s valid]

theorem run_projection (cap : Nat) (s : State) :
    run cap s = (step cap s)^[(candidates s).length] s :=
  fold_state (candidates s) (false,s) (by simp)

theorem run_fixed (cap : Nat) (s : State) : next cap s (run cap s) = none := by
  have bounded (n : Nat) (cur : State) (fuel : (candidates cur).length ≤ n) :
      next cap s ((step cap s)^[n] cur) = none := by
    induction n generalizing cur with
    | zero =>
      cases h : next cap s cur with
      | none => exact h
      | some t => have strict := (next_reduction h).smaller; omega
    | succ n ih =>
      cases h : next cap s cur with
      | none =>
        have same : step cap s cur = cur := by simp [step,h]
        simpa only [Function.iterate_fixed same] using h
      | some t =>
        have smaller := (next_reduction h).smaller
        rw [Function.iterate_succ_apply]
        exact ih (step cap s cur) (by simpa only [step,h,Option.getD_some] using (show (candidates t).length ≤ n by omega))
  rw [run_projection]
  exact bounded _ s le_rfl

theorem run_names (cap : Nat) (s : State) : candidates (run cap s) ⊆ candidates s := by
  rw [run_projection]
  generalize (candidates s).length = n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => ih (step_names cap s _ h)

theorem run_irreducible (cap : Nat) (s : State) :
    (∀ v ∈ candidates (run cap s),selected cap (run cap s,v) = []) ∧
    (∀ p ∈ orderedPairs (candidates (run cap s)),PairContraction.selected cap (run cap s,p) = []) := by
  obtain ⟨unary,pairs⟩ := next_none_iff.mp (run_fixed cap s)
  have eligible {x} (h : x ∈ candidates (run cap s)) : x ∈ Saturation.eligible s (run cap s) :=
    Saturation.mem_eligible.mpr ⟨run_names cap s h,h⟩
  refine ⟨fun v used => Saturation.pick_none_iff.mp unary v (eligible used),?_⟩
  intro p used
  obtain ⟨hx,hy,lt⟩ := ordered_mem.mp used
  exact pair_none_iff.mp pairs p (ordered_mem.mpr ⟨eligible hx,eligible hy,lt⟩)

theorem run_exact (cap : Nat) (s : State) (a : Nat → Bool) :
    Model (run cap s) a ↔ ∃ b,Model s b ∧ ∀ v ∈ candidates (run cap s),b v = a v := by
  rw [run_projection]
  generalize (candidates s).length = n
  induction n generalizing a with
  | zero => exact ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,fun ⟨b,h,eq⟩ => (Saturation.model_agrees eq).mp h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro holds
      obtain ⟨b,model,same⟩ := (step_exact cap s _ a).mp holds
      obtain ⟨c,source,agrees⟩ := (ih b).mp model
      exact ⟨c,source,fun v hv => (agrees v (step_names cap s _ hv)).trans (same v hv)⟩
    · rintro ⟨b,source,agrees⟩
      have model := (ih b).mpr ⟨b,source,fun _ _ => rfl⟩
      exact (step_exact cap s _ a).mpr ⟨b,model,agrees⟩

theorem run_sat (cap : Nat) (s : State) : Satisfiable (run cap s) ↔ Satisfiable s := by
  exact ⟨fun ⟨a,holds⟩ => let ⟨b,model,_⟩ := (run_exact cap s a).mp holds; ⟨b,model⟩,
    fun ⟨a,model⟩ => ⟨a,(run_exact cap s a).mpr ⟨a,model,fun _ _ => rfl⟩⟩⟩

theorem run_width {cap : Nat} {s : State} (width : Small s.2) : Small (run cap s).2 := by
  rw [run_projection]
  generalize (candidates s).length = n
  induction n with
  | zero => exact width
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih

#print axioms pair_decreases
#print axioms run_irreducible
#print axioms run_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.JointSaturation
