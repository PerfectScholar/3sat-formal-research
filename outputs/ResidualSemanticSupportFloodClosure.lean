import ResidualSemanticSupportForcedFloodNative
import ResidualPhaseRelativeBorderForcedBatch

/-! Substitute the proved boundary values before repeating the flood search. -/
namespace CanonicalResidual.SemanticSupport.FloodClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows mem_outside)
open ForcedFlood (Plan Extends guards regions)

set_option maxHeartbeats 650000

def collision (pins : Clause Nat) : Bool :=
  pins.any fun l => pins.contains (l.1,!l.2)

private theorem collision_iff (pins : Clause Nat) : collision pins = true ↔
    ∃ l ∈ pins, (l.1,!l.2) ∈ pins := by
  simp [collision,List.any_eq_true]

private theorem guard_pins {g : CNF Nat} {a : Nat → Bool}
    (width : ∀ r ∈ g, r.length ≤ 1) (h : g.eval a = true) : ∀ {l}, l ∈ g.flatten → a l.1 = l.2 := by
  intro l hl
  obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp hl
  have one : r = [l] := by
    cases r with
    | nil => simp at hit
    | cons x xs =>
      have empty : xs = [] := List.length_eq_zero_iff.mp (by simpa using width _ hr)
      subst xs
      simpa using (List.mem_singleton.mp hit).symm
  exact CNF.eval_eq_of_mem_singleton (one ▸ hr) h

private theorem update_off (pins : Clause Nat) (a : Nat → Bool) {v : Nat}
    (off : v ∉ pins.map Prod.fst) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [CNF.applyAssignList_cons,Function.update_of_ne off.1,ih off.2]

private theorem update_pin (pins : Clause Nat) (a : Nat → Bool)
    (safe : collision pins = false) {l : Literal Nat} (hl : l ∈ pins) :
    CNF.applyAssignList pins a l.1 = l.2 := by
  induction pins with
  | nil => simp at hl
  | cons x xs ih =>
    rw [CNF.applyAssignList_cons]
    rcases List.mem_cons.mp hl with rfl | used
    · exact Function.update_self _ _ _
    · by_cases eq : l.1 = x.1
      · rw [eq,Function.update_self]
        by_contra bits
        have val : l.2 = !x.2 := by
          cases h₁ : l.2 <;> cases h₂ : x.2 <;> simp_all
        have flip : (x.1,!x.2) = l := Prod.ext eq.symm val.symm
        have bad := (collision_iff _).mpr ⟨x,List.mem_cons_self,flip ▸ List.mem_cons_of_mem _ used⟩
        simp [safe] at bad
      · rw [Function.update_of_ne eq]
        apply ih _ used
        apply Bool.eq_false_iff.mpr
        intro bad
        obtain ⟨p,hp,pos⟩ := (collision_iff _).mp bad
        have big := (collision_iff (x :: xs)).mpr ⟨p,List.mem_cons_of_mem x hp,List.mem_cons_of_mem x pos⟩
        simp [safe] at big

def removed (qs : List Plan) : Names := (regions (guards qs).distinctVars qs).flatten

def exterior (f : CNF Nat) (qs : List Plan) : CNF Nat := outsideRows f (removed qs)

def invalid (g : CNF Nat) : Bool := Probe.emptyRow g || collision g.flatten

def commit (f : CNF Nat) (qs : List Plan) : CNF Nat :=
  let g := guards qs
  if invalid g then [[]] else (exterior f qs).restrictList g.flatten

def advance (k : Nat) (f : CNF Nat) : CNF Nat :=
  if Probe.emptyRow f then [[]] else commit f (ForcedFlood.plans k f)

private theorem guard_width {k : Nat} {f : CNF Nat} {r : Clause Nat}
    (hr : r ∈ guards (ForcedFlood.plans k f)) : r.length ≤ 1 := by
  rcases ForcedFlood.guard_row_kind hr with h | ⟨_,_,h⟩ <;> simp [h]

private theorem invalid_unsat {g : CNF Nat} (width : ∀ r ∈ g, r.length ≤ 1) (yes : invalid g = true) :
    ¬ g.Satisfiable := by
  rintro ⟨a,model⟩
  rcases Bool.or_eq_true_iff.mp yes with empty | clash
  · exact (by
      have bad := (CNF.eval_eq_true_iff ..).mp model [] ((Probe.emptyRow_iff _).mp empty)
      contradiction)
  · obtain ⟨l,here,flip⟩ := (collision_iff _).mp clash
    have lo : a l.1 = l.2 := guard_pins width model (l := l) here
    have hi : a l.1 = !l.2 := guard_pins width model (l := (l.1,!l.2)) flip
    have eq := lo.symm.trans hi
    cases h : l.2 <;> simp [h] at eq

private theorem guard_after_update {g : CNF Nat} {a : Nat → Bool}
    (width : ∀ r ∈ g, r.length ≤ 1) (allowed : invalid g = false) :
    g.eval (CNF.applyAssignList g.flatten a) = true := by
  have off : Probe.emptyRow g = false ∧ collision g.flatten = false := Bool.or_eq_false_iff.mp allowed
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  cases r with
  | nil =>
    have seen := (Probe.emptyRow_iff _).mpr hr
    simp [off.1] at seen
  | cons l ls =>
    have empty : ls = [] := List.length_eq_zero_iff.mp (by simpa using width _ hr)
    subst ls
    have here : l ∈ g.flatten := List.mem_flatten.mpr ⟨[l],hr,List.mem_cons_self⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_cons_self,by simp [update_pin _ _ off.2 here]⟩

private theorem plans_unsat {k : Nat} {f : CNF Nat}
    (invalidGuard : invalid (guards (ForcedFlood.plans k f)) = true) : ¬ f.Satisfiable := by
  rintro ⟨w,model⟩
  exact (invalid_unsat (fun _ h => guard_width h) invalidGuard)
    ⟨w,ForcedFlood.guards_consequence (fun _ h => ForcedFlood.plans_exact k f h) model⟩

theorem commit_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    let qs := ForcedFlood.plans k f
    (commit f qs).eval a = true ↔ Extends f (removed qs ++ (guards qs).flatten.map Prod.fst) a := by
  dsimp only
  let qs := ForcedFlood.plans k f
  let g := guards qs
  let pts := g.flatten
  let b := CNF.applyAssignList pts a
  change (commit f qs).eval a = true ↔ Extends f (removed qs ++ pts.map Prod.fst) a
  by_cases bad : invalid g = true
  · have nope := plans_unsat bad
    simp only [commit,show guards qs = g from rfl,bad,↓reduceIte]
    constructor
    · intro impossible
      contradiction
    · rintro ⟨w,_,model⟩
      exact (nope ⟨w,model⟩).elim
  · have safe := Bool.eq_false_iff.mpr bad
    have summaries : g.eval b = true := guard_after_update (fun _ h => guard_width h) safe
    have projection : (exterior f qs).eval b = true ↔ Extends f (removed qs) b := by
      have h := ForcedFlood.finish_exact (qs := qs) (fun _ h => ForcedFlood.plans_exact k f h) b
      change (exterior f qs ++ g : CNF Nat).eval b = true ↔ Extends f (removed qs) b at h
      simpa only [CNF.eval_append,Bool.and_eq_true,summaries,and_true] using h
    have same : commit f qs = (exterior f qs).restrictList pts := by
      simp only [commit,show guards qs = g from rfl,safe,Bool.false_eq_true,↓reduceIte,pts]
    rw [same]
    rw [CNF.eval_restrictList]
    change (exterior f qs).eval b = true ↔ _
    rw [projection]
    constructor
    · rintro ⟨w,agree,model⟩
      exact ⟨w,fun v off => (agree v (fun h => off (List.mem_append_left _ h))).trans
        (update_off pts a (fun h => off (List.mem_append_right _ h))),model⟩
    · rintro ⟨w,agree,model⟩
      have sourceGuards : g.eval w = true :=
        ForcedFlood.guards_consequence (fun _ h => ForcedFlood.plans_exact k f h) model
      refine ⟨w,fun v outside => ?_,model⟩
      by_cases onPins : v ∈ pts.map Prod.fst
      · obtain ⟨l,hit,equal⟩ := List.mem_map.mp onPins
        rw [← equal]
        exact (guard_pins (fun _ hr => guard_width hr) sourceGuards hit).trans
          (update_pin pts a (Bool.or_eq_false_iff.mp safe).2 hit).symm
      · exact (agree v (fun h => (List.mem_append.mp h).elim outside onPins)).trans
          (update_off pts a onPins).symm

private theorem restrict_vars {g : CNF Nat} {pins : Clause Nat} {v : Nat}
    (seen : v ∈ (g.restrictList pins).vars) : v ∈ g.vars ∧ v ∉ pins.map Prod.fst := by
  obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp (CNF.vars_restrictList_subset g pins
    (List.mem_toFinset.mpr seen))
  exact ⟨List.mem_toFinset.mp inside,fun h => off (List.mem_toFinset.mpr h)⟩

private theorem remaining {f : CNF Nat} {qs : List Plan} {v : Nat}
    (seen : v ∈ ((exterior f qs).restrictList (guards qs).flatten).vars) :
    v ∈ f.vars ∧ v ∉ removed qs ++ (guards qs).flatten.map Prod.fst := by
  obtain ⟨outside,away⟩ := restrict_vars seen
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp outside
  obtain ⟨before,off⟩ := mem_outside.mp hr
  exact ⟨CNF.mem_vars.mpr ⟨r,before,b,hl⟩,fun h => (List.mem_append.mp h).elim (off (v,b) hl) away⟩

private theorem commit_vars {k : Nat} {f : CNF Nat} {v : Nat}
    (used : v ∈ (commit f (ForcedFlood.plans k f)).vars) :
    v ∈ f.vars ∧ v ∉ removed (ForcedFlood.plans k f) ++
      (guards (ForcedFlood.plans k f)).flatten.map Prod.fst := by
  unfold commit at used
  dsimp only at used
  split at used
  · simp [CNF.vars] at used
  · exact remaining used

theorem advance_vars (k : Nat) (f : CNF Nat) : (advance k f).vars ⊆ f.vars := by
  intro v hv
  unfold advance at hv
  split at hv
  · simp [CNF.vars] at hv
  · exact (commit_vars hv).1

theorem advance_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (advance k f).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∈ (advance k f).vars, w v = a v) ∧ f.eval w = true := by
  by_cases empty : Probe.emptyRow f = true
  · rw [show advance k f = [[]] by simp [advance,empty]]
    constructor
    · intro impossible
      contradiction
    · rintro ⟨w,_,model⟩
      have bad := (CNF.eval_eq_true_iff ..).mp model [] ((Probe.emptyRow_iff _).mp empty)
      contradiction
  · rw [show advance k f = commit f (ForcedFlood.plans k f) by simp [advance,empty]]
    constructor
    · intro model
      obtain ⟨w,agrees,valid⟩ := (commit_exact k f a).mp model
      exact ⟨w,fun v used => agrees v (commit_vars used).2,valid⟩
    · rintro ⟨w,agrees,model⟩
      exact (CNF.eval_congr agrees).symm.trans ((commit_exact k f w).mpr ⟨w,fun _ _ => rfl,model⟩)

theorem advance_sat (k : Nat) (f : CNF Nat) : (advance k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨w,_,model⟩ := (advance_exact k f a).mp ok
    exact ⟨w,model⟩
  · rintro ⟨w,model⟩
    exact ⟨w,(advance_exact k f w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

private theorem plan_active {k : Nat} {f : CNF Nat} {q : Plan} (h : q ∈ ForcedFlood.plans k f) :
    q.1 ⊆ f.vars := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨port,_,got⟩ := List.mem_flatMap.mp hp
  obtain ⟨seed,used,rfl⟩ := List.mem_map.mp got
  have grows (t : Nat) : TwoTerminal.flood t f (port,port) seed ⊆ f.distinctVars := by
    cases t with
    | zero => simpa [TwoTerminal.flood] using used
    | succ t =>
      unfold TwoTerminal.flood
      rw [Function.iterate_succ_apply']
      exact TwoTerminal.grow_active ..
  unfold ForcedFlood.offer ForcedFlood.profile
  dsimp only
  split
  · exact fun _ hv => CNF.mem_distinctVars.mp (grows k hv)
  · simp

private theorem lost_active {k : Nat} {f : CNF Nat}
    {v : Nat} (hv : v ∈ removed (ForcedFlood.plans k f) ++
      (guards (ForcedFlood.plans k f)).flatten.map Prod.fst) : v ∈ f.vars := by
  rcases List.mem_append.mp hv with cut | pin
  · obtain ⟨ns,hs,hv⟩ := List.mem_flatten.mp cut
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact plan_active (List.mem_filter.mp hq).1 hv
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pin
    obtain ⟨r,hr,lit⟩ := List.mem_flatten.mp hl
    rcases ForcedFlood.guard_row_kind hr with empty | ⟨m,active,one⟩
    · simp [empty] at lit
    · have same := List.mem_singleton.mp (one ▸ lit)
      subst l
      exact CNF.mem_distinctVars.mp active

private theorem outside_nil (f : CNF Nat) : outsideRows f [] = f := by
  simp [outsideRows,TwoTerminal.touches]

private theorem commit_changes {k : Nat} {f : CNF Nat} (good : invalid (guards (ForcedFlood.plans k f)) = false)
    (change : commit f (ForcedFlood.plans k f) ≠ f) :
    (commit f (ForcedFlood.plans k f)).numVars < f.numVars := by
  let qs := ForcedFlood.plans k f
  let pin := (guards qs).flatten
  let out := (exterior f qs).restrictList pin
  have accept : commit f qs = out := by
    change (if invalid (guards qs) then [[]] else out) = out
    have h : invalid (guards qs) = false := good
    simp only [h,Bool.false_eq_true,↓reduceIte]
  have lost : removed qs ++ pin.map Prod.fst ≠ [] := by
    intro h
    have clear := List.append_eq_nil_iff.mp h
    have noPins : pin = [] := List.map_eq_nil_iff.mp clear.2
    apply change
    change commit f qs = f
    rw [accept]
    change (outsideRows f (removed qs)).restrictList pin = f
    rw [noPins,CNF.restrictList_nil,clear.1,outside_nil]
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ lost
  have seen : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (lost_active hv)
  have sub : out.vars.toFinset ⊆ f.vars.toFinset := fun _ h =>
    List.mem_toFinset.mpr (remaining (List.mem_toFinset.mp h)).1
  have notSeen : v ∉ out.vars.toFinset := fun h => (remaining (List.mem_toFinset.mp h)).2 hv
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sub,fun eq => notSeen (eq.symm ▸ seen)⟩)
  change (commit f qs).numVars < f.numVars
  rw [accept]
  exact strict

def rank (f : CNF Nat) : Nat := if f = [[]] then 0 else f.numVars + 1

theorem advance_strict {k : Nat} {f : CNF Nat} (different : advance k f ≠ f) :
    rank (advance k f) < rank f := by
  have live : f ≠ [[]] := by
    rintro rfl
    exact different rfl
  by_cases closed : advance k f = [[]]
  · simp [rank,live,closed]
  · have noEmpty : Probe.emptyRow f = false := Bool.eq_false_iff.mpr fun empty =>
      closed (by simp [advance,empty])
    have noConflict : invalid (guards (ForcedFlood.plans k f)) = false := Bool.eq_false_iff.mpr (fun bad =>
      closed (by simp [advance,noEmpty,commit,bad]))
    have stepEq : advance k f = commit f (ForcedFlood.plans k f) := by simp [advance,noEmpty]
    have diff : commit f (ForcedFlood.plans k f) ≠ f := stepEq ▸ different
    simp only [rank,live,closed,↓reduceIte]
    rw [stepEq]
    exact Nat.add_lt_add_right (commit_changes noConflict diff) 1

private theorem restrictList_encoding (f : CNF Nat) (pins : Clause Nat) :
    (encCNF (f.restrictList pins)).length ≤ (encCNF f).length := by
  induction pins generalizing f with
  | nil => exact le_rfl
  | cons l ls ih =>
    exact (ih (f.restrict l.1 l.2)).trans
      (ProjectionWidth.RelativeBorder.ForcedBatch.restrict_one_bits f l)

private theorem contradiction_size {f : CNF Nat} (bad : ¬ f.Satisfiable) :
    (encCNF ([[]] : CNF Nat)).length ≤ (encCNF f).length := by
  have nonempty : f ≠ [] := fun eq => bad ⟨fun _ => false,eq.symm ▸ rfl⟩
  have count : 1 ≤ f.length := List.length_pos_iff.mpr nonempty
  exact count.trans (length_le_length_encList BatchBinary.encRow f)

theorem advance_encoding (k : Nat) (f : CNF Nat) : (encCNF (advance k f)).length ≤ (encCNF f).length := by
  have onFail : advance k f = [[]] → (encCNF (advance k f)).length ≤ (encCNF f).length := by
    intro bad
    rw [bad]
    apply contradiction_size
    intro model
    have no : (advance k f).Satisfiable := (advance_sat k f).mpr model
    rw [bad] at no
    obtain ⟨a,h⟩ := no
    contradiction
  by_cases bad : advance k f = [[]]
  · exact onFail bad
  · have noEmpty : Probe.emptyRow f = false := Bool.eq_false_iff.mpr fun empty =>
      bad (by simp [advance,empty])
    have noConflict : invalid (guards (ForcedFlood.plans k f)) = false := Bool.eq_false_iff.mpr (fun clash =>
      bad (by simp [advance,noEmpty,commit,clash]))
    simp only [advance,noEmpty,commit,noConflict,Bool.false_eq_true,↓reduceIte]
    exact (restrictList_encoding _ _).trans
      (length_encList_sublist BatchBinary.encRow (List.filter_sublist (l := f)))

private theorem restrictList_width {f : CNF Nat} (pins : Clause Nat) {k : Nat}
    (wide : ∀ r ∈ f, r.length ≤ k) : ∀ r ∈ f.restrictList pins, r.length ≤ k := by
  induction pins generalizing f with
  | nil => exact wide
  | cons l ls ih =>
    apply ih
    intro r hr
    obtain ⟨c,hc,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact (List.length_filter_le ..).trans (wide c hc)

theorem advance_width (k : Nat) {f : CNF Nat} {w : Nat}
    (wide : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ advance k f, r.length ≤ w := by
  intro r hr
  unfold advance at hr
  split at hr
  · obtain rfl := List.mem_singleton.mp hr
    exact Nat.zero_le _
  · unfold commit at hr
    dsimp only at hr
    split at hr
    · obtain rfl := List.mem_singleton.mp hr
      exact Nat.zero_le _
    · exact restrictList_width _ (fun r h => wide r (mem_outside.mp h).1) r hr

def saturate (k : Nat) (f : CNF Nat) : CNF Nat := (advance k)^[f.numVars+1] f

private theorem fixed_after (k n : Nat) (f : CNF Nat) (fuel : rank f ≤ n) :
    advance k ((advance k)^[n] f) = (advance k)^[n] f := by
  induction n generalizing f with
  | zero =>
    have terminal : f = [[]] := by
      by_contra diff
      simp [rank,diff] at fuel
    subst f
    rfl
  | succ n ih =>
    by_cases done : advance k f = f
    · rw [Function.iterate_fixed done]; exact done
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.lt_succ_iff.mp ((advance_strict done).trans_le fuel))

theorem saturate_fixed (k : Nat) (f : CNF Nat) : advance k (saturate k f) = saturate k f := by
  apply fixed_after
  unfold rank
  split <;> omega

theorem saturate_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (saturate k f).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∈ (saturate k f).vars, w v = a v) ∧ f.eval w = true := by
  unfold saturate
  generalize f.numVars+1 = n
  induction n generalizing a with
  | zero =>
    refine ⟨fun ok => ⟨a,fun _ _ => rfl,ok⟩,?_⟩
    rintro ⟨w,eq,ok⟩
    exact (CNF.eval_congr eq).symm.trans ok
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro model
      obtain ⟨u,same,hit⟩ := (advance_exact k _ a).mp model
      obtain ⟨w,agrees,ok⟩ := (ih u).mp hit
      exact ⟨w,fun v hv => (agrees v (advance_vars k _ hv)).trans (same v hv),ok⟩
    · rintro ⟨w,agree,ok⟩
      have hit := (ih w).mpr ⟨w,fun _ _ => rfl,ok⟩
      exact (advance_exact k _ a).mpr ⟨w,agree,hit⟩

theorem saturate_sat (k : Nat) (f : CNF Nat) : (saturate k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,hit⟩
    obtain ⟨w,_,holds⟩ := (saturate_exact k f a).mp hit
    exact ⟨w,holds⟩
  · rintro ⟨w,holds⟩
    exact ⟨w,(saturate_exact k f w).mpr ⟨w,fun _ _ => rfl,holds⟩⟩

end CanonicalResidual.SemanticSupport.FloodClosure
