import ResidualCyclicWindowRelativeBinaryConditionalPeriodSolve

/-! The unforced part of a viable binary fibre can be shared before phase solving. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open SeparatorRank (Model)
open FrameClosure (Small)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

def PinsHold (ps : Clause Nat) (a : Nat → Bool) : Prop := ∀ l ∈ ps,a l.1 = l.2

def Models (f : CNF Nat) (ps : Clause Nat) (a : Nat → Bool) : Prop :=
  f.eval a = true ∧ PinsHold ps a

def Forces (f : CNF Nat) (ps : Clause Nat) (v : Nat) (b : Bool) : Prop :=
  ∀ a,Models f ps a → a v = b

abbrev Oracle := GuardImplicationTable.Oracle

theorem live_exact {f : CNF Nat} (small : Small f) (ps : Clause Nat) :
    ProjectedPins.Shared.check (GuardImplicationTable.build f) ps = true ↔ ∃ a,Models f ps a := by
  rw [ProjectedPins.Shared.pairwise_extend small,ProjectedPins.viable_exact small]
  rfl

theorem extend_exact {f : CNF Nat} (small : Small f) {ps : Clause Nat} (live : ∃ a,Models f ps a)
    (v : Nat) (b : Bool) :
    ProjectedPins.Shared.extend (GuardImplicationTable.build f) (v,b) ps = true ↔
      ∃ a, Models f ps a ∧ a v = b := by
  have viable := (ProjectedPins.viable_exact small ps).mpr live
  rw [ProjectedPins.Shared.extend_exact small viable,ProjectedPins.viable_exact small]
  simp [Models,PinsHold,and_comm,and_left_comm]

def pinAt (o : Oracle) (ps : Clause Nat) (v : Nat) : Clause Nat :=
  if ProjectedPins.Shared.extend o (v,false) ps then
    if ProjectedPins.Shared.extend o (v,true) ps then [] else [(v,false)]
  else [(v,true)]

private theorem pinAt_name {o : Oracle} {ps : Clause Nat} {v : Nat} {l : Literal Nat}
    (used : l ∈ pinAt o ps v) : l.1 = v := by
  unfold pinAt at used
  split at used
  · split at used
    · cases used
    · exact congrArg Prod.fst (List.mem_singleton.mp used)
  · exact congrArg Prod.fst (List.mem_singleton.mp used)

theorem pinAt_exact {f : CNF Nat} (small : Small f) {ps : Clause Nat} (live : ∃ a,Models f ps a)
    (v : Nat) (b : Bool) :
    (v,b) ∈ pinAt (GuardImplicationTable.build f) ps v ↔ Forces f ps v b := by
  have absent (a : Bool)
      (no : ¬ ProjectedPins.Shared.extend (GuardImplicationTable.build f) (v,a) ps = true) :
      Forces f ps v (!a) := by
    intro x model
    have diff : x v ≠ a := fun h => no ((extend_exact small live v a).mpr ⟨x,model,h⟩)
    cases a <;> cases hv : x v <;> simp_all
  have excludes {a : Bool}
      (yes : ProjectedPins.Shared.extend (GuardImplicationTable.build f) (v,!a) ps = true) :
      ¬ Forces f ps v a := by
    obtain ⟨x,model,value⟩ := (extend_exact small live v (!a)).mp yes
    intro forced
    have bad := (forced x model).symm.trans value
    cases a <;> contradiction
  unfold pinAt
  split
  · rename_i noPhase
    split
    · rename_i yesPhase
      cases b
      · exact iff_of_false (by simp) (excludes yesPhase)
      · exact iff_of_false (by simp) (excludes noPhase)
    · rename_i absentTrue
      have forced := absent true absentTrue
      cases b
      · exact iff_of_true (by simp) forced
      · exact iff_of_false (by simp) (excludes noPhase)
  · rename_i absentFalse
    have forced := absent false absentFalse
    cases b
    · refine iff_of_false (by simp) ?_
      obtain ⟨x,model⟩ := live
      intro bad
      exact Bool.false_ne_true ((bad x model).symm.trans (forced x model))
    · exact iff_of_true (by simp) forced

def names (f : CNF Nat) (ps : Clause Nat) : List Nat :=
  (f.distinctVars ++ ps.map Prod.fst).dedup

def fixed (o : Oracle) (f : CNF Nat) (ps : Clause Nat) : Clause Nat :=
  (names f ps).flatMap (pinAt o ps)

def mask (qs : Clause Nat) : List Nat := qs.map Prod.fst

def freeFrame (f : CNF Nat) (ns : List Nat) : CNF Nat :=
  f.filter fun c => c.all (fun l => !ns.contains l.1)

theorem fixed_exact {f : CNF Nat} (small : Small f) {ps : Clause Nat}
    (live : ∃ a,Models f ps a) (l : Literal Nat) :
    l ∈ fixed (GuardImplicationTable.build f) f ps ↔ l.1 ∈ names f ps ∧ Forces f ps l.1 l.2 := by
  unfold fixed
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v,hv,used⟩
    obtain ⟨i,b⟩ := l
    have eq : i = v := pinAt_name used
    subst v
    exact ⟨hv,(pinAt_exact small live i b).mp used⟩
  · rintro ⟨seen,forced⟩
    exact ⟨l.1,seen,(pinAt_exact small live l.1 l.2).mpr forced⟩

private theorem clause_name {f : CNF Nat} {ps : Clause Nat} {c : Clause Nat} {l : Literal Nat}
    (hc : c ∈ f) (hl : l ∈ c) : l.1 ∈ names f ps := by
  unfold names
  exact List.mem_dedup.mpr (List.mem_append_left _
    (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)))

private theorem input_pin {f : CNF Nat} {ps : Clause Nat} {l : Literal Nat} (hl : l ∈ ps) :
    l.1 ∈ names f ps := by
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem hl))

private theorem partner {c : Clause Nat} (thin : c.length ≤ 2) {l : Literal Nat} (hl : l ∈ c) :
    ∃ r ∈ c,∀ k ∈ c,k = l ∨ k = r := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  · simp at hl
  · obtain rfl := List.mem_singleton.mp hl
    exact ⟨l,by simp,by simp⟩
  · rcases List.mem_pair.mp hl with rfl | rfl
    · exact ⟨y,by simp,by simp⟩
    · exact ⟨x,by simp,by simp [or_comm]⟩
  · simp at thin

/-- A touched binary clause has a literal forced true throughout the viable context. -/
theorem touched_forced {f : CNF Nat} (small : Small f) {ps : Clause Nat}
    (live : ∃ a,Models f ps a) {c : Clause Nat} (hc : c ∈ f) {l : Literal Nat} (hl : l ∈ c)
    (tag : l.1 ∈ mask (fixed (GuardImplicationTable.build f) f ps)) :
    ∃ r ∈ c,r ∈ fixed (GuardImplicationTable.build f) f ps := by
  obtain ⟨k,hk,equal⟩ := List.mem_map.mp tag
  have value := ((fixed_exact small live k).mp hk).2
  rw [equal] at value
  by_cases sign : k.2 = l.2
  · exact ⟨l,hl,(fixed_exact small live l).mpr ⟨clause_name (ps := ps) hc hl,by simpa [sign] using value⟩⟩
  · obtain ⟨r,hr,only⟩ := partner (small c hc) hl
    refine ⟨r,hr,(fixed_exact small live r).mpr ⟨clause_name (ps := ps) hc hr,?_⟩⟩
    intro a model
    obtain ⟨w,hw,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model.1 c hc)
    rcases only w hw with rfl | rfl
    · exact (sign ((value a model).symm.trans yes)).elim
    · exact yes

theorem separate {f : CNF Nat} (small : Small f) {ps : Clause Nat} (live : ∃ a,Models f ps a)
    (a : Nat → Bool) :
    let qs := fixed (GuardImplicationTable.build f) f ps
    Models f ps a ↔ (freeFrame f (mask qs)).eval a = true ∧ PinsHold qs a := by
  let qs := fixed (GuardImplicationTable.build f) f ps
  change Models f ps a ↔ (freeFrame f (mask qs)).eval a = true ∧ PinsHold qs a
  constructor
  · intro model
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun c kept =>
      (CNF.eval_eq_true_iff ..).mp model.1 c (List.mem_filter.mp kept).1),
      fun l hl => ((fixed_exact small live l).mp hl).2 a model⟩
  · rintro ⟨frame,held⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c hc
      by_cases touches : ∃ l ∈ c,l.1 ∈ mask qs
      · obtain ⟨l,hl,tag⟩ := touches
        obtain ⟨r,hr,hq⟩ := touched_forced small live hc hl tag
        exact (Clause.eval_eq_true_iff ..).mpr ⟨r,hr,held r hq⟩
      · have safe : c.all (fun l => !(mask qs).contains l.1) = true :=
          List.all_eq_true.mpr fun l hl => by
            have off : l.1 ∉ mask qs := fun h => touches ⟨l,hl,h⟩
            simp [off]
        exact (CNF.eval_eq_true_iff ..).mp frame c (List.mem_filter.mpr ⟨hc,safe⟩)
    · intro l hl
      exact held l ((fixed_exact small live l).mpr ⟨input_pin (f := f) hl,fun _ h => h.2 l hl⟩)

def overwrite (qs : Clause Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if qs.contains (v,true) then true else if qs.contains (v,false) then false else a v

theorem overwrite_off (qs : Clause Nat) (a : Nat → Bool) {v : Nat} (off : v ∉ mask qs) :
    overwrite qs a v = a v := by
  have absent (b : Bool) : (v,b) ∉ qs := fun h => off (List.mem_map_of_mem h)
  simp [overwrite,absent]

theorem overwrite_pins {qs : Clause Nat} (coherent : ∃ a,PinsHold qs a) (a : Nat → Bool) :
    PinsHold qs (overwrite qs a) := by
  rintro ⟨v,b⟩ hl
  cases b
  · obtain ⟨x,held⟩ := coherent
    have absent : (v,true) ∉ qs := fun h =>
      Bool.false_ne_true ((held (v,false) hl).symm.trans (held (v,true) h))
    simp [overwrite,absent,hl]
  · simp [overwrite,hl]

theorem free_eval_agrees (f : CNF Nat) (qs : Clause Nat) (a : Nat → Bool) :
    (freeFrame f (mask qs)).eval (overwrite qs a) = (freeFrame f (mask qs)).eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
  exact overwrite_off qs a (by simpa using List.all_eq_true.mp (List.mem_filter.mp hc).2 (v,b) hl)

def reducedRows (s : State) (qs : Clause Nat) : XORSAT.System :=
  s.1.map (SemanticSection.Grounding.reduceRow qs)

def ground (s : State) (qs : Clause Nat) : State :=
  (reducedRows s qs,freeFrame s.2 (mask qs))

theorem ground_sat {s : State} (small : Small s.2) {ps : Clause Nat} (live : ∃ a,Models s.2 ps a) :
    let qs := fixed (GuardImplicationTable.build s.2) s.2 ps
    Satisfiable (ground s qs) ↔ ∃ a,s.1.Holds a ∧ Models s.2 ps a := by
  let qs := fixed (GuardImplicationTable.build s.2) s.2 ps
  have board (a : Nat → Bool) (pins : PinsHold qs a) :
      (reducedRows s qs).Holds a ↔ s.1.Holds a := by
    simp only [reducedRows,AffineSystem.Holds,List.forall_mem_map]
    exact forall₂_congr fun e _ => SemanticSection.Grounding.reduce_row_exact qs a pins e
  have agree (a : Nat → Bool) : (reducedRows s qs).Holds a ↔ (reducedRows s qs).Holds (overwrite qs a) := by
    apply forall₂_congr
    intro e used
    simp only [AffineEquation.Holds]
    have same : e.vars.map a = e.vars.map (overwrite qs a) := by
      apply List.map_congr_left
      intro v hv
      have outside : v ∉ mask qs := by
        obtain ⟨src,_,rfl⟩ := List.mem_map.mp used
        rintro seen
        obtain ⟨l,hl,eq⟩ := List.mem_map.mp seen
        exact ((SemanticSection.Grounding.reduce_row_support qs src v).mp hv).2
          ⟨l.2,by cases l; simp_all⟩
      exact (overwrite_off qs a outside).symm
    rw [same]
  change (∃ a,(reducedRows s qs).Holds a ∧ (freeFrame s.2 (mask qs)).eval a = true) ↔ _
  constructor
  · rintro ⟨a,rows,frame⟩
    have fixedLive : ∃ x,PinsHold qs x := by
      obtain ⟨x,hx⟩ := live
      exact ⟨x,((separate small ⟨x,hx⟩ x).mp hx).2⟩
    have pins := overwrite_pins fixedLive a
    refine ⟨overwrite qs a,(board _ pins).mp ((agree a).mp rows),(separate small live _).mpr ⟨?_,pins⟩⟩
    change (freeFrame s.2 (mask qs)).eval (overwrite qs a) = true
    rwa [free_eval_agrees]
  · rintro ⟨a,rows,h⟩
    have result := (separate small live a).mp h
    exact ⟨a,(board a result.2).mpr rows,result.1⟩

theorem free_small {f : CNF Nat} (small : Small f) (ns : List Nat) : Small (freeFrame f ns) :=
  fun c h => small c (List.mem_filter.mp h).1

#print axioms extend_exact
#print axioms fixed_exact
#print axioms touched_forced
#print axioms separate
#print axioms ground_sat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask
