import ResidualBinaryOneHotShorteningNative

namespace CanonicalResidual.BinaryHeadBundles

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open BinaryOneHotShortening (Exclusive one one_exact drop_exact)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Rows := CNF Nat

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

abbrev Head := Lit × Lit

def clause (h : Head) : Row := [h.1,h.2]
def triple (h : Head) (l : Lit) : Row := [h.1,h.2,l]
def group (h : Head) (tails : List Lit) : Rows := tails.map (triple h)
def denied (h : Head) : List Lit := [h.1.negate,h.2.negate]

def viable (o : Oracle) (h : Head) (tails : List Lit) : Bool :=
  ProjectedPins.Shared.check o (denied h ++ tails)

def Relative (g : Rows) (h : Head) (tails : List Lit) (a : Nat → Bool) : Prop :=
  g.eval a = true ∧ (group h tails).eval a = true

def blockedSides (o : Oracle) (h : Head) (tail : Lit) : Bool :=
  !one o h.1 h.2 tail || !one o h.2 h.1 tail

def binaryGroup (o : Oracle) (h : Head) (tails : List Lit) : Rows :=
  if viable o h tails then
    tails.map fun t => if one o h.1 h.2 t then
      if one o h.2 h.1 t then triple h t else [h.1,t]
    else [h.2,t]
  else [clause h]

def Projected (g : Rows) (h : Head) (tails : List Lit) : Prop :=
  ∃ f : Rows,(∀ r ∈ f,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
    GuardedCoreProjection.Projects f ((g ++ group h tails).distinctVars) a ↔ Relative g h tails a

private theorem negate_eval (a : Nat → Bool) (x : Lit) :
    Literal.eval a x.negate = !Literal.eval a x := by
  obtain ⟨v,b⟩ := x
  cases b <;> cases hv : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,hv]

theorem eval_triple (a : Nat → Bool) (h : Head) (t : Lit) :
    (triple h t).eval a = ((clause h).eval a || Literal.eval a t) := by
  simp only [triple,clause,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_assoc]

theorem group_eval (h : Head) (tails : List Lit) (a : Nat → Bool) :
    (group h tails).eval a = true ↔ (clause h).eval a = true ∨ ∀ t ∈ tails,Literal.eval a t = true := by
  simp only [group,CNF.eval_eq_true_iff,List.forall_mem_map,eval_triple]
  cases outcome : (clause h).eval a <;> simp

theorem viable_exact {g : Rows} (width : ∀ r ∈ g,r.length ≤ 2) (h : Head) (tails : List Lit) :
    viable (build g) h tails = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ (clause h).eval a = false ∧
      ∀ t ∈ tails,Literal.eval a t = true := by
  rw [viable,pins_exact width]
  constructor
  · rintro ⟨a,model,pinned⟩
    have x := (Literal.eval_eq_true_iff ..).mpr (pinned h.1.negate (by simp [denied]))
    have y := (Literal.eval_eq_true_iff ..).mpr (pinned h.2.negate (by simp [denied]))
    have xf : Literal.eval a h.1 = false := by simpa only [negate_eval,Bool.not_eq_true'] using x
    have yf : Literal.eval a h.2 = false := by simpa only [negate_eval,Bool.not_eq_true'] using y
    refine ⟨a,model,by simp [clause,Clause.eval_cons,Clause.eval_nil,xf,yf],?_⟩
    intro t used
    exact (Literal.eval_eq_true_iff ..).mpr (pinned t (List.mem_append_right _ used))
  · rintro ⟨a,model,headOff,tailOn⟩
    have silent : Literal.eval a h.1 = false ∧ Literal.eval a h.2 = false := by
      simpa only [clause,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff] using headOff
    refine ⟨a,model,fun l used => ?_⟩
    rcases List.mem_append.mp used with blocked | tail
    · rcases List.mem_pair.mp blocked with left | right
      · subst l
        exact (Literal.eval_eq_true_iff ..).mp (by simp [silent.1])
      · subst l
        exact (Literal.eval_eq_true_iff ..).mp (by simp [silent.2])
    · exact (Literal.eval_eq_true_iff ..).mp (tailOn l tail)

theorem dead_head {g : Rows} {h : Head} {tails : List Lit} (width : ∀ r ∈ g,r.length ≤ 2)
    {a : Nat → Bool} (model : g.eval a = true) (groupModel : (group h tails).eval a = true)
    (dead : viable (build g) h tails = false) : (clause h).eval a = true := by
  rcases (group_eval h tails a).mp groupModel with yes | rest
  · exact yes
  · by_contra no
    have possible := (viable_exact width h tails).mpr ⟨a,model,Bool.eq_false_of_not_eq_true no,rest⟩
    exact Bool.false_ne_true (dead.symm.trans possible)

theorem binary_group_eval {g : Rows} {h : Head} {tails : List Lit}
    (width : ∀ r ∈ g,r.length ≤ 2) {a : Nat → Bool} (model : g.eval a = true) :
    (binaryGroup (build g) h tails).eval a = (group h tails).eval a := by
  by_cases keep : viable (build g) h tails = true
  · rw [binaryGroup,ite_eq_left keep]
    apply Bool.eq_iff_iff.mpr
    simp only [group,CNF.eval_eq_true_iff,List.forall_mem_map]
    apply forall_congr'
    intro t
    apply imp_congr_right
    intro _
    have miss {x y z : Lit} (no : one (build g) x y z ≠ true) : ¬ Exclusive g x y z :=
      fun yes => no ((one_exact width x y z).mpr yes)
    by_cases left : one (build g) h.1 h.2 t = true
    · by_cases right : one (build g) h.2 h.1 t = true
      · simp only [ite_eq_left left,ite_eq_left right]
      · rw [ite_eq_left left,ite_eq_right right,drop_exact model (miss right)]
        simp only [triple,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
          Bool.or_left_comm (Literal.eval a h.2) (Literal.eval a h.1)]
    · rw [ite_eq_right left,drop_exact model (miss left)]
      rfl
  · rw [binaryGroup,ite_eq_right keep]
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    exact ⟨fun yes => (group_eval h tails a).mpr (.inl yes),
      fun yes => dead_head width model yes (Bool.eq_false_of_not_eq_true keep)⟩

private theorem literal_majority (a b c : Nat → Bool) (x : Lit) :
    Literal.eval (fun v => BoundaryStates.majority (a v) (b v) (c v)) x =
      BoundaryStates.majority (Literal.eval a x) (Literal.eval b x) (Literal.eval c x) := by
  obtain ⟨v,sign⟩ := x
  cases sign <;> cases h : a v <;> cases j : b v <;> cases k : c v <;>
    simp [Literal.eval,BoundaryStates.majority,h,j,k]

theorem viable_group_obstructs {g : Rows} {h : Head} {tails : List Lit} {t : Lit}
    (width : ∀ r ∈ g,r.length ≤ 2) (member : t ∈ tails)
    (keep : viable (build g) h tails = true)
    (left : one (build g) h.1 h.2 t = true) (right : one (build g) h.2 h.1 t = true) :
    ¬ BoundaryStates.MajorityClosed (Relative g h tails) := by
  rintro closed
  obtain ⟨a,ma,ax,ay,at'⟩ := (one_exact width _ _ _).mp left
  obtain ⟨b,mb,by',bx,bt⟩ := (one_exact width _ _ _).mp right
  obtain ⟨c,mc,headOff,tailsOn⟩ := (viable_exact width h tails).mp keep
  have silent : Literal.eval c h.1 = false ∧ Literal.eval c h.2 = false := by
    simpa only [clause,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff] using headOff
  have merged := closed a b c
    ⟨ma,(group_eval ..).mpr (.inl (by simp [clause,Clause.eval_cons,Clause.eval_nil,ax]))⟩
    ⟨mb,(group_eval ..).mpr (.inl (by simp [clause,Clause.eval_cons,Clause.eval_nil,by']))⟩
    ⟨mc,(group_eval ..).mpr (.inr tailsOn)⟩
  have selected := (CNF.eval_eq_true_iff ..).mp merged.2 (triple h t) (List.mem_map_of_mem member)
  have ct := tailsOn t member
  rw [triple,Clause.eval_cons,Clause.eval_cons,Clause.eval_cons,Clause.eval_nil,
    literal_majority a b c h.1,literal_majority a b c h.2,literal_majority a b c t] at selected
  simp [BoundaryStates.majority,ax,ay,at',bx,by',bt,silent.1,silent.2,ct] at selected

theorem projected_exact {g : Rows} (width : ∀ r ∈ g,r.length ≤ 2) (h : Head) (tails : List Lit) :
    Projected g h tails ↔ viable (build g) h tails = false ∨
      ∀ t ∈ tails,blockedSides (build g) h t = true := by
  constructor
  · rintro ⟨f,thin,shape⟩
    by_cases live : viable (build g) h tails = true
    · right
      intro t used
      by_contra notBoth
      have left : one (build g) h.1 h.2 t = true := by
        cases h₁ : one (build g) h.1 h.2 t <;> simp_all [blockedSides]
      have right : one (build g) h.2 h.1 t = true := by
        cases h₂ : one (build g) h.2 h.1 t <;> simp_all [blockedSides]
      apply viable_group_obstructs width used live left right
      intro a b c ma mb mc
      exact (shape _).mp (BinaryCoreSummary.projected_majority f _ thin _ _ _
        ((shape _).mpr ma) ((shape _).mpr mb) ((shape _).mpr mc))
    · exact Or.inl (Bool.eq_false_of_not_eq_true live)
  · intro allowed
    by_cases empty : tails = []
    · subst tails
      refine ⟨g,width,fun a => ?_⟩
      simp only [group,List.map_nil,List.append_nil,Relative,CNF.eval_nil,and_true]
      constructor
      · rintro ⟨b,hb,agrees⟩
        exact (CNF.eval_congr (fun v used => agrees v (CNF.mem_distinctVars.mpr used))).symm.trans hb
      · intro h
        exact ⟨a,h,fun _ _ => rfl⟩
    let f := g ++ binaryGroup (build g) h tails
    have thin (r : Row) (used : r ∈ f) : r.length ≤ 2 := by
      rcases List.mem_append.mp used with prior | added
      · exact width r prior
      · by_cases live : viable (build g) h tails = true
        · rw [binaryGroup,ite_eq_left live] at added
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp added
          have good := allowed.resolve_left (by simp [live]) t ht
          cases l : one (build g) h.1 h.2 t <;> cases r : one (build g) h.2 h.1 t <;>
            simp_all [blockedSides]
        · rw [binaryGroup,ite_eq_right live] at added
          obtain rfl := List.mem_singleton.mp added
          exact le_rfl
    have meaning (a : Nat → Bool) : f.eval a = true ↔ Relative g h tails a := by
      simp only [f,CNF.eval_append,Bool.and_eq_true,Relative]
      exact and_congr_right fun model => by rw [binary_group_eval width model]
    have support (v : Nat) (see : v ∈ f.vars) : v ∈ (g ++ group h tails).distinctVars := by
      obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp see
      apply CNF.mem_distinctVars.mpr
      rcases List.mem_append.mp hr with prior | added
      · exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ prior,bit,lit⟩
      · by_cases headPossible : viable (build g) h tails = true
        · rw [binaryGroup,ite_eq_left headPossible] at added
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp added
          have found : (v,bit) ∈ triple h t := by
            cases l : one (build g) h.1 h.2 t <;> cases r : one (build g) h.2 h.1 t <;>
              simp [l,r,triple] at lit ⊢ <;> tauto
          exact CNF.mem_vars.mpr ⟨triple h t,List.mem_append_right _ (List.mem_map_of_mem ht),bit,found⟩
        · rw [binaryGroup,ite_eq_right headPossible] at added
          obtain rfl := List.mem_singleton.mp added
          obtain ⟨t,used⟩ := List.exists_mem_of_ne_nil tails empty
          have inTriple : (v,bit) ∈ triple h t :=
            (List.mem_pair.mp lit).elim (fun h => List.mem_cons.mpr (.inl h))
              (fun h => List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl h))))
          exact CNF.mem_vars.mpr ⟨triple h t,List.mem_append_right _ (List.mem_map_of_mem used),bit,inTriple⟩
    refine ⟨f,thin,fun a => ?_⟩
    constructor
    · rintro ⟨x,model,agrees⟩
      exact (meaning _).mp ((CNF.eval_congr (fun v used => agrees v (support v used))).symm.trans model)
    · intro model
      exact ⟨a,(meaning _).mpr model,fun _ _ => rfl⟩

theorem viable_two_tail_witness {o : Oracle} {h : Head} {tails : List Lit}
    (no : viable o h tails = false) :
    ∃ witness : List Lit,witness ⊆ tails ∧ witness.length ≤ 2 ∧ viable o h witness = false := by
  classical
  by_cases dead : o.1 = true
  · exact ⟨[],by simp,by simp,by simp [viable,ProjectedPins.Shared.check,dead]⟩
  · have alive := Bool.eq_false_of_not_eq_true dead
    let pins := denied h ++ tails
    have clash : ∃ x ∈ pins,∃ y ∈ pins,ProjectedPins.Shared.compatible o x y = false := by
      by_contra absent
      have each (x : Lit) (hx : x ∈ pins) (y : Lit) (hy : y ∈ pins) :
          ProjectedPins.Shared.compatible o x y = true := by
        cases found : ProjectedPins.Shared.compatible o x y
        · exact (absent ⟨x,hx,y,hy,found⟩).elim
        · rfl
      have checks : pins.all (fun x => pins.all (ProjectedPins.Shared.compatible o x)) = true :=
        List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr (each x hx)
      have model : viable o h tails = true := Bool.and_eq_true_iff.mpr ⟨by simp [alive],checks⟩
      exact Bool.false_ne_true (no.symm.trans model)
    obtain ⟨x,hx,y,hy,conflict⟩ := clash
    let witness := [x,y].filter tails.contains
    refine ⟨witness,fun t ht => List.contains_iff_mem.mp (List.mem_filter.mp ht).2,
      (List.length_filter_le ..).trans (show [x,y].length ≤ 2 from le_rfl),?_⟩
    have carried (t : Lit) (hit : t ∈ [x,y]) (inPins : t ∈ pins) : t ∈ denied h ++ witness := by
      rcases List.mem_append.mp inPins with port | tail
      · exact List.mem_append_left _ port
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hit,List.contains_iff_mem.mpr tail⟩)
    apply Bool.eq_false_of_not_eq_true
    intro accepts
    have both := (Bool.and_eq_true_iff.mp accepts).2
    have good := List.all_eq_true.mp (List.all_eq_true.mp both x (carried x (by simp) hx)) y
      (carried y (by simp) hy)
    exact Bool.false_ne_true (conflict.symm.trans good)

#print axioms viable_two_tail_witness
#print axioms viable_exact
#print axioms dead_head
#print axioms binary_group_eval
#print axioms viable_group_obstructs
#print axioms projected_exact

end CanonicalResidual.BinaryHeadBundles
