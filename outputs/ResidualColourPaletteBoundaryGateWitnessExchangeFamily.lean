import ResidualColourPaletteBoundaryGateWitnessExchangeSolver

/-! A cyclic family in which every choice of the reference cover must
change together, while the two replacement options for each row coincide
in their shared conflict profiles. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Family

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

def baseline (i : Nat) : Nat := 3*i+2

def alternate (i : Nat) (which : Bool) : Nat := 3*i + if which then 1 else 0

def choice (i : Nat) : Clause Nat :=
  [(alternate i false,true),(alternate i true,true),(baseline i,true)]

def links (n : Nat) : List (Nat × Nat) :=
  ((List.range (n+2)).map fun i => (i,i+1)) ++ [(n+2,0)]

def edges (n : Nat) : List (Nat × Nat) :=
  (baseline 0,baseline (n+2)) ::
    (links n).flatMap (fun (i,j) => [(alternate i false,baseline j),(alternate i true,baseline j)])

def forbid (p : Nat × Nat) : Clause Nat := [(p.1,false),(p.2,false)]

def board (n : Nat) : CNF Nat := (edges n).map forbid

def demands (n : Nat) : CNF Nat := (List.range (n+3)).map choice

def source (n : Nat) : CNF Nat := board n ++ demands n

def changed (n : Nat) (a : Nat → Bool) : Nat :=
  ((List.range (n+3)).filter fun i => !a (baseline i)).length

private theorem block_false {x y : Nat} {a : Nat → Bool}
    (satisfied : (forbid (x,y)).eval a = true) (on : a x = true) : a y = false := by
  simpa [forbid,Clause.eval_cons,Literal.eval,on] using satisfied

private theorem model_denial {n : Nat} {a : Nat → Bool} {x y : Nat}
    (valid : (board n).eval a = true) (edge : (x,y) ∈ edges n) :
    (forbid (x,y)).eval a = true :=
  (CNF.eval_eq_true_iff ..).mp valid _ (List.mem_map_of_mem (f := forbid) edge)

private theorem link_step {n : Nat} {a : Nat → Bool} {i j : Nat}
    (base : (board n).eval a = true) (cover : (demands n).eval a = true)
    (fromRow : i < n+3) (edge : (i,j) ∈ links n) (off : a (baseline i) = false) :
    a (baseline j) = false := by
  have inDemand : choice i ∈ demands n := List.mem_map_of_mem (List.mem_range.mpr fromRow)
  have yes := (CNF.eval_eq_true_iff ..).mp cover _ inDemand
  obtain ⟨l,found,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have pick : ∃ bit : Bool,a (alternate i bit) = true := by
    simp only [choice,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl
    · exact ⟨false,on⟩
    · exact ⟨true,on⟩
    · exact (Bool.false_ne_true (off.symm.trans on)).elim
  obtain ⟨bit,enabled⟩ := pick
  have link : (alternate i bit,baseline j) ∈ edges n := by
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨(i,j),edge,by cases bit <;> simp⟩
  exact block_false (model_denial base link) enabled

theorem every_choice_changes {n : Nat} {a : Nat → Bool} (valid : (source n).eval a = true) :
    ∀ i < n+3,a (baseline i) = false := by
  obtain ⟨base,cover⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans valid)
  have first : a (baseline 0) = false := by
    cases on : a (baseline 0)
    · rfl
    · have lastOff := block_false (model_denial base (show (baseline 0,baseline (n+2)) ∈ edges n
          from List.mem_cons_self)) on
      have circle : (n+2,0) ∈ links n := List.mem_append_right _ List.mem_cons_self
      exact on.symm.trans (link_step base cover (by omega) circle lastOff)
  intro i size
  induction i with
  | zero => exact first
  | succ i ih =>
    have forward : (i,i+1) ∈ links n := List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
    exact link_step base cover (by omega) forward (ih (by omega))

theorem change_distance {n : Nat} {a : Nat → Bool} (valid : (source n).eval a = true) :
    changed n a = n+3 := by
  have uniform : ∀ i ∈ List.range (n+3), (!a (baseline i)) = true := fun i h =>
    by simp [every_choice_changes valid i (List.mem_range.mp h)]
  rw [changed,List.filter_eq_self.mpr uniform,List.length_range]

theorem family_satisfiable (n : Nat) : (source n).Satisfiable := by
  let a (v : Nat) : Bool := v % 3 == 0
  have off (i : Nat) : a (baseline i) = false := by simp [a,baseline,Nat.add_mod]
  have on (i : Nat) : a (alternate i false) = true := by simp [a,alternate]
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with inBoard | inChoices
  · obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp inBoard
    rcases List.mem_cons.mp hp with rfl | tail
    · simp [forbid,Clause.eval_cons,Literal.eval,off]
    · obtain ⟨⟨i,j⟩,_,member⟩ := List.mem_flatMap.mp tail
      rcases List.mem_cons.mp member with same | last
      · subst pair
        simp [forbid,Clause.eval_cons,Literal.eval,off]
      · obtain rfl := List.mem_singleton.mp last
        simp [forbid,Clause.eval_cons,Literal.eval,off]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inChoices
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(alternate i false,true),List.mem_cons_self,on i⟩

theorem board_binary (n : Nat) : Binary (board n) := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

def baselinePins (n : Nat) : Clause Nat := (List.range (n+3)).map fun i => (baseline i,true)

theorem baseline_covers (n : Nat) : covers (demands n,baselinePins n) = true := by
  apply covers_exact.mpr
  intro r hr
  obtain ⟨i,range,rfl⟩ := List.mem_map.mp hr
  exact ⟨(baseline i,true),by simp [choice],List.mem_map_of_mem range⟩

theorem no_single_repair (n : Nat) (candidates : Clause Nat) :
    repair (build (board n),demands n,baselinePins n,candidates) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,hl,t,ht,covered,clean⟩ := repair_exact.mp hit
  have live : (board n).Satisfiable := by
    obtain ⟨a,model⟩ := family_satisfiable n
    exact ⟨a,(Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)).1⟩
  obtain ⟨a,base,pinned⟩ := extend_pins (board_binary n) live clean
  have model : (source n).eval a = true := by
    have all : (demands n).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨l,used,selected⟩ := covers_exact.mp covered r hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,pinned l selected⟩
    simp [source,CNF.eval_append,base,all]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  let j := if i = 0 then 1 else 0
  have jRange : j < n+3 := by dsimp [j]; split <;> omega
  have different : j ≠ i := by dsimp [j]; split <;> omega
  have inRest : (baseline j,true) ∈ removeLiteral (baselinePins n,(baseline i,true)) := by
    apply remove_mem.mpr
    refine ⟨List.mem_map_of_mem (List.mem_range.mpr jRange),?_⟩
    intro same
    have values := congrArg Prod.fst same
    dsimp [baseline] at values
    exact different (by omega)
  have on : a (baseline j) = true := pinned _ (List.mem_cons_of_mem _ inRest)
  exact Bool.false_ne_true ((every_choice_changes model j jRange).symm.trans on)

private theorem edges_no_loop {n : Nat} {p : Nat × Nat} (edge : p ∈ edges n) : p.1 ≠ p.2 := by
  rcases List.mem_cons.mp edge with rfl | tail
  · simp [baseline]
  · obtain ⟨⟨i,j⟩,_,member⟩ := List.mem_flatMap.mp tail
    rcases List.mem_cons.mp member with rfl | last
    · dsimp [alternate,baseline]
      omega
    · obtain rfl := List.mem_singleton.mp last
      dsimp [alternate,baseline]
      omega

private theorem positive_conflict {n x y : Nat} :
    conflict (build (board n),(x,true),(y,true)) = true ↔ (x,y) ∈ edges n ∨ (y,x) ∈ edges n := by
  constructor
  · intro found
    by_contra none
    let a (v : Nat) : Bool := (v == x) || (v == y)
    have base : (board n).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨⟨p,q⟩,edge,rfl⟩ := List.mem_map.mp hr
      by_cases ph : a p = true
      · have qh : a q = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          have pxy : p = x ∨ p = y := by simpa [a] using ph
          have qxy : q = x ∨ q = y := by simpa [a] using yes
          have apart := edges_no_loop edge
          rcases pxy with rfl | rfl <;> rcases qxy with rfl | rfl
          · exact apart rfl
          · exact none (.inl edge)
          · exact none (.inr edge)
          · exact apart rfl
        simp [forbid,Clause.eval_cons,Literal.eval,ph,qh]
      · simp [forbid,Clause.eval_cons,Literal.eval,Bool.eq_false_iff.mpr ph]
    have live : BinaryClauseMinimum.Model (board n) [(x,true),(y,true)] := ⟨a,base,by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> simp [a]⟩
    exact Bool.false_ne_true (((pair_compatible (board_binary n) _ _).mpr live).symm.trans found)
  · intro edge
    by_contra missed
    have open_ := Bool.eq_false_iff.mpr missed
    obtain ⟨a,base,values⟩ := (pair_compatible (board_binary n) _ _).mp open_
    have xOn : a x = true := values _ List.mem_cons_self
    have yOn : a y = true := values _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases edge with left | right
    · exact Bool.false_ne_true ((block_false (model_denial base left) xOn).symm.trans yOn)
    · exact Bool.false_ne_true ((block_false (model_denial base right) yOn).symm.trans xOn)

private theorem alt_left_edge {n i t : Nat} (bit : Bool) :
    (alternate i bit,t) ∈ edges n ↔ ∃ j,(i,j) ∈ links n ∧ t = baseline j := by
  constructor
  · intro before
    rcases List.mem_cons.mp before with head | tail
    · have same := congrArg Prod.fst head
      cases bit <;> dsimp [alternate,baseline] at same <;> omega
    · obtain ⟨⟨a,j⟩,link,listed⟩ := List.mem_flatMap.mp tail
      have parts : (alternate i bit,t) = (alternate a false,baseline j) ∨
          (alternate i bit,t) = (alternate a true,baseline j) := by simpa using listed
      rcases parts with one | two
      · have first := congrArg Prod.fst one
        have eqI : i = a := by cases bit <;> dsimp [alternate] at first <;> omega
        exact ⟨j,eqI.symm ▸ link,congrArg Prod.snd one⟩
      · have first := congrArg Prod.fst two
        have eqI : i = a := by cases bit <;> dsimp [alternate] at first <;> omega
        exact ⟨j,eqI.symm ▸ link,congrArg Prod.snd two⟩
  · rintro ⟨j,linked,rfl⟩
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨(i,j),linked,by cases bit <;> simp⟩

private theorem alt_right_absent {n i t : Nat} (bit : Bool) : (t,alternate i bit) ∉ edges n := by
  intro before
  rcases List.mem_cons.mp before with head | tail
  · have same := congrArg Prod.snd head
    cases bit <;> dsimp [alternate,baseline] at same <;> omega
  · obtain ⟨⟨a,j⟩,_,listed⟩ := List.mem_flatMap.mp tail
    have parts : (t,alternate i bit) = (alternate a false,baseline j) ∨
        (t,alternate i bit) = (alternate a true,baseline j) := by simpa using listed
    rcases parts with h | h <;>
      have same := congrArg Prod.snd h <;> cases bit <;> dsimp [alternate,baseline] at same <;> omega

private theorem alternates_conflict_equal (n i t : Nat) :
    conflict (build (board n),(alternate i false,true),(t,true)) =
    conflict (build (board n),(alternate i true,true),(t,true)) := by
  apply Bool.eq_iff_iff.mpr
  rw [positive_conflict,positive_conflict]
  simp only [alt_right_absent,or_false,alt_left_edge]

private theorem alternate_membership (i j : Nat) (bit : Bool) :
    (alternate i bit,true) ∈ choice j ↔ i = j := by
  constructor
  · intro h
    simp only [choice,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h <;>
      have eq := congrArg Prod.fst h <;> cases bit <;> dsimp [alternate,baseline] at eq <;> omega
  · rintro rfl
    cases bit <;> simp [choice]

theorem alternatives_same_profile (n i : Nat) :
    let data := Quotient.census (build (board n),demands n)
    Quotient.signature (data,(alternate i false,true)) =
      Quotient.signature (data,(alternate i true,true)) := by
  dsimp only
  apply Quotient.signature_exact.mpr
  constructor
  · intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem,alternate_membership,alternate_membership]
  · intro l hl
    have h : l ∈ (demands n).flatten := List.mem_dedup.mp hl
    obtain ⟨r,hr,mem⟩ := List.mem_flatten.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    simp only [choice,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact alternates_conflict_equal _ _ _

theorem family_binary_quotient (n : Nat) :
    ∀ r ∈ Quotient.project (build (board n),demands n),r.length ≤ 2 := by
  apply Quotient.project_binary_of_profiles
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  let data := Quotient.census (build (board n),demands n)
  have twin := alternatives_same_profile n i
  refine ⟨Quotient.signature (data,(alternate i false,true)),
    Quotient.signature (data,(baseline i,true)),?_⟩
  intro l hl
  simp only [choice,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons.mpr (.inl twin.symm)
  · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem family_binary_answer (n : Nat) :
    binaryAnswer (board n,Quotient.project (build (board n),demands n)) = some true := by
  let short := Quotient.project (build (board n),demands n)
  have small : short.all (fun r => Decidable.decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (family_binary_quotient n r hr))
  have thin : Binary (board n ++ short) := by
    intro r hr
    rcases List.mem_append.mp hr with b | p
    · exact board_binary n r b
    · exact family_binary_quotient n r p
  have live : (board n ++ short).Satisfiable := (Quotient.project_exact (board_binary n)).mpr (family_satisfiable n)
  have fail : (build (board n ++ short)).1 = false :=
    Bool.eq_false_iff.mpr (fun bad => (conflict_exact thin).mp bad live)
  change binaryAnswer (board n,short) = _
  simp [binaryAnswer,small,fail]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Family