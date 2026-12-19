import ResidualColourPaletteBoundaryGateWitnessDominanceBlockersNative

/-! Each failed replacement contributes a retained blocker. A pair of
alternatives covers every admissible retained assignment exactly when no
blocker of one alternative can coexist with a blocker of the other. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

abbrev Pair := Record × Record
abbrev Query := Oracle × Book

def separated (o : Oracle) (left right : Clause Nat) : Bool :=
  left.all fun u => right.all fun v => conflict (o,u,v)

def gate (o : Oracle) (p : Pair) : Bool :=
  (p.1.1.2 == p.2.1.2) && (p.1.1.1 != p.2.1.1) &&
  (!conflict (o,p.1.1.1,p.1.1.1) && !conflict (o,p.2.1.1,p.2.1.1)) &&
  separated o (removeLiteral (p.1.2,p.1.1.2)) (removeLiteral (p.2.2,p.1.1.2))

def forLeft (q : Query × Record) : Option Pair :=
  (q.1.2.find? fun e => gate q.1.1 (q.2,e)).map (fun e => (q.2,e))

def choose (q : Query) : Option Pair :=
  q.2.findSome? fun e => forLeft (q,e)

def survivors (rs : CNF Nat) (x : Lit) : Clause Nat := removeLiteral (alphabet rs,x)

def cut (rs : CNF Nat) (x : Lit) : CNF Nat :=
  rs.map fun r => narrowRow (survivors rs x,r)

def Lists (o : Oracle) (alpha : Clause Nat) (x y : Lit) (bs : Clause Nat) : Prop :=
  ∀ t,t ∈ bs ↔ t ∈ alpha ∧ blocked o (y,x) t = true

def CoversExtensions (b : CNF Nat) (alpha : Clause Nat) (x y z : Lit) : Prop :=
  ∀ ps : Clause Nat, ps ⊆ alpha → BinaryClauseMinimum.Model b (x::ps) →
    BinaryClauseMinimum.Model b (y::ps) ∨ BinaryClauseMinimum.Model b (z::ps)

theorem separated_exact {o : Oracle} {left right : Clause Nat} :
    separated o left right = true ↔ ∀ u ∈ left,∀ v ∈ right,conflict (o,u,v) = true := by
  simp only [separated,List.all_eq_true]

private theorem model_pair {b : CNF Nat} (thin : Binary b) {ps : Clause Nat} (model : BinaryClauseMinimum.Model b ps)
    {u v : Lit} (hu : u ∈ ps) (hv : v ∈ ps) :
    conflict (build b,u,v) = false := by
  obtain ⟨a,base,on⟩ := model
  refine (pair_compatible thin u v).mpr ⟨a,base,fun l hl => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl
  · exact on _ hu
  · exact on _ hv

private theorem pair_reverse {b : CNF Nat} (thin : Binary b) {u v : Lit}
    (h : conflict (build b,u,v) = false) : conflict (build b,v,u) = false :=
  model_pair thin ((pair_compatible thin u v).mp h) (by simp) (by simp)

private theorem live_single {b : CNF Nat} (thin : Binary b) {u : Lit}
    (h : conflict (build b,u,u) = false) : b.Satisfiable := by
  obtain ⟨a,base,_⟩ := (pair_compatible thin u u).mp h
  exact ⟨a,base⟩

theorem extend_iff_no_blocker {b : CNF Nat} (thin : Binary b) {alpha ps bs : Clause Nat} {x y : Lit}
    (lists : Lists (build b) alpha x y bs) (viable : conflict (build b,y,y) = false)
    (inside : ps ⊆ alpha) (prior : BinaryClauseMinimum.Model b (x::ps)) :
    BinaryClauseMinimum.Model b (y::ps) ↔ ∀ t ∈ ps,t ∉ bs := by
  constructor
  · intro new t ht seen
    have yes := (lists t).mp seen
    have hy := model_pair thin new List.mem_cons_self (List.mem_cons_of_mem _ ht)
    simp [blocked,hy] at yes
  · intro good
    have fits (t : Lit) (ht : t ∈ ps) : conflict (build b,y,t) = false := by
      have xFits := model_pair thin prior List.mem_cons_self (List.mem_cons_of_mem _ ht)
      apply Bool.eq_false_iff.mpr
      intro yBad
      exact good t ht ((lists t).mpr ⟨inside ht,by simp [blocked,xFits,yBad]⟩)
    apply extend_pins thin (live_single thin viable)
    apply conflict_free_iff.mpr
    intro u hu v hv
    rcases List.mem_cons.mp hu with rfl | fromU <;>
      rcases List.mem_cons.mp hv with rfl | fromV
    · exact viable
    · exact fits _ fromV
    · exact pair_reverse thin (fits _ fromU)
    · exact model_pair thin prior (List.mem_cons_of_mem _ fromU) (List.mem_cons_of_mem _ fromV)

private theorem extend_three {b : CNF Nat} (thin : Binary b) {x u v : Lit}
    (xu : conflict (build b,x,u) = false) (xv : conflict (build b,x,v) = false)
    (uv : conflict (build b,u,v) = false) : BinaryClauseMinimum.Model b [x,u,v] := by
  have left := (pair_compatible thin x u).mp xu
  have right := (pair_compatible thin x v).mp xv
  have cross := (pair_compatible thin u v).mp uv
  have sat : b.Satisfiable := by
    obtain ⟨a,base,_⟩ := left
    exact ⟨a,base⟩
  apply extend_pins thin sat
  apply conflict_free_iff.mpr
  intro l hl m hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl hm
  rcases hl with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl
  · exact model_pair thin left List.mem_cons_self List.mem_cons_self
  · exact xu
  · exact xv
  · exact pair_reverse thin xu
  · exact model_pair thin cross List.mem_cons_self List.mem_cons_self
  · exact uv
  · exact pair_reverse thin xv
  · exact pair_reverse thin uv
  · exact model_pair thin right (by simp) (by simp)

theorem gate_characterization {b : CNF Nat} (thin : Binary b)
    {alpha left right : Clause Nat} {x y z : Lit}
    (ly : Lists (build b) alpha x y left) (lz : Lists (build b) alpha x z right)
    (vy : conflict (build b,y,y) = false) (vz : conflict (build b,z,z) = false) :
    separated (build b) left right = true ↔ CoversExtensions b alpha x y z := by
  constructor
  · intro sep ps inside initial
    by_cases clear : ∀ t ∈ ps,t ∉ left
    · exact .inl ((extend_iff_no_blocker thin ly vy inside initial).mpr clear)
    · push Not at clear
      obtain ⟨u,hu,lu⟩ := clear
      right
      apply (extend_iff_no_blocker thin lz vz inside initial).mpr
      intro v hv rv
      have bad := separated_exact.mp sep u lu v rv
      have good := model_pair thin initial (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)
      rw [good] at bad
      contradiction
  · intro all
    apply separated_exact.mpr
    intro u hu v hv
    have left := (ly u).mp hu
    have right := (lz v).mp hv
    have xu : conflict (build b,x,u) = false := by
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp left.2).1
    have xv : conflict (build b,x,v) = false := by
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp right.2).1
    cases hit : conflict (build b,u,v)
    · exfalso
      have inside : [u,v] ⊆ alpha := List.cons_subset.mpr ⟨left.1,List.cons_subset.mpr ⟨right.1,List.nil_subset _⟩⟩
      have before : BinaryClauseMinimum.Model b (x::[u,v]) := extend_three thin xu xv hit
      rcases all [u,v] inside before with canY | canZ
      · exact (extend_iff_no_blocker thin ly vy inside before |>.mp canY u (by simp)) hu
      · exact (extend_iff_no_blocker thin lz vz inside before |>.mp canZ v (by simp)) hv
    · rfl

theorem survivors_exact {rs : CNF Nat} {x l : Lit} :
    l ∈ survivors rs x ↔ l ∈ alphabet rs ∧ l ≠ x :=
  remove_mem

theorem restricted_blockers {o : Oracle} {rs : CNF Nat} {x y : Lit} {bs : Clause Nat}
    (lists : Lists o (alphabet rs) x y bs) :
    Lists o (survivors rs x) x y (removeLiteral (bs,x)) := by
  intro t
  rw [remove_mem,survivors_exact,lists]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem choose_some {o : Oracle} {cs : Book} {p : Pair} (chosen : choose (o,cs) = some p) :
    p.1 ∈ cs ∧ p.2 ∈ cs ∧ gate o p = true := by
  change cs.findSome? (fun e => forLeft ((o,cs),e)) = some p at chosen
  obtain ⟨pre,e,post,decomp,pass,_⟩ := List.findSome?_eq_some_iff.mp chosen
  have inBook : e ∈ cs := by rw [decomp]; exact List.mem_append_right _ List.mem_cons_self
  change (cs.find? (fun r => gate o (e,r))).map (fun r => (e,r)) = some p at pass
  obtain ⟨r,ok,rfl⟩ := Option.map_eq_some_iff.mp pass
  exact ⟨inBook,List.mem_of_find?_eq_some ok,List.find?_some (p := fun r => gate o (e,r)) ok⟩

theorem gate_ok {b : CNF Nat} {rs : CNF Nat} (thin : Binary b) {cs : Book} {p : Pair}
    (valid : Correct (build b) rs cs) (hx : p.1 ∈ cs) (hy : p.2 ∈ cs) (yes : gate (build b) p = true) :
    let x := p.1.1.2
    let y := p.1.1.1
    let z := p.2.1.1
    x ∈ alphabet rs ∧ y ≠ x ∧ z ≠ x ∧
      hits rs (y,x) = true ∧ hits rs (z,x) = true ∧ CoversExtensions b (survivors rs x) x y z := by
  rcases p with ⟨⟨⟨y,x⟩,left⟩,⟨⟨z,w⟩,right⟩⟩
  simp only [gate,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at yes
  obtain ⟨⟨⟨rfl,_⟩,vy,vz⟩,sep⟩ := yes
  obtain ⟨_,live,ny,coverY,leftOK⟩ := valid.1 _ _ hx
  obtain ⟨_,_,nz,coverZ,rightOK⟩ := valid.1 _ _ hy
  exact ⟨live,ny,nz,coverY,coverZ,
    (gate_characterization thin (restricted_blockers leftOK) (restricted_blockers rightOK) vy vz).mp sep⟩

theorem cut_exact {b rs : CNF Nat} {x y z : Lit}
    (yx : y ≠ x) (zx : z ≠ x) (cy : hits rs (y,x) = true) (cz : hits rs (z,x) = true)
    (enough : CoversExtensions b (survivors rs x) x y z) :
    (b ++ cut rs x).Satisfiable ↔ (b ++ rs).Satisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨base,short⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans good)
    have full : rs.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have row := (CNF.eval_eq_true_iff ..).mp short _ (List.mem_map_of_mem hr)
      obtain ⟨l,there,on⟩ := (Clause.eval_eq_true_iff ..).mp row
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(narrowRow_exact.mp there).1,on⟩
    exact ⟨a,by simp [CNF.eval_append,base,full]⟩
  · rintro ⟨a,good⟩
    obtain ⟨base,full⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans good)
    let kept := (survivors rs x).filter fun t => a t.1 == t.2
    have known {l : Lit} (used : l ∈ kept) : a l.1 = l.2 :=
      beq_iff_eq.mp (List.mem_filter.mp used).2
    have inside : kept ⊆ survivors rs x := List.filter_sublist.subset
    have cover {v : Lit} (diff : v ≠ x) (all : hits rs (v,x) = true) (done : BinaryClauseMinimum.Model b (v::kept)) :
        (b ++ cut rs x).Satisfiable := by
      obtain ⟨model,before,pins⟩ := done
      have rows : (cut rs x).eval model = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨prior,pr,rfl⟩ := List.mem_map.mp hr
        obtain ⟨t,ht,old⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ pr)
        by_cases pick : t = x
        · subst t
          have linked := hits_exact.mp all _ pr ht
          have present : v ∈ alphabet rs := alphabet_exact.mpr (List.mem_flatten.mpr ⟨prior,pr,linked⟩)
          exact (Clause.eval_eq_true_iff ..).mpr
            ⟨v,narrowRow_exact.mpr ⟨linked,survivors_exact.mpr ⟨present,diff⟩⟩,pins _ List.mem_cons_self⟩
        · have present : t ∈ alphabet rs := alphabet_exact.mpr (List.mem_flatten.mpr ⟨prior,pr,ht⟩)
          have survives := survivors_exact.mpr ⟨present,pick⟩
          have seen : t ∈ kept := List.mem_filter.mpr ⟨survives,beq_iff_eq.mpr old⟩
          exact (Clause.eval_eq_true_iff ..).mpr
            ⟨t,narrowRow_exact.mpr ⟨ht,survives⟩,pins _ (List.mem_cons_of_mem _ seen)⟩
      exact ⟨model,by simp [CNF.eval_append,before,rows]⟩
    by_cases on : a x.1 = x.2
    · have current : BinaryClauseMinimum.Model b (x::kept) := ⟨a,base,fun l hl => by
        rcases List.mem_cons.mp hl with rfl | old
        · exact on
        · exact known old⟩
      rcases enough kept inside current with left | right
      · exact cover yx cy left
      · exact cover zx cz right
    · have rows : (cut rs x).eval a = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨prior,pr,rfl⟩ := List.mem_map.mp hr
        obtain ⟨t,ht,old⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ pr)
        have differs : t ≠ x := fun h => on (h ▸ old)
        have present : t ∈ alphabet rs := alphabet_exact.mpr (List.mem_flatten.mpr ⟨prior,pr,ht⟩)
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨t,narrowRow_exact.mpr ⟨ht,survivors_exact.mpr ⟨present,differs⟩⟩,old⟩
      exact ⟨a,by simp [CNF.eval_append,base,rows]⟩

theorem chosen_cut_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book} {p : Pair}
    (valid : Correct (build b) rs cs) (chosen : choose (build b,cs) = some p) :
    (b ++ cut rs p.1.1.2).Satisfiable ↔ (b ++ rs).Satisfiable := by
  obtain ⟨left,right,yes⟩ := choose_some chosen
  obtain ⟨_,ny,nz,cy,cz,exact_⟩ := gate_ok thin valid left right yes
  exact cut_exact ny nz cy cz exact_

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay
