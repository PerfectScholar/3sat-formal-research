
import ResidualPrivateWireContractionSchedule

/-! Count literal occurrences to distinguish existing variables from generated wires. -/
namespace CanonicalResidual.PrivateWireContraction.Recovery

open Cslib.Logic.PL
open PropagationRepair (opposite)
open TwoTerminal (localRows outsideRows touches mem_local mem_outside)

structure Block where
  rows : CNF Nat
  wires : WirePair

def Block.core (b : Block) : Clause Nat := b.rows.flatMap (exterior b.wires)

def inventory (bs : List Block) : List Nat := bs.flatMap fun b => names b.wires

def rows (bs : List Block) : CNF Nat := bs.flatMap Block.rows

def cores (bs : List Block) : CNF Nat := bs.map Block.core

structure Ready (bs : List Block) (done : CNF Nat) : Prop where
  own : ∀ b ∈ bs, incident b.rows b.wires = b.rows ∧ valid b.rows b.wires = true
  unique : (inventory bs).Nodup
  disjoint : (inventory bs).Disjoint (cores bs ++ done : CNF Nat).vars
  count : ∀ n, (cores bs ++ done : CNF Nat).vars.count n ≠ 2

theorem vars_perm {f g : CNF Nat} (h : f.Perm g) : f.vars.Perm g.vars :=
  h.flatten.map Prod.fst

private theorem vars_append (f g : CNF Nat) : (f ++ g : CNF Nat).vars = f.vars ++ g.vars := by
  simp [CNF.vars,List.flatten_append]

theorem core_vars (b : Block) :
    CNF.vars [b.core] = b.rows.vars.filter (fun n => !(names b.wires).contains n) := by
  have one (r : Clause Nat) : (exterior b.wires r).map Prod.fst =
      (r.map Prod.fst).filter (fun n => !(names b.wires).contains n) := by
    rw [List.filter_map]
    rfl
  change (b.rows.flatMap (exterior b.wires) ++ []).map Prod.fst = _
  rw [List.append_nil,List.map_flatMap]
  conv_rhs => simp only [CNF.vars,List.map_flatten,← List.flatMap_def]
  change b.rows.flatMap (fun r => (exterior b.wires r).map Prod.fst) =
    (b.rows.flatMap (List.map Prod.fst)).filter (fun n => !(names b.wires).contains n)
  rw [List.filter_flatMap]
  exact List.flatMap_congr (fun r _ => one r)

private theorem core_count (b : Block) {n : Nat} (away : n ∉ names b.wires) :
    (CNF.vars [b.core]).count n = b.rows.vars.count n := by
  rw [core_vars]
  have keep : !(names b.wires).contains n = true := by simp [away]
  exact List.count_filter keep

private theorem core_or_wire (b : Block) {n : Nat} (used : n ∈ b.rows.vars) :
    n ∈ names b.wires ∨ n ∈ CNF.vars [b.core] := by
  by_cases h : n ∈ names b.wires
  · exact .inl h
  · exact .inr (by rw [core_vars]; exact List.mem_filter.mpr ⟨used,by simp [h]⟩)

private theorem count_vars_rows {bs : List Block} {n : Nat} (away : n ∉ inventory bs) :
    (rows bs).vars.count n = (cores bs).vars.count n := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    have left : n ∉ names b.wires := fun h => away (List.mem_append_left _ h)
    have right : n ∉ inventory tail := fun h => away (List.mem_append_right _ h)
    change (b.rows ++ rows tail : CNF Nat).vars.count n = (CNF.vars ([b.core] ++ cores tail)).count n
    rw [vars_append,vars_append,List.count_append,List.count_append,ih right,core_count b left]

private theorem outside_misses {f : CNF Nat} {q : WirePair} {n : Nat} (inside : n ∈ names q) :
    n ∉ (outsideRows f (names q)).vars := by
  intro used
  obtain ⟨r,hr,s,hit⟩ := CNF.mem_vars.mp used
  exact (mem_outside.mp hr).2 (n,s) hit inside

private theorem internal_count {q : WirePair} {n : Nat} (inside : n ∈ names q) (r : Clause Nat) :
    (r.map Prod.fst).count n = ((internal q r).map Prod.fst).count n := by
  have p := (List.filter_append_perm (fun l : Literal Nat => (names q).contains l.1) r).map Prod.fst
  have eq := p.count_eq n
  change ((internal q r ++ exterior q r).map Prod.fst).count n = (r.map Prod.fst).count n at eq
  rw [List.map_append,List.count_append] at eq
  have away : n ∉ (exterior q r).map Prod.fst := by
    intro hn
    obtain ⟨l,hl,atName⟩ := List.mem_map.mp hn
    have need := (List.mem_filter.mp hl).2
    simp [atName,inside] at need
  rw [List.count_eq_zero.mpr away,Nat.add_zero] at eq
  exact eq.symm

theorem valid_count {f : CNF Nat} {q : WirePair} (h : valid f q = true) {n : Nat}
    (inside : n ∈ names q) : f.vars.count n = 2 := by
  obtain ⟨l,m,r,p,hl,hm,hr⟩ := three_rows h
  have parted : (incident f q ++ outsideRows f (names q) : CNF Nat).Perm f :=
    List.filter_append_perm (touches (names q)) f
  have full := (vars_perm parted).count_eq n
  rw [vars_append,List.count_append,List.count_eq_zero.mpr (outside_misses (f := f) inside),Nat.add_zero] at full
  rw [← full,← (vars_perm p).count_eq n]
  simp only [CNF.vars,List.flatten_cons,List.flatten_nil,List.append_nil]
  simp only [List.map_append,List.count_append,internal_count inside l,internal_count inside m,
    internal_count inside r,hl,hr]
  have apart := (valid_iff.mp h).1
  have order : internal q m = [opposite q.1,q.2] ∨ internal q m = [q.2,opposite q.1] := by
    simpa only [middle,Bool.or_eq_true,beq_iff_eq] using hm
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl <;> rcases order with order | order <;>
    simp [order,opposite,apart,apart.symm]

private theorem accepted_is_wire {bs : List Block} {done : CNF Nat} (ok : Ready bs done)
    {q : WirePair} (h : valid (rows bs ++ done) q = true) {n : Nat} (inside : n ∈ names q) :
    n ∈ inventory bs := by
  by_contra away
  apply ok.count n
  have exact2 := valid_count h inside
  simpa only [vars_append,List.count_append,count_vars_rows away] using exact2

private theorem two_names {a b c d : Nat} (apart : a ≠ b) (ha : a ∈ [c,d]) (hb : b ∈ [c,d]) :
    ∀ n, n ∈ [a,b] ↔ n ∈ [c,d] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb ⊢
  grind

private theorem wires_in_one_block {bs : List Block} {done : CNF Nat} (ok : Ready bs done)
    {q : WirePair} (h : valid (rows bs ++ done) q = true) :
    ∃ b ∈ bs, ∀ n, n ∈ names q ↔ n ∈ names b.wires := by
  have n1 : q.1.1 ∈ inventory bs := accepted_is_wire ok h (by simp [names])
  have n2 : q.2.1 ∈ inventory bs := accepted_is_wire ok h (by simp [names])
  obtain ⟨m,hm,mid⟩ := (valid_iff.mp h).2.2.2.2.1
  have get : opposite q.1 ∈ m ∧ q.2 ∈ m := by
    have sub : internal q m ⊆ m := List.filter_sublist.subset
    simp only [middle,Bool.or_eq_true,beq_iff_eq] at mid
    rcases mid with mid | mid <;> exact ⟨sub (by simp [mid]),sub (by simp [mid])⟩
  have seen := (mem_local.mp hm).1
  rcases List.mem_append.mp seen with inRows | inDone
  · obtain ⟨b,hb,found⟩ := List.mem_flatMap.mp inRows
    have local1 : q.1.1 ∈ b.rows.vars := CNF.mem_vars.mpr ⟨m,found,!q.1.2,get.1⟩
    have local2 : q.2.1 ∈ b.rows.vars := CNF.mem_vars.mpr ⟨m,found,q.2.2,get.2⟩
    have forbid {n : Nat} (hw : n ∈ inventory bs) (hc : n ∈ CNF.vars [b.core]) : False := by
      have used : n ∈ (cores bs ++ done : CNF Nat).vars := by
        obtain ⟨r,hr,s,atR⟩ := CNF.mem_vars.mp hc
        obtain rfl := List.mem_singleton.mp hr
        exact CNF.mem_vars.mpr ⟨b.core,List.mem_append_left _ (List.mem_map_of_mem hb),s,atR⟩
      exact List.disjoint_left.mp ok.disjoint hw used
    have s1 := (core_or_wire b local1).resolve_right (forbid n1)
    have s2 := (core_or_wire b local2).resolve_right (forbid n2)
    exact ⟨b,hb,two_names (valid_iff.mp h).1 s1 s2⟩
  · have bad := CNF.mem_vars.mpr ⟨m,List.mem_append_right (cores bs) inDone,!q.1.2,get.1⟩
    exact (List.disjoint_left.mp ok.disjoint n1 bad).elim

private theorem delete_inventory (before after : List Block) (b : Block) :
    (inventory (before ++ b :: after)).Perm (names b.wires ++ inventory (before ++ after)) := by
  simp only [inventory,List.flatMap_append,List.flatMap_cons]
  exact List.perm_append_comm_assoc _ _ _

private theorem away_rows {bs : List Block} {done : CNF Nat} {hidden : List Nat}
    (apart : hidden.Disjoint (inventory bs)) (safe : hidden.Disjoint (cores bs ++ done : CNF Nat).vars) :
    ∀ r ∈ rows bs ++ done, touches hidden r = false := by
  intro r hr
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,hl,hiddenL⟩ := (TwoTerminal.touches_iff ..).mp hit
  rcases List.mem_append.mp hr with fromRows | fromDone
  · obtain ⟨b,hb,atB⟩ := List.mem_flatMap.mp fromRows
    rcases core_or_wire b (CNF.mem_vars.mpr ⟨r,atB,l.2,hl⟩) with own | keep
    · exact List.disjoint_left.mp apart hiddenL (List.mem_flatMap.mpr ⟨b,hb,own⟩)
    · obtain ⟨s,hs,t,ht⟩ := CNF.mem_vars.mp keep
      obtain rfl := List.mem_singleton.mp hs
      exact List.disjoint_left.mp safe hiddenL (CNF.mem_vars.mpr
        ⟨_,List.mem_append_left _ (List.mem_map_of_mem hb),t,ht⟩)
  · exact List.disjoint_left.mp safe hiddenL (CNF.mem_vars.mpr
      ⟨r,List.mem_append_right _ fromDone,l.2,hl⟩)

private theorem survivor_perm (before after : List Block) (b : Block) (done : CNF Nat) :
    (cores (before ++ after) ++ (done ++ [b.core]) : CNF Nat).Perm
      (cores (before ++ b :: after) ++ done) := by
  simp only [cores,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  apply List.Perm.append_left
  rw [← List.append_assoc]
  exact List.perm_append_singleton _ _

private theorem reduced_ready {before after : List Block} {b : Block} {done : CNF Nat}
    (ok : Ready (before ++ b :: after) done) :
    Ready (before ++ after) (done ++ [b.core]) := by
  have permutation := delete_inventory before after b
  have enough := List.nodup_append.mp (permutation.nodup_iff.mp ok.unique)
  have survivors := vars_perm (survivor_perm before after b done)
  have incl : before ++ after ⊆ before ++ b :: after := by
    intro row used
    simpa only [List.mem_append,List.mem_cons] using (List.mem_append.mp used).imp id Or.inr
  refine ⟨fun row used => ok.own row (incl used),enough.2.1,?_,?_⟩
  · apply List.disjoint_left.mpr
    intro n hn used
    exact List.disjoint_left.mp ok.disjoint
      (permutation.mem_iff.mpr (List.mem_append_right _ hn)) (survivors.mem_iff.mp used)
  · intro n
    rw [survivors.count_eq n]
    exact ok.count n

private theorem split_views {before after : List Block} {b : Block} {done : CNF Nat}
    (ok : Ready (before ++ b :: after) done) :
    incident (rows (before ++ b :: after) ++ done) b.wires = b.rows ∧
      outsideRows (rows (before ++ b :: after) ++ done) (names b.wires) = rows (before ++ after) ++ done := by
  have separated : (names b.wires).Disjoint (inventory (before ++ after)) := by
    apply List.disjoint_left.mpr
    intro n left right
    exact (List.nodup_append.mp ((delete_inventory before after b).nodup_iff.mp ok.unique)).2.2
      n left n right rfl
  have safe : (names b.wires).Disjoint (cores (before ++ after) ++ done : CNF Nat).vars := by
    apply List.disjoint_left.mpr
    intro n hn used
    have inVars : n ∈ (cores (before ++ b :: after) ++ done : CNF Nat).vars := by
      have t : n ∈ (cores (before ++ after) ++ (done ++ [b.core]) : CNF Nat).vars :=
        by rw [← List.append_assoc,vars_append]; exact List.mem_append_left _ used
      exact (vars_perm (survivor_perm before after b done)).mem_iff.mp t
    exact List.disjoint_left.mp ok.disjoint
      ((delete_inventory before after b).mem_iff.mpr (List.mem_append_left _ hn)) inVars
  have none := away_rows separated safe
  have left (r : Clause Nat) (hr : r ∈ rows before) : touches (names b.wires) r = false :=
    none r (by exact List.mem_append_left _ (by rw [rows,List.flatMap_append]; exact List.mem_append_left _ hr))
  have right (r : Clause Nat) (hr : r ∈ rows after) : touches (names b.wires) r = false :=
    none r (by exact List.mem_append_left _ (by rw [rows,List.flatMap_append]; exact List.mem_append_right _ hr))
  have last (r : Clause Nat) (hr : r ∈ done) : touches (names b.wires) r = false :=
    none r (List.mem_append_right _ hr)
  have own := (ok.own b (by simp)).1
  have touched (r : Clause Nat) (hr : r ∈ b.rows) : touches (names b.wires) r = true := by
    have used : r ∈ incident b.rows b.wires := own.symm ▸ hr
    exact (List.mem_filter.mp used).2
  have incidentLeft : (rows before).filter (touches (names b.wires)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [left r hr])
  have incidentRight : (rows after).filter (touches (names b.wires)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [right r hr])
  have incidentDone : done.filter (touches (names b.wires)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [last r hr])
  have keptLeft : (rows before).filter (fun r => !touches (names b.wires) r) = rows before :=
    List.filter_eq_self.mpr (fun r hr => by simp [left r hr])
  have keptRight : (rows after).filter (fun r => !touches (names b.wires) r) = rows after :=
    List.filter_eq_self.mpr (fun r hr => by simp [right r hr])
  have keptDone : done.filter (fun r => !touches (names b.wires) r) = done :=
    List.filter_eq_self.mpr (fun r hr => by simp [last r hr])
  have keptOwn : b.rows.filter (fun r => !touches (names b.wires) r) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [touched r hr])
  have split : rows (before ++ b :: after) = rows before ++ (b.rows ++ rows after) := by
    simp [rows]
  rw [incident,localRows,outsideRows,split]
  simp only [List.filter_append,incidentLeft,incidentRight,incidentDone,keptLeft,keptRight,
    keptDone,keptOwn,List.nil_append,List.append_nil]
  exact ⟨own,by simp [rows,List.append_assoc]⟩

private theorem same_project (f : CNF Nat) {q p : WirePair}
    (same : ∀ n, n ∈ names q ↔ n ∈ names p) : project f q = project f p := by
  have pred : (names q).contains = (names p).contains := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using same n
  have touch : touches (names q) = touches (names p) := by unfold touches; rw [pred]
  have outer : exterior q = exterior p := by unfold exterior; rw [pred]
  simp only [project,outsideRows,merged,incident,localRows,touch,outer]

theorem projection_removes_block {bs : List Block} {done : CNF Nat} (ok : Ready bs done)
    {q : WirePair} (hit : valid (rows bs ++ done) q = true) :
    ∃ before b after, bs = before ++ b :: after ∧
      project (rows bs ++ done) q = rows (before ++ after) ++ (done ++ [b.core]) := by
  obtain ⟨b,hb,same⟩ := wires_in_one_block ok hit
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp hb
  obtain ⟨on,off⟩ := split_views ok
  refine ⟨before,b,after,rfl,?_⟩
  rw [same_project _ same]
  simp [project,merged,on,off,List.append_assoc,Block.core]

private theorem can_start {bs : List Block} {done : CNF Nat} (ok : Ready bs done)
    (live : bs ≠ []) : ∃ q, first (rows bs ++ done) = some q := by
  cases bs with
  | nil => exact (live rfl).elim
  | cons b bs =>
    have ready := (ok.own b List.mem_cons_self).2
    have localEq : incident (rows (b :: bs) ++ done) b.wires = b.rows :=
      (split_views (before := []) (after := bs) ok).1
    apply first_complete (q := b.wires)
    simpa only [valid,localEq,(ok.own b List.mem_cons_self).1] using ready

theorem recover_iterate (n : Nat) {bs : List Block} {done : CNF Nat}
    (enough : bs.length ≤ n) (ok : Ready bs done) :
    (step^[n] (rows bs ++ done)).Perm (cores bs ++ done) := by
  induction n generalizing bs done with
  | zero =>
    have empty : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst bs
    exact List.Perm.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases result : first (rows bs ++ done) with
    | none =>
      have empty : bs = [] := by
        by_contra live
        obtain ⟨q,hit⟩ := can_start ok live
        rw [result] at hit
        cases hit
      rw [step,result,Option.elim_none]
      exact ih (by simp [empty]) ok
    | some q =>
      obtain ⟨before,b,after,rfl,next⟩ := projection_removes_block ok (first_spec result)
      rw [step,result,Option.elim_some,next]
      have less : (before ++ after).length ≤ n := by
        simp only [List.length_append,List.length_cons] at enough ⊢
        omega
      exact (ih less (reduced_ready ok)).trans (survivor_perm before after b done)

theorem recover {bs : List Block} {done : CNF Nat} (ok : Ready bs done) :
    (prepare (rows bs ++ done)).Perm (cores bs ++ done) := by
  have cap (xs : List Block) (own : ∀ b ∈ xs, valid b.rows b.wires = true) :
      xs.length ≤ (rows xs).length := by
    induction xs with
    | nil => simp [rows]
    | cons b xs ih =>
      have has := valid_iff.mp (own b List.mem_cons_self)
      have nonempty : 1 ≤ b.rows.length :=
        (show 1 ≤ (incident b.rows b.wires).length by simp [has.2.1]).trans (List.length_filter_le ..)
      change xs.length + 1 ≤ (b.rows ++ rows xs).length
      rw [List.length_append]
      have tail := ih (fun c hc => own c (List.mem_cons_of_mem _ hc))
      omega
  apply recover_iterate
  · exact (cap bs (fun b hb => (ok.own b hb).2)).trans (by simp)
  · exact ok

#print axioms valid_count
#print axioms projection_removes_block
#print axioms recover

end CanonicalResidual.PrivateWireContraction.Recovery
