import ResidualBinaryBankScopedExchangeFrame
import ResidualAffineHallDemandsNative
import ResidualPhaseChoiceLeafNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open BoundaryStates (Fits)
open AffineHallDemands (positiveDemand)

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500

abbrev Names := List Nat
abbrev Job := XORSAT.System × CNF Nat

def apart (x y z : Nat) : Bool := (x != y) && (x != z) && (y != z)

def tripleTest (table : CNF Nat) (x y z : Nat) : Bool :=
  !apart x y z || BinaryAffine.blocked table [(x,true),(y,true),(z,true)]

def small (table : CNF Nat) (vs : Names) : Bool :=
  vs.all fun x => vs.all fun y => vs.all (tripleTest table x y)

def ready (table : CNF Nat) (e : AffineEquation Nat) : Bool :=
  (e.vars.dedup.length == e.vars.length) && small table e.vars

def others (vs : Names) (v : Nat) : Names := vs.filter (· != v)

def excludePair (vs : Names) : CNF Nat :=
  vs.flatMap fun v => (others vs v).map fun w => [(v,false),(w,false)]

def excludeSingle (vs : Names) : CNF Nat :=
  vs.map fun v => (v,false) :: (others vs v).map (·,true)

def exactRows (e : AffineEquation Nat) : CNF Nat :=
  if e.rhs then positiveDemand e :: excludePair e.vars else excludeSingle e.vars

def compileRow (table : CNF Nat) (e : AffineEquation Nat) : CNF Nat :=
  if ready table e then exactRows e else if e.rhs then [positiveDemand e] else []

def names (job : Job) : Clause Nat :=
  ConsequenceClosure.signedNames (job.2.distinctVars ++ XORSAT.labels job.1).dedup

def rows (job : Job) (table : CNF Nat) : CNF Nat := (job.1.flatMap (compileRow table)).dedup

def noPair (table : CNF Nat) (r s : Clause Nat) : Bool :=
  r.all fun l => s.all fun k => BinaryAffine.blocked table [l,k]

def pairStops (table rs : CNF Nat) : Bool := rs.any fun r => rs.any (noPair table r)

def residualReply (job : Job) (table : CNF Nat) : Option Bool :=
  let compiled := rows job table
  let binary := job.2 ++ BinaryAffine.binaryCore compiled
  let shared := BinaryAffine.summary binary (names job)
  let wide := ChoicePath.remaining compiled
  if pairStops shared wide then some true else ChoiceLeaf.run shared wide

def reply (job : Job) (table : CNF Nat) : Option Bool :=
  match residualReply job table with
  | some true => some false
  | some false => if job.1.all (ready table) then some true else none
  | none => none

def probe (job : Job) : Option Bool :=
  if job.2.all (fun r => decide (r.length ≤ 2)) then reply job (BinaryAffine.summary job.2 (names job)) else none

theorem mem_others {vs : Names} {u v : Nat} : u ∈ others vs v ↔ u ∈ vs ∧ u ≠ v := by
  simp [others,List.mem_filter]

theorem ready_exact {table : CNF Nat} {e : AffineEquation Nat} :
    ready table e = true ↔ e.vars.Nodup ∧ small table e.vars = true := by
  simp only [ready,Bool.and_eq_true_iff,beq_iff_eq]
  refine and_congr_left fun _ => ?_
  constructor
  · intro same
    have eq := (List.dedup_sublist e.vars).eq_of_length same
    rw [← eq]
    exact List.nodup_dedup _
  · intro nd
    rw [List.dedup_eq_self.mpr nd]

theorem small_sound {base : CNF Nat} {ns : Clause Nat} (thin : ∀ r ∈ base,r.length ≤ 2)
    {vs : Names} (scope : ∀ v ∈ vs,(v,false) ∈ ns) (nd : vs.Nodup)
    (checked : small (BinaryAffine.summary base ns) vs = true) {a : Nat → Bool} (model : base.eval a = true) :
    (vs.filter a).length ≤ 2 := by
  cases picked : vs.filter a with
  | nil => simp
  | cons x rest =>
    rcases rest with _ | ⟨y,_ | ⟨z,tail⟩⟩
    · simp
    · simp
    · have listed : (x :: y :: z :: tail).Nodup := picked ▸ nd.filter a
      have different : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
        have hx := (List.nodup_cons.mp listed).1
        have hy := (List.nodup_cons.mp (List.nodup_cons.mp listed).2).1
        exact ⟨fun h => hx (by simp [h]),fun h => hx (by simp [h]),fun h => hy (by simp [h])⟩
      have yes (v : Nat) (used : v ∈ x :: y :: z :: tail) : v ∈ vs ∧ a v = true :=
        List.mem_filter.mp (picked.symm ▸ used)
      have hx := yes x (by simp)
      have hy := yes y (by simp)
      have hz := yes z (by simp)
      have hit := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked x hx.1) y hy.1) z hz.1
      have bad : BinaryAffine.blocked (BinaryAffine.summary base ns) [(x,true),(y,true),(z,true)] = true := by
        simpa [tripleTest,apart,different.1,different.2.1,different.2.2] using hit
      have fits : Fits a [(x,true),(y,true),(z,true)] := by simp [Fits,hx.2,hy.2,hz.2]
      have cover : ∀ l ∈ ([(x,true),(y,true),(z,true)] : Clause Nat), Unate.flip l ∈ ns := by
        intro l used
        simp only [List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl | rfl
        · exact scope x hx.1
        · exact scope y hy.1
        · exact scope z hz.1
      exact ((BinaryAffine.summary_blocks_iff thin cover).mp bad ⟨a,model,fits⟩).elim

private theorem sum_filter (vs : Names) (a : Nat → Bool) :
    (vs.map a).sum = ((vs.filter a).map (fun _ => true)).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    cases h : a v <;> simp [h,ih,← Bool.zero_eq_false]

private theorem parity_under_two (vs : Names) (a : Nat → Bool) (small_ : (vs.filter a).length ≤ 2) :
    (vs.map a).sum = true ↔ (vs.filter a).length = 1 := by
  rw [sum_filter]
  generalize vs.filter a = picked at *
  rcases picked with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · decide
  · simp
  · simp [Bool.add_eq_xor]
  · simp at small_

private theorem positive_iff (vs : Names) (a : Nat → Bool) :
    Clause.eval a (vs.map (·,true)) = true ↔ ∃ v ∈ vs,a v = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,inside,yes⟩
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp inside
    exact ⟨v,used,yes⟩
  · rintro ⟨v,used,yes⟩
    exact ⟨(v,true),List.mem_map_of_mem used,yes⟩

private theorem noPair_iff (vs : Names) (a : Nat → Bool) : (excludePair vs).eval a = true ↔
    ∀ v ∈ vs, ∀ w ∈ vs, v ≠ w → ¬ (a v = true ∧ a w = true) := by
  simp only [excludePair,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map,mem_others]
  refine forall_congr' fun v => imp_congr_right fun _ => forall_congr' fun w => ?_
  cases x : a v <;> cases y : a w <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y]
  tauto

private theorem noSingle_iff (vs : Names) (a : Nat → Bool) : (excludeSingle vs).eval a = true ↔
    ∀ v ∈ vs,a v = true → ∃ w ∈ vs,w ≠ v ∧ a w = true := by
  simp only [excludeSingle,CNF.eval_eq_true_iff,List.forall_mem_map]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  simp only [Clause.eval_cons,Literal.eval,Bool.or_eq_true,beq_iff_eq,positive_iff,mem_others]
  cases a v <;> simp
  tauto

private theorem unique_list {vs : Names} {v : Nat} (nd : vs.Nodup) (hv : v ∈ vs)
    (same : ∀ w ∈ vs,w = v) : vs = [v] := by
  rcases vs with _ | ⟨head,tail⟩
  · simp at hv
  · have front := same head List.mem_cons_self
    subst head
    have nil : tail = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw =>
      (List.nodup_cons.mp nd).1 (same w (List.mem_cons_of_mem _ hw) ▸ hw)
    rw [nil]

theorem exactRows_exact {e : AffineEquation Nat} {a : Nat → Bool} (nd : e.vars.Nodup)
    (bounded : (e.vars.filter a).length ≤ 2) : (exactRows e).eval a = true ↔ e.Holds a := by
  have parity := parity_under_two e.vars a bounded
  have inTrue (v : Nat) : v ∈ e.vars.filter a ↔ v ∈ e.vars ∧ a v = true := List.mem_filter
  have ndTrue := nd.filter a
  cases charge : e.rhs
  · unfold exactRows
    rw [ite_eq_right (by simp [charge]),noSingle_iff]
    change _ ↔ (e.vars.map a).sum = e.rhs
    simp only [charge,Bool.eq_false_iff,Ne,parity]
    constructor
    · intro has singleton
      obtain ⟨v,shape⟩ := List.length_eq_one_iff.mp singleton
      have live := (inTrue v).mp (shape.symm ▸ List.mem_singleton_self v)
      obtain ⟨w,hw,ne,on⟩ := has v live.1 live.2
      have equal : w = v := List.mem_singleton.mp (shape ▸ (inTrue w).mpr ⟨hw,on⟩)
      exact ne equal
    · intro notOne v present on
      have hv := (inTrue v).mpr ⟨present,on⟩
      by_contra! absent
      have equal : ∀ w ∈ e.vars.filter a,w = v := by
        intro w hw
        have hw' := (inTrue w).mp hw
        exact Classical.byContradiction fun neq => (absent w hw'.1 neq) hw'.2
      have shape : e.vars.filter a = [v] := by
        exact unique_list ndTrue hv equal
      exact notOne (by simp [shape])
  · unfold exactRows
    rw [ite_eq_left charge,CNF.eval_cons,Bool.and_eq_true,noPair_iff]
    change (Clause.eval a (e.vars.map (·,true)) = true ∧ _) ↔ (e.vars.map a).sum = e.rhs
    rw [positive_iff,charge,parity]
    constructor
    · rintro ⟨⟨v,hv,on⟩,noPair⟩
      apply List.length_eq_one_iff.mpr
      refine ⟨v,?_⟩
      apply unique_list ndTrue ((inTrue v).mpr ⟨hv,on⟩)
      intro w hw
      have hw' := (inTrue w).mp hw
      exact Classical.byContradiction fun ne => noPair w hw'.1 v hv ne ⟨hw'.2,on⟩
    · intro singleton
      obtain ⟨v,shape⟩ := List.length_eq_one_iff.mp singleton
      have live := (inTrue v).mp (shape.symm ▸ List.mem_singleton_self v)
      refine ⟨⟨v,live.1,live.2⟩,fun x hx y hy ne ⟨xt,yt⟩ => ?_⟩
      have e1 := List.mem_singleton.mp (shape ▸ (inTrue x).mpr ⟨hx,xt⟩)
      have e2 := List.mem_singleton.mp (shape ▸ (inTrue y).mpr ⟨hy,yt⟩)
      exact ne (e1.trans e2.symm)

private theorem compiled_scope {table : CNF Nat} {e : AffineEquation Nat} {r : Clause Nat} {l : Literal Nat}
    (source : r ∈ compileRow table e) (inside : l ∈ r) : l.1 ∈ e.vars := by
  have positive (l : Literal Nat) (used : l ∈ positiveDemand e) : l.1 ∈ e.vars := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact hv
  unfold compileRow at source
  split at source
  · unfold exactRows at source
    split at source
    · rcases List.mem_cons.mp source with rfl | paired
      · exact positive l inside
      · obtain ⟨v,hv,other⟩ := List.mem_flatMap.mp paired
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp other
        rcases List.mem_pair.mp inside with rfl | rfl
        · exact hv
        · exact (mem_others.mp hw).1
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp source
      rcases List.mem_cons.mp inside with rfl | smaller
      · exact hv
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp smaller
        exact (mem_others.mp hw).1
  · split at source
    · exact positive l (List.mem_singleton.mp source ▸ inside)
    · simp at source

private theorem label_scope {job : Job} {e : AffineEquation Nat} (used : e ∈ job.1) :
    ∀ v ∈ e.vars,∀ b, (v,b) ∈ names job := by
  intro v hv b
  exact ConsequenceClosure.signedNames_mem.mpr
    (List.mem_dedup.mpr (List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,used,hv⟩)))

theorem rows_scoped (job : Job) (table : CNF Nat) : ChoiceLeaf.Scoped (names job) (rows job table) := by
  intro r used l pos
  obtain ⟨e,he,source⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  exact label_scope he l.1 (compiled_scope source pos) _

theorem ready_row_exact {job : Job} (thin : ∀ r ∈ job.2,r.length ≤ 2) {e : AffineEquation Nat} (used : e ∈ job.1)
    (done : ready (BinaryAffine.summary job.2 (names job)) e = true) {a : Nat → Bool} (model : job.2.eval a = true) :
    (compileRow (BinaryAffine.summary job.2 (names job)) e).eval a = true ↔ e.Holds a := by
  obtain ⟨nd,small_⟩ := ready_exact.mp done
  have width := small_sound thin (fun v hv => label_scope used v hv false) nd small_ model
  simpa only [compileRow,ite_eq_left done] using exactRows_exact nd width

theorem rows_sound {job : Job} (thin : ∀ r ∈ job.2,r.length ≤ 2) {a : Nat → Bool}
    (affine : job.1.Holds a) (model : job.2.eval a = true) : (rows job (BinaryAffine.summary job.2 (names job))).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨e,he,source⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  by_cases done : ready (BinaryAffine.summary job.2 (names job)) e = true
  · exact (CNF.eval_eq_true_iff ..).mp ((ready_row_exact thin he done model).mpr (affine e he)) r source
  · rw [compileRow,ite_eq_right done] at source
    cases charge : e.rhs
    · simp [charge] at source
    · have sub : AffineSystem.Holds [e] a := by
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        exact affine q he
      have yes := AffineHallDemands.demand_sound [e] sub
      simp only [charge,ite_true] at source
      simpa [AffineHallDemands.demands,charge,List.mem_singleton.mp source,CNF.eval_cons,CNF.eval_nil] using yes

theorem rows_exact {job : Job} (thin : ∀ r ∈ job.2,r.length ≤ 2)
    (all : job.1.all (ready (BinaryAffine.summary job.2 (names job))) = true) {a : Nat → Bool}
    (model : job.2.eval a = true) : (rows job (BinaryAffine.summary job.2 (names job))).eval a = true ↔ job.1.Holds a := by
  constructor
  · intro holds e he
    apply (ready_row_exact thin he (List.all_eq_true.mp all e he) model).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r source => (CNF.eval_eq_true_iff ..).mp holds r
      (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,he,source⟩))
  · exact fun holds => rows_sound thin holds model

theorem noPair_exact {base : CNF Nat} {ns : Clause Nat} (thin : ∀ r ∈ base,r.length ≤ 2) {r s : Clause Nat}
    (left : ∀ l ∈ r, Unate.flip l ∈ ns) (right : ∀ k ∈ s,Unate.flip k ∈ ns) :
    noPair (BinaryAffine.summary base ns) r s = true ↔
      ¬ ∃ a,base.eval a = true ∧ r.eval a = true ∧ s.eval a = true := by
  simp only [noPair,List.all_eq_true]
  constructor
  · rintro all ⟨a,baseModel,rModel,sModel⟩
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp rModel
    obtain ⟨k,hk,also⟩ := (Clause.eval_eq_true_iff ..).mp sModel
    have exactPair := BinaryAffine.summary_blocks_iff thin (names := ns) (pins := [l,k]) (by simp [left l hl,right k hk])
    exact exactPair.mp (all l hl k hk) ⟨a,baseModel,by simp [Fits,yes,also]⟩
  · intro absent l hl k hk
    have exactPair := BinaryAffine.summary_blocks_iff thin (names := ns) (pins := [l,k]) (by simp [left l hl,right k hk])
    apply exactPair.mpr
    rintro ⟨a,baseModel,pins⟩
    exact absent ⟨a,baseModel,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,pins l (by simp)⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,pins k (by simp)⟩⟩

theorem pairStops_sound {base rs : CNF Nat} {ns : Clause Nat} (thin : ∀ r ∈ base,r.length ≤ 2)
    (scope : ChoiceLeaf.Scoped ns rs) (bad : pairStops (BinaryAffine.summary base ns) rs = true) : ¬ ChoiceLeaf.Models base rs := by
  obtain ⟨r,hr,found⟩ := List.any_eq_true.mp bad
  obtain ⟨s,hs,no⟩ := List.any_eq_true.mp found
  rintro ⟨a,baseModel,models⟩
  have all := (CNF.eval_eq_true_iff ..).mp models
  exact (noPair_exact thin (scope r hr) (scope s hs)).mp no ⟨a,baseModel,all r hr,all s hs⟩

theorem residual_models (job : Job) (table : CNF Nat) :
    ChoiceLeaf.Models (job.2 ++ BinaryAffine.binaryCore (rows job table)) (ChoicePath.remaining (rows job table)) ↔
      ChoiceLeaf.Models job.2 (rows job table) := by
  let all := rows job table
  let binary := job.2 ++ BinaryAffine.binaryCore all
  let wide := ChoicePath.remaining all
  change ChoiceLeaf.Models binary wide ↔ ChoiceLeaf.Models job.2 all
  apply exists_congr fun a => ?_
  rw [show binary.eval a = (job.2.eval a && (BinaryAffine.binaryCore all).eval a) from CNF.eval_append ..,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨base,narrow⟩,remaining⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr fun r used => ?_⟩
    by_cases short : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp narrow r (List.mem_filter.mpr ⟨used,by simp [short]⟩)
    · exact (CNF.eval_eq_true_iff ..).mp remaining r (List.mem_filter.mpr ⟨used,by simp [Nat.lt_of_not_ge short]⟩)
  · rintro ⟨base,model⟩
    exact ⟨⟨base,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1⟩,
      (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1⟩

theorem residual_reply_exact {job : Job} {table : CNF Nat} (thin : ∀ r ∈ job.2,r.length ≤ 2)
    {b : Bool} (done : residualReply job table = some b) : b = true ↔ ¬ ChoiceLeaf.Models job.2 (rows job table) := by
  let all := rows job table
  let binary := job.2 ++ BinaryAffine.binaryCore all
  let wide := ChoicePath.remaining all
  have small : ∀ r ∈ binary,r.length ≤ 2 := fun r used =>
    (List.mem_append.mp used).elim (thin r) (BinaryAffine.binaryCore_width all r)
  have scope : ChoiceLeaf.Scoped (names job) wide := fun r hr l hl => rows_scoped job table r (List.mem_filter.mp hr).1 l hl
  have exactModels := residual_models job table
  change (if pairStops (BinaryAffine.summary binary (names job)) wide then some true
    else ChoiceLeaf.run (BinaryAffine.summary binary (names job)) wide) = some b at done
  split at done
  · next yes =>
    exact iff_of_true (Option.some.inj done).symm (fun model => pairStops_sound small scope yes (exactModels.mpr model))
  · exact (ChoiceLeaf.run_exact small scope done).trans (not_congr exactModels)

theorem classified_exact {job : Job} {d b : Bool} (thin : ∀ r ∈ job.2,r.length ≤ 2)
    (law : d = true ↔ ¬ ChoiceLeaf.Models job.2 (rows job (BinaryAffine.summary job.2 (names job))))
    (done : (if d then some false else
      if job.1.all (ready (BinaryAffine.summary job.2 (names job))) then some true else none) = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true := by
  let table := BinaryAffine.summary job.2 (names job)
  cases d with
  | true =>
    have off : b = false := by simpa using done.symm
    have no := law.mp rfl
    rw [off]
    exact iff_of_false Bool.false_ne_true fun ⟨a,affine,model⟩ => no ⟨a,model,rows_sound thin affine model⟩
  | false =>
    have witness : ChoiceLeaf.Models job.2 (rows job table) :=
      Classical.byContradiction fun no => Bool.false_ne_true (law.mpr no)
    by_cases all : job.1.all (ready table) = true
    · have on : b = true := by simpa [table,all] using done.symm
      obtain ⟨a,model,hm⟩ := witness
      exact iff_of_true on ⟨a,(rows_exact thin all model).mp hm,model⟩
    · simp [table,all] at done

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true := by
  unfold probe at done
  split at done
  · next checked =>
    have thin : ∀ r ∈ job.2,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)
    let table := BinaryAffine.summary job.2 (names job)
    cases answer : residualReply job table with
    | none => simp [reply,table,answer] at done
    | some d =>
      apply classified_exact thin (residual_reply_exact thin answer)
      cases d <;> simpa [reply,table,answer] using done
  · contradiction

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius
