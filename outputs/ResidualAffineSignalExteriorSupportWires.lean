import ResidualAffineSignalExteriorSupportColour

/-! An odd interior parity row whose variables each imply one boundary
variable extends exactly the nonzero boundary supports. For bipartite
compatibility, two reused labels suffice for all such supports. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Wires

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (scaffold)
open ParityCut (scaffold_mem setSignal)

set_option maxRecDepth 7400
set_option maxHeartbeats 4400000

abbrev Source := CNF Nat × List Edge
abbrev Packet := (Nat × Nat) × Names × Names

def locals (q : Source) : Names := q.2.map Prod.fst
def boundary (q : Source) : Names := (q.2.map Prod.snd).dedup
def link (e : Edge) : Clause Nat := [(e.1,false),(e.2,true)]
def input (q : Source) : State := ([⟨locals q,true⟩],q.1 ++ q.2.map link)

def Ready (q : Source) : Prop := ProjectedPins.Binary q.1 ∧ (locals q).Nodup ∧ 2 ≤ (locals q).length ∧
  ∀ x ∈ locals q,x ∉ q.1.vars ∧ x ∉ boundary q

def ready (q : Source) : Bool := fits q.1 && (((locals q).dedup == locals q) &&
  (decide (2 ≤ (locals q).length) && (locals q).all (fun x => !q.1.vars.contains x && !(boundary q).contains x)))

theorem ready_exact (q : Source) : ready q = true ↔ Ready q := by
  simp only [ready,Ready,fits,ProjectedPins.Binary,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.dedup_eq_self,Bool.not_eq_true',Bool.eq_false_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  exact and_congr (not_congr List.contains_iff_mem) (not_congr List.contains_iff_mem)

private theorem link_exact (e : Edge) (a : Nat → Bool) : (link e).eval a = true ↔ (a e.1 = true → a e.2 = true) := by
  rcases e with ⟨x,y⟩
  cases hx : a x <;> cases hy : a y <;> simp [link,Clause.eval_cons,Literal.eval,hx,hy]

theorem input_exact (q : Source) (a : Nat → Bool) : Model (input q) a ↔
    (locals q |>.map a).sum = true ∧ q.1.eval a = true ∧ ∀ e ∈ q.2,a e.1 = true → a e.2 = true := by
  simp only [input,Model,AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,
    CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  simp only [CNF.eval_eq_true_iff,List.forall_mem_map,link_exact]

private theorem parity_witness {xs : Names} {a : Nat → Bool} (odd : (xs.map a).sum = true) :
    ∃ v ∈ xs,a v = true := by
  induction xs with
  | nil => contradiction
  | cons v rest ih =>
    cases yes : a v
    · have tail : (rest.map a).sum = true := by
        simpa only [List.map_cons,List.sum_cons,yes,← Bool.zero_eq_false,zero_add] using odd
      obtain ⟨x,used,hx⟩ := ih tail
      exact ⟨x,List.mem_cons_of_mem _ used,hx⟩
    · exact ⟨v,List.mem_cons_self,yes⟩

theorem input_projection {q : Source} (good : Ready q) (a : Nat → Bool) :
    (∃ w,(∀ v ∉ locals q,w v = a v) ∧ Model (input q) w) ↔ q.1.eval a = true ∧ support (boundary q) a ≠ [] := by
  have portOut {v : Nat} (used : v ∈ boundary q) : v ∉ locals q := fun h => (good.2.2.2 v h).2 used
  have clauseOut {v : Nat} (used : v ∈ q.1.vars) : v ∉ locals q := fun h => (good.2.2.2 v h).1 used
  constructor
  · rintro ⟨w,same,model⟩
    obtain ⟨odd,base,implies⟩ := (input_exact q w).mp model
    obtain ⟨v,inside,yes⟩ := parity_witness odd
    obtain ⟨edge,listed,rfl⟩ := List.mem_map.mp inside
    have port : edge.2 ∈ boundary q := List.mem_dedup.mpr (List.mem_map_of_mem listed)
    have open_ : edge.2 ∈ support (boundary q) a :=
      mem_support.mpr ⟨port,(same _ (portOut port)).symm.trans (implies edge listed yes)⟩
    exact ⟨(CNF.eval_congr (fun v hv => same v (clauseOut hv))).symm.trans base,
      fun empty => List.not_mem_nil (empty ▸ open_)⟩
  · rintro ⟨base,nonzero⟩
    obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil _ nonzero
    obtain ⟨port,yes⟩ := mem_support.mp used
    obtain ⟨chosen,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp port)
    let w := fun x => if x ∈ locals q then decide (x = chosen.1) else a x
    have same (x : Nat) (hx : x ∉ locals q) : w x = a x := ite_eq_right hx
    have odd : ((locals q).map w).sum = true := by
      have values : (locals q).map w = (locals q).map (fun x => decide (x = chosen.1)) :=
        List.map_congr_left fun x hx => ite_eq_left hx
      rw [values]
      change XORSAT.coefficient (locals q) chosen.1 = true
      rw [AffineRows.coefficient_mem _ good.2.1]
      exact List.contains_iff_mem.mpr (List.mem_map_of_mem listed)
    refine ⟨w,same,(input_exact q w).mpr ⟨odd,(CNF.eval_congr (fun v hv => same v (clauseOut hv))).trans base,?_⟩⟩
    intro e he heTrue
    have actual : e.1 = chosen.1 := by
      have internal : e.1 ∈ locals q := List.mem_map_of_mem he
      simpa only [w,ite_eq_left internal,decide_eq_true_eq] using heTrue
    have equal : chosen = e := List.inj_on_of_nodup_map good.2.1 listed he actual.symm
    subst e
    exact (same _ (portOut port)).trans yes

def left (q : Names × Names) : Names := q.1.filter fun v => !q.2.contains v
def right (q : Names × Names) : Names := q.1.filter q.2.contains

def emit (q : Packet) : State :=
  ([⟨q.1.1 :: q.2.1,false⟩,⟨q.1.2 :: q.2.2,false⟩], [[(q.1.1,true),(q.1.2,true)]])

def packetFor (signals : Nat × Nat) (ns : Names) (tag : Nat → Code) : State :=
  emit (signals,ns.filter (fun v => (tag v).1),ns.filter (fun v => (tag v).2))

def packet (q : Packet) : State := emit (q.1,left q.2,right q.2)

private theorem swap_filters (ns : Names) (a b : Nat → Bool) :
    ((ns.filter a).map b).sum = ((ns.filter b).map a).sum := by
  induction ns with
  | nil => rfl
  | cons v rest ih => cases ha : a v <;> cases hb : b v <;> simp [ha,hb,ih,Bool.zero_eq_false]

private theorem not_empty_code (a b : Bool) : (a = true ∨ b = true) ↔ (a,b) ≠ (false,false) := by
  cases a <;> cases b <;> decide

private theorem xor_eq (a b : Bool) : a + b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem packetFor_exact (signals : Nat × Nat) (ns : Names) (tag : Nat → Code) (a : Nat → Bool) :
    Model (packetFor signals ns tag) a ↔
      a signals.1 = (aggregate tag (support ns a)).1 ∧
      a signals.2 = (aggregate tag (support ns a)).2 ∧
      aggregate tag (support ns a) ≠ (false,false) := by
  have l : ((ns.filter fun v => (tag v).1).map a).sum = (aggregate tag (support ns a)).1 := swap_filters _ _ _
  have r : ((ns.filter fun v => (tag v).2).map a).sum = (aggregate tag (support ns a)).2 := swap_filters _ _ _
  simp only [Model,packetFor,emit,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    AffineEquation.Holds,List.map_cons,List.sum_cons,xor_eq,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Bool.and_true,Bool.or_false,Bool.or_eq_true,Literal.eval_eq_true_iff,l,r,and_assoc]
  constructor
  · rintro ⟨u,v,call⟩
    have yes : (aggregate tag (support ns a)).1 = true ∨
        (aggregate tag (support ns a)).2 = true := by rw [← u,← v]; exact call
    exact ⟨u,v,(not_empty_code _ _).mp yes⟩
  · rintro ⟨u,v,call⟩
    refine ⟨u,v,?_⟩
    rw [u,v]
    exact (not_empty_code _ _).mpr call

theorem packet_exact (signals : Nat × Nat) (ns side : Names) (a : Nat → Bool) :
    Model (packet (signals,ns,side)) a ↔
      a signals.1 = (aggregate (bitCode side) (support ns a)).1 ∧
      a signals.2 = (aggregate (bitCode side) (support ns a)).2 ∧
      aggregate (bitCode side) (support ns a) ≠ (false,false) :=
  packetFor_exact signals ns (bitCode side) a

def signals (q : Source) : Nat × Nat := ((locals q).headD 0,(locals q).tail.headD 0)

private theorem signals_inside {q : Source} (good : Ready q) :
    (signals q).1 ∈ locals q ∧ (signals q).2 ∈ locals q ∧ (signals q).1 ≠ (signals q).2 := by
  obtain ⟨_,unique,two,_⟩ := good
  rcases eq : locals q with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · simp [eq] at two
  · simp [eq] at two
  · have unique' : (x :: y :: rest).Nodup := eq ▸ unique
    have apart : x ≠ y := fun same => (List.nodup_cons.mp unique').1 (by rw [same]; exact List.mem_cons_self)
    simp [signals,eq,apart]

def contract (q : Source × Names) : State :=
  let p := packet (signals q.1,boundary q.1,q.2)
  (p.1,q.1.1 ++ p.2)

def contractFor (q : Source) (tag : Nat → Code) : State :=
  let p := packetFor (signals q) (boundary q) tag
  (p.1,q.1 ++ p.2)

def compile (q : Source) : Option State :=
  if ready q then (partition (q.1,boundary q)).map (fun side => contract (q,side)) else none

theorem contractFor_exact {q : Source} {tag : Nat → Code} (good : Ready q) (exactSupport : Detects (q.1,boundary q) tag) :
    Satisfiable (contractFor q tag) ↔ Satisfiable (input q) := by
  let d := signals q
  let ns := boundary q
  let carry := packetFor d ns tag
  have pInside := signals_inside good
  have kept {v : Nat} (used : v ∈ q.1.vars ∨ v ∈ ns) : v ≠ d.1 ∧ v ≠ d.2 := by
    have off : v ∉ locals q := fun inside => used.elim (good.2.2.2 v inside).1 (good.2.2.2 v inside).2
    exact ⟨fun eq => off (eq ▸ pInside.1),fun eq => off (eq ▸ pInside.2.1)⟩
  have separate (a : Nat → Bool) : Model (contractFor q tag) a ↔ q.1.eval a = true ∧ Model carry a := by
    unfold Model contractFor
    simp only [CNF.eval_append,Bool.and_eq_true]
    tauto
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨base,extra⟩ := (separate a).mp model
    have accepted := (exactSupport a base).mp ((packetFor_exact d ns tag a).mp extra).2.2
    obtain ⟨w,_,ok⟩ := (input_projection good a).mpr ⟨base,accepted⟩
    exact ⟨w,ok⟩
  · rintro ⟨a,model⟩
    have accepted := (input_projection good a).mp ⟨a,fun _ _ => rfl,model⟩
    let code := aggregate tag (support ns a)
    let w := setSignal d.1 code.1 (setSignal d.2 code.2 a)
    have off {v : Nat} (used : v ∈ q.1.vars ∨ v ∈ ns) : w v = a v := by
      have differ := kept used
      simp only [w,setSignal,ite_eq_right differ.1,ite_eq_right differ.2]
    have base : q.1.eval w = true := (CNF.eval_congr (fun _ used => off (.inl used))).trans accepted.1
    have same : support ns w = support ns a := List.filter_congr fun v used => off (.inr used)
    have first : w d.1 = code.1 := ite_eq_left rfl
    have distinct : d.2 ≠ d.1 := pInside.2.2.symm
    have second : w d.2 = code.2 := by simp only [w,setSignal,ite_eq_right distinct,ite_true]
    have extra : Model carry w := (packetFor_exact d ns tag w).mpr (same.symm ▸
      ⟨first,second,(exactSupport a accepted.1).mpr accepted.2⟩)
    exact ⟨w,(separate w).mpr ⟨base,extra⟩⟩

theorem contract_exact {q : Source} {side : Names} (good : Ready q) (found : partition (q.1,boundary q) = some side) :
    Satisfiable (contract (q,side)) ↔ Satisfiable (input q) :=
  contractFor_exact (tag := bitCode side) good (partition_detects good.1 (List.nodup_dedup _) found)

private theorem compile_data {q : Source} {t : State} (found : compile q = some t) :
    Ready q ∧ ∃ side,partition (q.1,boundary q) = some side ∧ t = contract (q,side) := by
  unfold compile at found
  split at found
  · rename_i test
    obtain ⟨side,selected,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨(ready_exact q).mp test,side,selected,rfl⟩
  · contradiction

theorem compile_iff (q : Source) : (compile q).isSome = true ↔ Ready q ∧ Bipartite (edges (q.1,boundary q)) := by
  by_cases good : ready q = true
  · simp only [compile,good,ite_true,Option.isSome_map,partition_iff,(ready_exact q).mp good,true_and]
  · have no : ¬ Ready q := fun yes => good ((ready_exact q).mpr yes)
    simp [compile,good,no]

theorem compile_exact {q : Source} {t : State} (found : compile q = some t) : Satisfiable t ↔ Satisfiable (input q) := by
  obtain ⟨good,side,colour,rfl⟩ := compile_data found
  exact contract_exact good colour

theorem contractFor_shape {q : Source} (thin : ProjectedPins.Binary q.1) (tag : Nat → Code) :
    (contractFor q tag).1.length = 2 ∧ ProjectedPins.Binary (contractFor q tag).2 := by
  refine ⟨rfl,fun r used => ?_⟩
  rcases List.mem_append.mp used with original | new
  · exact thin r original
  · obtain rfl := List.mem_singleton.mp new
    exact Nat.le_refl 2

theorem compile_shape {q : Source} {t : State} (found : compile q = some t) :
    t.1.length = 2 ∧ ProjectedPins.Binary t.2 := by
  obtain ⟨good,side,_,rfl⟩ := compile_data found
  exact contractFor_shape good.1 (bitCode side)

private theorem input_mem {q : Source} {v : Nat} : v ∈ (scaffold (input q)).vars ↔
    v ∈ q.1.vars ∨ v ∈ boundary q ∨ v ∈ locals q := by
  rw [scaffold_mem]
  constructor
  · rintro (ordinary | ⟨e,used,seen⟩)
    · obtain ⟨r,hr,sign,h⟩ := CNF.mem_vars.mp ordinary
      rcases List.mem_append.mp hr with old | new
      · exact .inl (CNF.mem_vars.mpr ⟨r,old,sign,h⟩)
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp new
        simp only [link,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with same | same
        · exact .inr (.inr (same.1.symm ▸ List.mem_map_of_mem he))
        · exact .inr (.inl (same.1.symm ▸ List.mem_dedup.mpr (List.mem_map_of_mem he)))
    · obtain rfl := List.mem_singleton.mp used
      exact .inr (.inr seen)
  · rintro (base | port | local_)
    · obtain ⟨r,hr,sign,h⟩ := CNF.mem_vars.mp base
      exact .inl (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,sign,h⟩)
    · obtain ⟨e,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp port)
      exact .inl (CNF.mem_vars.mpr ⟨link e,List.mem_append_right _ (List.mem_map_of_mem used),true,by simp [link]⟩)
    · exact .inr ⟨⟨locals q,true⟩,List.mem_singleton_self _,local_⟩

private theorem contractFor_mem {q : Source} {tag : Nat → Code} {v : Nat} (nonzero : ∀ x ∈ boundary q,tag x ≠ (false,false)) :
    v ∈ (scaffold (contractFor q tag)).vars ↔
    v ∈ q.1.vars ∨ v ∈ boundary q ∨ v ∈ [(signals q).1,(signals q).2] := by
  rw [scaffold_mem]
  constructor
  · rintro (ordinary | ⟨e,used,seen⟩)
    · obtain ⟨r,hr,sign,h⟩ := CNF.mem_vars.mp ordinary
      rcases List.mem_append.mp hr with old | new
      · exact .inl (CNF.mem_vars.mpr ⟨r,old,sign,h⟩)
      · obtain rfl := List.mem_singleton.mp new
        exact .inr (.inr (List.mem_map_of_mem (f := Prod.fst) h))
    · rcases List.mem_cons.mp used with rfl | last
      · rcases List.mem_cons.mp seen with rfl | port
        · exact .inr (.inr List.mem_cons_self)
        · exact .inr (.inl (List.mem_filter.mp port).1)
      · obtain rfl := List.mem_singleton.mp last
        rcases List.mem_cons.mp seen with rfl | port
        · exact .inr (.inr (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        · exact .inr (.inl (List.mem_filter.mp port).1)
  · rintro (base | port | live)
    · obtain ⟨r,hr,sign,h⟩ := CNF.mem_vars.mp base
      exact .inl (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,sign,h⟩)
    · cases h : (tag v).1
      · have east : (tag v).2 = true := by
          cases g : (tag v).2
          · exact (nonzero v port (Prod.ext h g)).elim
          · rfl
        exact .inr ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),
          List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨port,east⟩)⟩
      · exact .inr ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨port,h⟩)⟩
    · rcases List.mem_cons.mp live with rfl | next
      · exact .inr ⟨_,List.mem_cons_self,List.mem_cons_self⟩
      · obtain rfl := List.mem_singleton.mp next
        exact .inr ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),List.mem_cons_self⟩

theorem contractFor_live_count {q : Source} {tag : Nat → Code} (good : Ready q)
    (nonzero : ∀ x ∈ boundary q,tag x ≠ (false,false)) :
    (scaffold (contractFor q tag)).distinctVars.length + (locals q).length =
      (scaffold (input q)).distinctVars.length + 2 := by
  let base := (q.1.vars ++ boundary q).dedup
  let keep := [(signals q).1,(signals q).2]
  have s := signals_inside good
  have kept : keep ⊆ locals q := by
    intro v used
    simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at used
    exact used.elim (fun e => e.symm ▸ s.1) (fun e => e.symm ▸ s.2.1)
  have glued {xs : Names} (unique : xs.Nodup) (included : xs ⊆ locals q) : (base ++ xs).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_dedup _,unique,?_⟩
    intro x baseUsed y inXs eq
    subst y
    have h := good.2.2.2 x (included inXs)
    rcases List.mem_append.mp (List.mem_dedup.mp baseUsed) with b | p
    · exact h.1 b
    · exact h.2 p
  have old : (scaffold (input q)).distinctVars.Perm (base ++ locals q) := by
    apply (List.perm_ext_iff_of_nodup (CNF.nodup_distinctVars _) (glued good.2.1 (List.Subset.refl _))).mpr
    intro v
    simp only [CNF.mem_distinctVars,input_mem,List.mem_append,base,List.mem_dedup,or_assoc]
  have next : (scaffold (contractFor q tag)).distinctVars.Perm (base ++ keep) := by
    have unique : keep.Nodup := by simp [keep,s.2.2]
    apply (List.perm_ext_iff_of_nodup (CNF.nodup_distinctVars _) (glued unique kept)).mpr
    intro v
    simp only [CNF.mem_distinctVars,contractFor_mem nonzero,List.mem_append,base,keep,List.mem_dedup,or_assoc]
  rw [old.length_eq,next.length_eq,List.length_append,List.length_append]
  simp only [keep,List.length_cons,List.length_nil]
  omega

theorem compile_live_count {q : Source} {t : State} (found : compile q = some t) :
    (scaffold t).distinctVars.length + (locals q).length = (scaffold (input q)).distinctVars.length + 2 := by
  obtain ⟨good,side,_,rfl⟩ := compile_data found
  exact contractFor_live_count (tag := bitCode side) good (fun v _ => by unfold bitCode; cases side.contains v <;> decide)

def solve (q : Source) : Option Bool := (compile q).bind (AffineRelativeBasis.solveRank 2)

theorem solve_exact {q : Source} {b : Bool} (found : solve q = some b) : b = true ↔ Satisfiable (input q) := by
  obtain ⟨t,built,done⟩ := Option.bind_eq_some_iff.mp found
  exact (AffineRelativeBasis.solveRank_exact done).trans (compile_exact built)

theorem solve_iff (q : Source) : (solve q).isSome = true ↔ Ready q ∧ Bipartite (edges (q.1,boundary q)) := by
  rw [← compile_iff]
  cases built : compile q with
  | none => simp [solve,built]
  | some t =>
    have shape := compile_shape built
    have count : (AffineRelativeBasis.project t).1.length ≤ 2 := (AffineRows.project_length _ _).trans shape.1.le
    have answer := (AffineRelativeBasis.solveRank_domain 2 t).mpr
      ⟨shape.2,.inr ⟨(AffineRelativeBasis.project t).1,count,fun _ _ => Iff.rfl⟩⟩
    simpa only [solve,built,Option.bind_some,Option.isSome_some,iff_true] using answer

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Wires
