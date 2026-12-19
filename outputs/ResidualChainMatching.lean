import ResidualSemanticSupportChoiceMatchingNative

/-! Recover allocation demands from chains between positive and negative unit clauses. -/
namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)

set_option maxHeartbeats 400000

abbrev Edge := Nat × Nat × Nat
abbrev Network := List Edge × List Nat
abbrev Walk := Nat × List Nat
abbrev Demands := List (List Nat)

def sourceClause (e : Edge) : Clause Nat := [(e.1,false),(e.2.1,true),(e.2.2,true)]

def readEdge : Clause Nat → Option Edge
  | [(u,false),(x,true),(v,true)] => some (u,x,v)
  | _ => none

def readUnit (b : Bool) : Clause Nat → Option Nat
  | [(u,c)] => if c == b then some u else none
  | _ => none

theorem readEdge_exact (r : Clause Nat) (e : Edge) : readEdge r = some e ↔ r = sourceClause e := by
  rcases r with _ | ⟨⟨u,b⟩,_ | ⟨⟨x,c⟩,_ | ⟨⟨v,d⟩,rest⟩⟩⟩
  · simp [readEdge,sourceClause]
  · cases b <;> simp [readEdge,sourceClause]
  · cases b <;> cases c <;> simp [readEdge,sourceClause]
  · cases rest with
    | nil => cases b <;> cases c <;> cases d <;> simp [readEdge,sourceClause,Prod.ext_iff,eq_comm]
    | cons l ls => cases b <;> cases c <;> cases d <;> simp [readEdge,sourceClause]

theorem readUnit_exact (b : Bool) (r : Clause Nat) (u : Nat) :
    readUnit b r = some u ↔ r = [(u,b)] := by
  rcases r with _ | ⟨⟨v,c⟩,_ | ⟨t,ts⟩⟩
  · simp [readUnit]
  · cases b <;> cases c <;> simp [readUnit]
  · simp [readUnit]

def network (f : CNF Nat) : Network := (f.filterMap readEdge,f.filterMap (readUnit false))

def roots (f : CNF Nat) : List Nat := f.filterMap (readUnit true)

theorem edge_mem {f : CNF Nat} {e : Edge} : e ∈ (network f).1 ↔ sourceClause e ∈ f := by
  simp only [network,List.mem_filterMap,readEdge_exact,exists_eq_right]

theorem sink_mem {f : CNF Nat} {v : Nat} : v ∈ (network f).2 ↔ [(v,false)] ∈ f := by
  simp only [network,List.mem_filterMap,readUnit_exact,exists_eq_right]

theorem root_mem {f : CNF Nat} {v : Nat} : v ∈ roots f ↔ [(v,true)] ∈ f := by
  simp only [roots,List.mem_filterMap,readUnit_exact,exists_eq_right]

def next (ns : Network) (u : Nat) : Option Edge :=
  ns.1.find? fun e => e.1 == u

def walkStep (ns : Network) (s : Walk) : Walk :=
  if ns.2.contains s.1 then s
  else ((next ns s.1).map fun e => (e.2.2,e.2.1 :: s.2)).getD s

def walk (ns : Network) (r : Nat) : Walk := (walkStep ns)^[ns.1.length] (r,[])

def demandOf (ns : Network) (r : Nat) : Option (List Nat) :=
  let s := walk ns r
  if ns.2.contains s.1 then some s.2 else none

def demands (f : CNF Nat) : Demands :=
  let ns := network f
  (roots f).filterMap (demandOf ns)

private theorem edge_progress {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {e : Edge} (he : e ∈ (network f).1) (active : a e.1 = true) :
    a e.2.2 = true ∨ a e.2.1 = true := by
  have clause := (CNF.eval_eq_true_iff ..).mp model _ (edge_mem.mp he)
  simpa [sourceClause,Clause.eval_cons,Literal.eval,active,Bool.or_eq_true,or_comm] using clause

private theorem step_keeps {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    (s : Walk) (before : a s.1 = true ∨ ∃ x ∈ s.2,a x = true) :
    a (walkStep (network f) s).1 = true ∨ ∃ x ∈ (walkStep (network f) s).2,a x = true := by
  unfold walkStep
  split
  · exact before
  cases found : next (network f) s.1 with
  | none => simpa only [found,Option.map_none,Option.getD_none] using before
  | some e =>
    simp only [Option.map_some,Option.getD_some]
    rcases before with active | ⟨v,hv,h⟩
    · have hit := found
      unfold next at hit
      have foundKey : (e.1 == s.1) = true := List.find?_some (p := fun e : Edge => e.1 == s.1) hit
      have equals := beq_iff_eq.mp foundKey
      exact (edge_progress model (List.mem_of_find?_eq_some hit) (equals.symm ▸ active)).imp id
        (fun h => ⟨e.2.1,List.mem_cons_self,h⟩)
    · exact .inr ⟨v,List.mem_cons_of_mem _ hv,h⟩

theorem demand_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {r : Nat} (root : r ∈ roots f) {xs : List Nat} (found : demandOf (network f) r = some xs) :
    ∃ x ∈ xs,a x = true := by
  have start : a r = true := by
    simpa [Clause.eval_cons,Literal.eval] using (CNF.eval_eq_true_iff ..).mp model _ (root_mem.mp root)
  have invariant (k : Nat) :
      let s := (walkStep (network f))^[k] (r,[])
      a s.1 = true ∨ ∃ x ∈ s.2,a x = true := by
    induction k with
    | zero => exact .inl start
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact step_keeps model _ ih
  change (if (network f).2.contains (walk (network f) r).1 then some (walk (network f) r).2 else none) = some xs at found
  split at found
  · rename_i ends
    have off : a (walk (network f) r).1 = false := by
      simpa [Clause.eval_cons,Literal.eval] using
        (CNF.eval_eq_true_iff ..).mp model _ (sink_mem.mp (List.contains_iff_mem.mp ends))
    have choices := (invariant (network f).1.length).resolve_left (fun h => Bool.false_ne_true (off.symm.trans h))
    exact (Option.some.inj found) ▸ choices
  · contradiction

theorem demands_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ∀ xs ∈ demands f,∃ x ∈ xs,a x = true := by
  intro xs used
  obtain ⟨r,hr,found⟩ := List.mem_filterMap.mp used
  exact demand_sound model hr found

def clash (f : CNF Nat) (x y : Nat) : Bool :=
  f.contains [(x,false),(y,false)] || f.contains [(y,false),(x,false)]

def aligned (f : CNF Nat) (ds : Demands) : Bool :=
  ds.zipIdx.all fun a => ds.zipIdx.all fun b =>
    a.2 == b.2 || (a.1.zip b.1).all fun p => clash f p.1 p.2

def slot (i : Nat) : Choice := (i,0,false)

def allocation (ds : Demands) : Lists :=
  ds.map fun xs => (List.range xs.length).map slot

private theorem clash_not_both {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {x y : Nat} (blocked : clash f x y = true) (hx : a x = true) (hy : a y = true) : False := by
  rcases Bool.or_eq_true_iff.mp blocked with forward | reverse
  · have clause := (CNF.eval_eq_true_iff ..).mp model _ (List.contains_iff_mem.mp forward)
    simp [Clause.eval_cons,Literal.eval,hx,hy] at clause
  · have clause := (CNF.eval_eq_true_iff ..).mp model _ (List.contains_iff_mem.mp reverse)
    simp [Clause.eval_cons,Literal.eval,hx,hy] at clause

theorem aligned_matchable {f : CNF Nat} {ds : Demands} (ok : aligned f ds = true)
    {a : Nat → Bool} (model : f.eval a = true) (offered : ∀ xs ∈ ds,∃ x ∈ xs,a x = true) :
    Matchable (allocation ds) := by
  classical
  have sizes : (allocation ds).length = ds.length := List.length_map _
  let source (i : Fin (allocation ds).length) : Fin ds.length := Fin.cast sizes i
  have ticket (i : Fin ds.length) : ∃ j : Fin ds[i.val].length,a ds[i.val][j.val] = true := by
    obtain ⟨x,hx,yes⟩ := offered ds[i.val] (List.getElem_mem i.isLt)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨j,hj⟩,yes⟩
  let chosen (i : Fin ds.length) : Fin ds[i.val].length := Classical.choose (ticket i)
  let pick (i : Fin (allocation ds).length) := slot (chosen (source i)).val
  refine ⟨pick,?_,?_⟩
  · intro i j same
    by_contra distinct
    let p := source i
    let q := source j
    have ne : p.val ≠ q.val := fun eq => distinct (Fin.ext eq)
    have hp : (ds[p.val],p.val) ∈ ds.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem p.isLt)
    have hq : (ds[q.val],q.val) ∈ ds.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem q.isLt)
    have localOK := List.all_eq_true.mp (List.all_eq_true.mp ok _ hp) _ hq
    have pairs := (Bool.or_eq_true_iff.mp localOK).resolve_left (fun e => ne (beq_iff_eq.mp e))
    have sameIndex : (chosen p).val = (chosen q).val := congrArg Prod.fst same
    have here : (chosen p).val < (ds[p.val].zip ds[q.val]).length := by
      rw [List.length_zip]
      exact Nat.lt_min.mpr ⟨(chosen p).isLt,sameIndex.symm ▸ (chosen q).isLt⟩
    have edge : (ds[p.val][(chosen p).val],ds[q.val][(chosen q).val]) ∈ ds[p.val].zip ds[q.val] := by
      have present := List.getElem_mem here
      rw [List.getElem_zip] at present
      simpa only [sameIndex] using present
    exact clash_not_both model (List.all_eq_true.mp pairs _ edge)
      (Classical.choose_spec (ticket p)) (Classical.choose_spec (ticket q))
  · intro i
    have use : (chosen (source i)).val ∈ List.range (getElem ds i.val (sizes ▸ i.isLt)).length :=
      List.mem_range.mpr (chosen (source i)).isLt
    exact (by simpa only [pick,allocation,List.getElem_map] using List.mem_map_of_mem (f := slot) use)

def reject (f : CNF Nat) : Bool :=
  let ds := demands f
  aligned f ds && !(decideMatch (allocation ds))

theorem reject_sound {f : CNF Nat} (hit : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨check,no⟩ := Bool.and_eq_true_iff.mp hit
  have foundMatch := (decideMatch_exact _).mpr (aligned_matchable check model (demands_sound model))
  simp [foundMatch] at no

end CanonicalResidual.ChainMatching
