import ResidualPrivateLinkWidthSafe
import ResidualPhaseRelayChainNative
import ResidualWideClauseCount

namespace CanonicalResidual.PrivateLinkComponents.Projection.Repack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open SignedPropagationSubstitution (tautology tautology_true)
open SignedChoice.HallCuts.RowComponents (contained)
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

abbrev Frame := List Nat × List Link
abbrev View := Frame × Clause Nat

def collect (p : Input) : Frame :=
  let ns := region p
  (ns, localLinks (links p.1) ns)

def read (p : Input) : View :=
  let s := collect p
  (s,border p.1 s.1 (s.2.map Prod.fst))

def void (v : View) : Bool := decide (v.1.1.length ≤ v.1.2.length) || tautology v.2

def ready (p : Input) : Bool :=
  let v := read p
  void v || decide (v.2.length < v.1.1.length + 2)

def body (v : View) : CNF Nat :=
  if void v then [] else RelayChain.split (v.1.2.map Prod.fst) v.2

def replace (p : Input) : CNF Nat :=
  let v := read p
  outside p.1 v.1.1 ++ body v

def choose (f : CNF Nat) : Option Link := (links f).find? (fun e => ready (f,e.2.1))

def step (f : CNF Nat) : CNF Nat := (choose f).elim f (fun e => replace (f,e.2.1))

def prepare (f : CNF Nat) : CNF Nat := step^[f.length] f

private theorem names_unique (p : Input) : ((read p).1.2.map Prod.fst).Nodup :=
  (link_names_nodup p.1).sublist ((List.filter_sublist ..).map Prod.fst)

private theorem boundary_visible {p : Input} {l : Literal Nat} (seen : l ∈ (read p).2) :
    l ∈ (inRegion p.1 (read p).1.1).flatten ∧ l.1 ∉ (read p).1.2.map Prod.fst := by
  obtain ⟨inside,fresh⟩ := List.mem_filter.mp (List.mem_dedup.mp seen)
  change (!((read p).1.2.map Prod.fst).contains l.1) = true at fresh
  exact ⟨inside,fun used => by rw [List.contains_iff_mem.mpr used] at fresh; contradiction⟩

private theorem every_wire {p : Input} {v : Nat} (used : v ∈ (read p).1.2.map Prod.fst) (b : Bool) :
    (v,b) ∈ (inRegion p.1 (read p).1.1).flatten := by
  obtain ⟨e,pair,rfl⟩ := List.mem_map.mp used
  have ⟨live,inside⟩ := List.mem_filter.mp pair
  have atEnd : endpoint e b ∈ (read p).1.1 :=
    List.contains_iff_mem.mp (List.all_eq_true.mp inside _ (by cases b <;> simp [ends,endpoint]))
  obtain ⟨bounded,atRow⟩ := (link_fields live).2 b
  exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem atEnd,(atRow _ bounded).mpr rfl⟩

private theorem private_exact {f : CNF Nat} (root : Fin f.length) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (replace (f,root.val)).eval b = true ∧
      ∀ v, v ∉ (read (f,root.val)).1.2.map Prod.fst → b v = a v) ↔
    (∃ b : Nat → Bool, f.eval b = true ∧
      ∀ v, v ∉ (read (f,root.val)).1.2.map Prod.fst → b v = a v) := by
  have originalExact : (reduceAt (f,root.val)).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧
        ∀ v, v ∉ (read (f,root.val)).1.2.map Prod.fst → b v = a v :=
    reduceAt_exact_names root a
  rw [← originalExact]
  let w := read (f,root.val)
  let ns := w.1.1
  let es := w.1.2
  let r := w.2
  let keys := es.map Prod.fst
  let frame := outside f ns
  have agreeFrame {b : Nat → Bool} (kept : ∀ v, v ∉ keys → b v = a v) :
      frame.eval b = frame.eval a := outside_eval_names root kept
  have visible {l : Literal Nat} (used : l ∈ r) : l.1 ∉ keys :=
    (boundary_visible (p := (f,root.val)) used).2
  have original : reduceAt (f,root.val) = frame ++ summary f ns es := by
    simp [reduceAt,root.isLt,frame,ns,es,w,read,collect]
  rw [original,CNF.eval_append,Bool.and_eq_true]
  change (∃ b : Nat → Bool, (frame ++ body w).eval b = true ∧
    ∀ v, v ∉ keys → b v = a v) ↔ frame.eval a = true ∧ (summary f ns es).eval a = true
  have frameBody (b : Nat → Bool) : (frame ++ body w).eval b = true ↔
      frame.eval b = true ∧ (body w).eval b = true := by rw [CNF.eval_append,Bool.and_eq_true]
  by_cases closed : ns.length ≤ es.length
  · have vacant : void w = true := by
      change (decide (ns.length ≤ es.length) || tautology r) = true
      simp [closed]
    have noSummary : summary f ns es = [] := ite_eq_left closed
    simp only [body,vacant,ite_true,List.append_nil,noSummary,CNF.eval_nil,and_true]
    exact ⟨fun ⟨b,on,kept⟩ => (agreeFrame kept).symm.trans on,fun on => ⟨a,on,fun _ _ => rfl⟩⟩
  · have single : summary f ns es = [r] := ite_eq_right closed
    have rowEval : (summary f ns es).eval a = r.eval a := by simp [single,CNF.eval_cons,CNF.eval_nil]
    rw [rowEval]
    by_cases taut : tautology r = true
    · have vacant : void w = true := by
        change (decide (ns.length ≤ es.length) || tautology r) = true
        simp [taut]
      simp only [body,vacant,ite_true,List.append_nil,tautology_true r a taut,and_true]
      exact ⟨fun ⟨b,on,kept⟩ => (agreeFrame kept).symm.trans on,fun on => ⟨a,on,fun _ _ => rfl⟩⟩
    · have occupied : void w = false := by
        change (decide (ns.length ≤ es.length) || tautology r) = false
        simp [closed,Bool.eq_false_of_not_eq_true taut]
      have branch : body w = RelayChain.split keys r := ite_eq_right (by simp [occupied])
      constructor
      · rintro ⟨b,on,kept⟩
        obtain ⟨keeps,localModel⟩ := (frameBody b).mp on
        rw [branch] at localModel
        have same : r.eval b = r.eval a := Clause.eval_congr (fun l seen => kept l.1 (visible seen))
        exact ⟨(agreeFrame kept).symm.trans keeps,same ▸ RelayChain.split_sound _ _ _ localModel⟩
      · rintro ⟨keeps,localModel⟩
        obtain ⟨b,on,kept⟩ := RelayChain.split_lift keys r a (names_unique (f,root.val))
          (fun _ => visible) localModel
        exact ⟨b,(frameBody b).mpr ⟨(agreeFrame kept).trans keeps,by rwa [branch]⟩,kept⟩

theorem replace_exact {f : CNF Nat} (root : Fin f.length) (a : Nat → Bool) :
    WideAuxiliary.ExtendsBy (replace (f,root.val)) ((read (f,root.val)).1.2.map Prod.fst).toFinset a ↔
      WideAuxiliary.ExtendsBy f ((read (f,root.val)).1.2.map Prod.fst).toFinset a := by
  simpa only [WideAuxiliary.ExtendsBy,List.mem_toFinset,and_comm] using private_exact root a

theorem replace_sat {f : CNF Nat} (root : Fin f.length) :
    (replace (f,root.val)).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := (private_exact root a).mp ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,yes,_⟩ := (private_exact root a).mpr ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,yes⟩

private theorem reserve_unique {ns : List Nat} (unique : ns.Nodup) :
    (RelayChain.reserve ns).Nodup := by
  induction ns with
  | nil => simp [RelayChain.reserve]
  | cons n ns ih =>
    obtain ⟨off,other⟩ := List.nodup_cons.mp unique
    simp only [RelayChain.reserve,List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons]
    exact ⟨by simp [List.mem_flatMap,off],by simp [List.mem_flatMap,off],ih other⟩

private theorem body_literals (p : Input) :
    (body (read p)).flatten.Subperm (inRegion p.1 (read p).1.1).flatten := by
  let v := read p
  let ns := v.1.2.map Prod.fst
  by_cases off : void v = true
  · simp [body,v,off,List.nil_subperm]
  have fresh : (v.2 ++ RelayChain.reserve ns).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_dedup _,reserve_unique (names_unique p),?_⟩
    intro l here there
    obtain ⟨n,used,sign⟩ := List.mem_flatMap.mp there
    have eq : l.1 = n := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at sign
      rcases sign with rfl | rfl <;> rfl
    exact (boundary_visible (p := p) here).2 (eq.symm ▸ used)
  have paid : (v.2 ++ RelayChain.reserve ns) ⊆ (inRegion p.1 v.1.1).flatten := by
    intro l hl
    rcases List.mem_append.mp hl with here | available
    · exact (boundary_visible (p := p) here).1
    · obtain ⟨n,used,lit⟩ := List.mem_flatMap.mp available
      simp only [List.mem_cons,List.not_mem_nil,or_false] at lit
      rcases lit with rfl | rfl
      · exact every_wire (p := p) used true
      · exact every_wire (p := p) used false
  change (body v).flatten.Subperm _
  rw [body,ite_eq_right off]
  exact (RelayChain.split_literals ns v.2).trans (List.subperm_of_subset fresh paid)

private theorem root_ok {f : CNF Nat} {e : Link} (seen : e ∈ links f) : e.2.1 < f.length :=
  ((link_fields seen).2 false).1

private theorem body_width_count {f : CNF Nat} {e : Link} (used : e ∈ links f)
    (yes : ready (f,e.2.1) = true) :
    (∀ r ∈ body (read (f,e.2.1)), r.length ≤ 3) ∧
      (body (read (f,e.2.1))).length < (read (f,e.2.1)).1.1.length := by
  let p : Input := (f,e.2.1)
  let v := read p
  let root : Fin f.length := ⟨e.2.1,root_ok used⟩
  have big : 2 ≤ v.1.1.length := Saturation.picked_region_big used
  have floor : v.1.1.length ≤ v.1.2.length + 1 := region_edge_floor f root
  change (void v || decide (v.2.length < v.1.1.length + 2)) = true at yes
  change (∀ r ∈ body v, r.length ≤ 3) ∧ (body v).length < v.1.1.length
  by_cases off : void v = true
  · simp [body,off,show 0 < v.1.1.length by omega]
  have short := of_decide_eq_true ((Bool.or_eq_true_iff.mp yes).resolve_left off)
  have enough : v.2.length ≤ (v.1.2.map Prod.fst).length + 3 := by simp only [List.length_map]; omega
  obtain ⟨width,size⟩ := RelayChain.split_width_count _ v.2 enough
  rw [body,ite_eq_right off]
  exact ⟨width,by rw [size]; omega⟩

private theorem alternative_lower {v : View} {g : CNF Nat} {aux : Finset Nat}
    (unique : v.2.Nodup) (plain : tautology v.2 = false)
    (width : ∀ r ∈ g, r.length ≤ 3) (representation : WideAuxiliary.Represents g aux v.2) :
    max 1 (v.2.length - 2) ≤ g.length := by
  obtain ⟨a,off⟩ := WidthBarrier.exists_denial plain
  have lower := WideAuxiliary.CriticalCore.clause_count_lower width representation unique
    (show v.2.eval a ≠ true by rw [off]; decide)
  have inhabited : g ≠ [] := by
    rintro rfl
    have bad := (representation a).mp ⟨a,fun _ _ => rfl,rfl⟩
    rw [off] at bad
    contradiction
  have count := List.length_pos_iff.mpr inhabited
  omega

theorem accepted_body_minimum {f : CNF Nat} {e : Link} {g : CNF Nat} {aux : Finset Nat}
    (used : e ∈ links f) (yes : ready (f,e.2.1) = true)
    (width : ∀ r ∈ g, r.length ≤ 3)
    (representation : WideAuxiliary.Represents g aux (read (f,e.2.1)).2) :
    (body (read (f,e.2.1))).length ≤ g.length := by
  let v := read (f,e.2.1)
  change (body v).length ≤ g.length
  by_cases off : void v = true
  · simp [body,off]
  have plain : tautology v.2 = false := Bool.eq_false_iff.mpr (fun taut => off (by simp [void,taut]))
  have enough : v.2.length ≤ (v.1.2.map Prod.fst).length + 3 := by
    have floor : v.1.1.length ≤ v.1.2.length + 1 := region_edge_floor f ⟨e.2.1,root_ok used⟩
    change (void v || decide (v.2.length < v.1.1.length + 2)) = true at yes
    have short := of_decide_eq_true ((Bool.or_eq_true_iff.mp yes).resolve_left off)
    simp only [List.length_map]
    omega
  rw [body,ite_eq_right off,(RelayChain.split_width_count _ _ enough).2]
  exact alternative_lower (List.nodup_dedup _) plain width representation

theorem rejected_body_cannot_shrink {f g : CNF Nat} {root : Nat} {aux : Finset Nat}
    (miss : ready (f,root) = false) (width : ∀ r ∈ g, r.length ≤ 3)
    (representation : WideAuxiliary.Represents g aux (read (f,root)).2) :
    (read (f,root)).1.1.length ≤ g.length := by
  let v := read (f,root)
  change (void v || decide (v.2.length < v.1.1.length + 2)) = false at miss
  have off : ¬ void v = true := fun t => by simp [t] at miss
  have plain : tautology v.2 = false := Bool.eq_false_iff.mpr (fun taut => off (by simp [void,taut]))
  have big : v.1.1.length + 2 ≤ v.2.length := by
    by_contra! lt
    simp [lt] at miss
  have low := alternative_lower (List.nodup_dedup _) plain width representation
  change v.1.1.length ≤ g.length
  omega

/-- In a deficient component the occurrence test finds every possible strict
clause-count improvement for its isolated boundary relation. -/
theorem ready_iff_shorter_encoding {f : CNF Nat} {e : Link} (used : e ∈ links f)
    (tree : (read (f,e.2.1)).1.2.length < (read (f,e.2.1)).1.1.length) :
    ready (f,e.2.1) = true ↔ ∃ (g : CNF Nat) (aux : Finset Nat),
      g.length < (read (f,e.2.1)).1.1.length ∧ (∀ r ∈ g, r.length ≤ 3) ∧
      WideAuxiliary.Represents g aux (read (f,e.2.1)).2 := by
  let p : Input := (f,e.2.1)
  let v := read p
  let keys := v.1.2.map Prod.fst
  constructor
  · intro yes
    obtain ⟨width,drop⟩ := body_width_count used yes
    refine ⟨body v,keys.toFinset,drop,width,?_⟩
    intro a
    by_cases off : void v = true
    · have taut : tautology v.2 = true := by
        change (decide (v.1.1.length ≤ v.1.2.length) || tautology v.2) = true at off
        have deficient : ¬ v.1.1.length ≤ v.1.2.length := Nat.not_le_of_gt tree
        simp [deficient] at off
        exact off
      rw [body,ite_eq_left off,tautology_true _ a taut]
      exact ⟨fun _ => rfl,fun _ => ⟨a,fun _ _ => rfl,rfl⟩⟩
    · rw [body,ite_eq_right off]
      have fresh (l : Literal Nat) (hl : l ∈ v.2) : l.1 ∉ keys := (boundary_visible (p := p) hl).2
      constructor
      · rintro ⟨b,kept,model⟩
        have same : v.2.eval b = v.2.eval a := Clause.eval_congr
          (fun l hl => kept l.1 (fun inside => fresh l hl (List.mem_toFinset.mp inside)))
        exact same ▸ RelayChain.split_sound _ _ _ model
      · intro model
        obtain ⟨b,yes,kept⟩ := RelayChain.split_lift keys v.2 a (names_unique p) fresh model
        exact ⟨b,fun v off => kept v (fun h => off (List.mem_toFinset.mpr h)),yes⟩
  · rintro ⟨g,aux,drop,width,exact⟩
    cases h : ready (f,e.2.1)
    · exact (Nat.not_lt_of_ge (rejected_body_cannot_shrink h width exact) drop).elim
    · rfl

theorem replace_decreases {f : CNF Nat} {e : Link} (used : e ∈ links f) (yes : ready (f,e.2.1) = true) :
    (replace (f,e.2.1)).length < f.length := by
  have drop := (body_width_count used yes).2
  have parts := (Saturation.region_partition f e.2.1).length_eq
  simp only [List.length_append,inRegion,List.length_map] at parts
  have rowCount : (replace (f,e.2.1)).length =
      (outside f (region (f,e.2.1))).length + (body (read (f,e.2.1))).length :=
    List.length_append ..
  rw [rowCount]
  change (body (read (f,e.2.1))).length < (region (f,e.2.1)).length at drop
  omega

private theorem append_bits (a b : CNF Nat) :
    (encCNF (a ++ b)).length = (encCNF a).length + (encCNF b).length := by
  change (encList BatchBinary.encRow (a ++ b)).length =
    (encList BatchBinary.encRow a).length + (encList BatchBinary.encRow b).length
  rw [encList_append,List.length_append]

theorem replace_bits {f : CNF Nat} {e : Link} (used : e ∈ links f) (yes : ready (f,e.2.1) = true) :
    (encCNF (replace (f,e.2.1))).length ≤ (encCNF f).length := by
  let p : Input := (f,e.2.1)
  let regionRows := inRegion f (region p)
  let kept := outside f (region p)
  let produced := body (read p)
  change (encCNF (kept ++ produced)).length ≤ (encCNF f).length
  obtain ⟨ordered,perm,sub⟩ := List.subperm_iff.mp (body_literals p)
  have payload : (BatchBinary.encRow produced.flatten).length ≤ (BatchBinary.encRow regionRows.flatten).length :=
    (length_encList_sublist BatchBinary.encLit sub).trans_eq (RelayUnion.perm_bits BatchBinary.encLit perm)
  have rows : produced.length < regionRows.length := by
    have short := (body_width_count used yes).2
    change produced.length < (region p).length at short
    change produced.length < ((region p).map (fun i => f.getD i [])).length
    rwa [List.length_map]
  have size : (encCNF produced).length ≤ (encCNF regionRows).length := by
    have left : (encCNF produced).length =
        2*(BatchBinary.encRow produced.flatten).length+produced.length :=
      RelayUnion.flatten_budget produced
    have right : (encCNF regionRows).length =
        2*(BatchBinary.encRow regionRows.flatten).length+regionRows.length :=
      RelayUnion.flatten_budget regionRows
    rw [left,right]
    omega
  have parts : (encCNF (kept ++ regionRows)).length = (encCNF f).length :=
    RelayUnion.perm_bits BatchBinary.encRow (Saturation.region_partition f e.2.1)
  rw [← parts,append_bits,append_bits]
  exact Nat.add_le_add_left size _

theorem replace_width {f : CNF Nat} {e : Link} (used : e ∈ links f)
    (yes : ready (f,e.2.1) = true) (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ replace (f,e.2.1), r.length ≤ 3 := by
  intro r hr
  change r ∈ outside f (region (f,e.2.1)) ++ body (read (f,e.2.1)) at hr
  rcases List.mem_append.mp hr with exterior | compressed
  · exact width r ((Saturation.region_partition f e.2.1).mem_iff.mp (List.mem_append_left _ exterior))
  · exact (body_width_count used yes).1 r compressed

attribute [local irreducible] links ready in
theorem choose_spec {f : CNF Nat} {e : Link} (picked : choose f = some e) :
    e ∈ links f ∧ ready (f,e.2.1) = true :=
  ⟨List.mem_of_find?_eq_some picked,List.find?_some (p := fun (e : Link) => ready (f,e.2.1)) picked⟩

theorem step_bits (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length := by
  cases h : choose f with
  | none => simp [step,h]
  | some e =>
    rw [step,h,Option.elim_some]
    exact replace_bits (choose_spec h).1 (choose_spec h).2

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : choose f with
  | none => simp [step,h]
  | some e =>
    rw [step,h,Option.elim_some]
    exact replace_sat ⟨e.2.1,root_ok (choose_spec h).1⟩

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ step f, r.length ≤ 3 := by
  cases h : choose f with
  | none => simpa [step,h] using width
  | some e =>
    rw [step,h,Option.elim_some]
    exact replace_width (choose_spec h).1 (choose_spec h).2 width

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have inv (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih
  exact inv _

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ prepare f, r.length ≤ 3 := by
  have inv (n : Nat) : ∀ r ∈ step^[n] f, r.length ≤ 3 := by
    induction n with
    | zero => exact width
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact inv _

private theorem settles (n : Nat) (f : CNF Nat) (budget : f.length ≤ n) :
    choose (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    cases h : choose f with
    | none => exact h
    | some e =>
      have size := replace_decreases (choose_spec h).1 (choose_spec h).2
      omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : choose f with
    | none =>
      have fixed : step f = f := by simp [step,h]
      simpa only [fixed,Function.iterate_fixed fixed] using h
    | some e =>
      have size := replace_decreases (choose_spec h).1 (choose_spec h).2
      rw [step,h,Option.elim_some]
      exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) : choose (prepare f) = none := settles _ _ le_rfl

#print axioms replace_exact
#print axioms replace_decreases
#print axioms replace_bits
#print axioms accepted_body_minimum
#print axioms rejected_body_cannot_shrink
#print axioms ready_iff_shorter_encoding
#print axioms prepare_sat
#print axioms prepare_width
#print axioms prepare_fixed

end CanonicalResidual.PrivateLinkComponents.Projection.Repack
