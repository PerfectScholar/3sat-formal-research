import ResidualGuardedParityStreams

/-! Two constant-width summaries of the same inputs can hide incompatible read orders. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffinePropagationBarrier (selector pickLiteral pick_exact)

abbrev Entry := Nat × Literal Nat × Bool
abbrev Indexed := Clause Nat × Nat

def entry (p : Indexed) (k : Nat) : Entry := (selector p.2 k,pickLiteral p.1 k,decide (k = 2))
def block (p : Indexed) : List Entry := [entry p 0,entry p 1,entry p 2]
def entries (f : CNF Nat) : List Entry := f.zipIdx.flatMap block

def clauseInstruction (e : Entry) : Instruction := (e.1,false,e.2.2,e.2.1.2)
def equalityInstruction (test : Bool) (e : Entry) : Instruction := (e.1,true,test,false)

def left (f : CNF Nat) : Program := (entries f).map clauseInstruction
def group (f : CNF Nat) (v : Nat) : List Entry := (entries f).filter fun e => e.2.1.1 == v

def equalityBlock : List Entry → Program
  | [] => []
  | e::rest => equalityInstruction false e :: rest.map (equalityInstruction true)

def right (f : CNF Nat) : Program := f.distinctVars.flatMap fun v => equalityBlock (group f v)

def Traces (f : CNF Nat) (a : Assignment) : Prop :=
  ∃ x : Assignment, ∀ e ∈ entries f, a e.1 = x e.2.1.1

private theorem mem_entry {f : CNF Nat} {e : Entry} (h : e ∈ entries f) :
    ∃ p ∈ f.zipIdx, ∃ k ≤ 2, e = entry p k := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp h
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨p,hp,0,by decide,rfl⟩
  · exact ⟨p,hp,1,by decide,rfl⟩
  · exact ⟨p,hp,2,by decide,rfl⟩

private theorem entry_present {f : CNF Nat} {p : Indexed} (h : p ∈ f.zipIdx) {k : Nat} (hk : k ≤ 2) :
    entry p k ∈ entries f := by
  apply List.mem_flatMap.mpr
  refine ⟨p,h,?_⟩
  have casesK : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases casesK with rfl | rfl | rfl <;> simp [block]

private theorem pick_mem {c : Clause Nat} (bound : 0 < c.length ∧ c.length ≤ 3) {k : Nat} (hk : k ≤ 2) :
    pickLiteral c k ∈ c := by
  have casesK : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  · simp at bound
  · rcases casesK with rfl | rfl | rfl <;> simp [pickLiteral]
  · rcases casesK with rfl | rfl | rfl <;> simp [pickLiteral]
  · rcases casesK with rfl | rfl | rfl <;> simp [pickLiteral]
  · simp at bound
    omega

private theorem entry_name {f : CNF Nat} (width : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3)
    {e : Entry} (h : e ∈ entries f) : e.2.1.1 ∈ f.distinctVars := by
  obtain ⟨p,hp,k,hk,rfl⟩ := mem_entry h
  have pc := List.fst_mem_of_mem_zipIdx hp
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨p.1,pc,(pickLiteral p.1 k).2,pick_mem (width p.1 pc) hk⟩)

private theorem slot_injective {i j k l : Nat} (kb : k ≤ 2) (lb : l ≤ 2)
    (eq : selector i k = selector j l) : i = j ∧ k = l := by
  unfold selector at eq
  omega

private theorem entry_ext {f : CNF Nat} {e d : Entry} (he : e ∈ entries f) (hd : d ∈ entries f)
    (key : e.1 = d.1) : e = d := by
  obtain ⟨p,hp,k,hk,rfl⟩ := mem_entry he
  obtain ⟨q,hq,l,hl,rfl⟩ := mem_entry hd
  obtain ⟨idx,rfl⟩ := slot_injective hk hl key
  have pc := (List.mem_zipIdx' hp).2
  have qc := (List.mem_zipIdx' hq).2
  have same : p = q := Prod.ext (by rw [pc,qc]; congr) idx
  rw [same]

private theorem group_mem {f : CNF Nat} {v : Nat} {e : Entry} :
    e ∈ group f v ↔ e ∈ entries f ∧ e.2.1.1 = v := by
  simp [group]

private theorem equality_order (gs : List Entry) : (equalityBlock gs).map Prod.fst = gs.map Prod.fst := by
  cases gs <;> simp [equalityBlock,equalityInstruction,List.map_map,Function.comp_def]

theorem left_fresh (f : CNF Nat) : (order (left f)).Nodup := by
  have shape : order (left f) = f.zipIdx.flatMap (fun p => (block p).map Prod.fst) := by
    simp [left,order,entries,List.map_flatMap,List.map_map,Function.comp_def,clauseInstruction]
  rw [shape,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro p _
    simp [block,entry,selector]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj order
    simp only [List.getElem_zipIdx,Nat.zero_add]
    intro x hx y hy same
    have hit {p : Indexed} {x : Nat} (h : x ∈ (block p).map Prod.fst) :
        ∃ k ≤ 2, x = selector p.2 k := by
      simp only [block,List.map_cons,List.map_nil,entry,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨2,by decide,rfl⟩
    obtain ⟨k,hk,rfl⟩ := hit hx
    obtain ⟨l,hl,rfl⟩ := hit hy
    exact (Nat.ne_of_lt order) (slot_injective hk hl same).1

private theorem left_order (f : CNF Nat) : order (left f) = (entries f).map Prod.fst := by
  simp [left,order,clauseInstruction,List.map_map,Function.comp_def]

theorem right_fresh (f : CNF Nat) : (order (right f)).Nodup := by
  simp only [right,order,List.map_flatMap,equality_order,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro v _
    have unique := left_fresh f
    rw [left_order] at unique
    exact (List.filter_sublist.map _).nodup unique
  · have nodes : f.distinctVars.Pairwise (· ≠ ·) := CNF.nodup_distinctVars f
    apply nodes.imp
    intro v w different x hx y hy same
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    obtain ⟨eHere,vKey⟩ := group_mem.mp he
    obtain ⟨dHere,wKey⟩ := group_mem.mp hd
    have eq := entry_ext eHere dHere same
    exact different (vKey.symm.trans (eq ▸ wKey))

theorem same_names (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    (order (left f)).Perm (order (right f)) := by
  apply (List.perm_ext_iff_of_nodup (left_fresh f) (right_fresh f)).mpr
  intro v
  rw [left_order]
  simp only [right,order,List.map_flatMap,equality_order,List.mem_flatMap,List.mem_map,group_mem]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨e.2.1.1,entry_name valid he,e,⟨he,rfl⟩,rfl⟩
  · rintro ⟨_,_,e,⟨he,_⟩,rfl⟩
    exact ⟨e,he,rfl⟩

theorem lengths (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    (left f).length = 3*f.length ∧ (right f).length = 3*f.length := by
  have three (ps : List Indexed) : (ps.flatMap block).length = 3*ps.length := by
    induction ps with
    | nil => rfl
    | cons p tail ih =>
      simp only [List.flatMap_cons,List.length_append,block,List.length_cons,List.length_nil,ih]
      omega
  have l : (left f).length = 3*f.length := by
    simpa only [left,entries,List.length_map,List.length_zipIdx] using three f.zipIdx
  have r : (left f).length = (right f).length := by
    simpa only [order,List.length_map] using (same_names f valid).length_eq
  exact ⟨l,r.symm.trans l⟩

private theorem eqCheck_run (es : List Entry) (a : Assignment) (ok mem : Bool) :
    run (es.map (equalityInstruction true)) a (ok,mem) =
      (ok && es.all (fun e => a e.1 == mem),mem) := by
  induction es generalizing ok with
  | nil => simp [run]
  | cons e rest ih =>
    change run (rest.map (equalityInstruction true)) a (ok && (mem == a e.1),mem) = _
    rw [ih]
    simp only [List.all_cons,Bool.and_assoc]
    cases mem <;> cases a e.1 <;> rfl

private theorem eqBlock_exact (es : List Entry) (a : Assignment) (s : State) :
    (run (equalityBlock es) a s).1 = true ↔ s.1 = true ∧ ∃ b : Bool, ∀ e ∈ es, a e.1 = b := by
  rcases s with ⟨ok,mem⟩
  cases es with
  | nil => simp [equalityBlock,run]
  | cons e rest =>
    change (run (rest.map (equalityInstruction true)) a (ok,a e.1)).1 = true ↔ _
    rw [eqCheck_run]
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.forall_mem_cons]
    constructor
    · rintro ⟨good,all⟩
      exact ⟨good,a e.1,rfl,all⟩
    · rintro ⟨good,b,rfl,all⟩
      exact ⟨good,all⟩

private theorem right_groups (f : CNF Nat) (vs : List Nat) (a : Assignment) (s : State) :
    (run (vs.flatMap fun v => equalityBlock (group f v)) a s).1 = true ↔
      s.1 = true ∧ ∀ v ∈ vs, ∃ b : Bool, ∀ e ∈ group f v, a e.1 = b := by
  induction vs generalizing s with
  | nil => simp [run]
  | cons v rest ih =>
    simp only [List.flatMap_cons,run,List.foldl_append]
    change (run (rest.flatMap fun v => equalityBlock (group f v)) a
      (run (equalityBlock (group f v)) a s)).1 = true ↔ _
    rw [ih,eqBlock_exact,List.forall_mem_cons,and_assoc]

theorem right_exact (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (a : Assignment) :
    evaluate (right f) a = true ↔ Traces f a := by
  classical
  change (run _ a start).1 = true ↔ _
  rw [right,right_groups]
  constructor
  · rintro ⟨_,all⟩
    refine ⟨fun v => if h : v ∈ f.distinctVars then (all v h).choose else false,?_⟩
    intro e he
    have hv := entry_name valid he
    simpa only [dite_eq_left hv] using (all _ hv).choose_spec e (group_mem.mpr ⟨he,rfl⟩)
  · rintro ⟨x,hx⟩
    exact ⟨rfl,fun v _ => ⟨x v,fun e he => (hx e (group_mem.mp he).1).trans
      (congrArg x (group_mem.mp he).2)⟩⟩

private def hits (p : Indexed) (a : Assignment) : Bool :=
  ((a (selector p.2 0) == (pickLiteral p.1 0).2) ||
   (a (selector p.2 1) == (pickLiteral p.1 1).2)) ||
   (a (selector p.2 2) == (pickLiteral p.1 2).2)

private theorem clause_run (p : Indexed) (a : Assignment) (ok : Bool) :
    run ((block p).map clauseInstruction) a (ok,false) = (ok && hits p a,false) := by
  simp [block,entry,clauseInstruction,run,takeBit,hits,Bool.or_assoc]

private theorem left_groups (ps : List Indexed) (a : Assignment) (ok : Bool) :
    (run ((ps.flatMap block).map clauseInstruction) a (ok,false)).1 = true ↔
      ok = true ∧ ∀ p ∈ ps, hits p a = true := by
  induction ps generalizing ok with
  | nil => simp [run]
  | cons p rest ih =>
    simp only [List.flatMap_cons,List.map_append,run,List.foldl_append]
    change (run ((rest.flatMap block).map clauseInstruction) a
      (run ((block p).map clauseInstruction) a (ok,false))).1 = true ↔ _
    rw [clause_run,ih,Bool.and_eq_true,List.forall_mem_cons,and_assoc]

private theorem left_exact (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3)
    (a x : Assignment) (agree : ∀ e ∈ entries f, a e.1 = x e.2.1.1) :
    evaluate (left f) a = true ↔ f.eval x = true := by
  change (run ((f.zipIdx.flatMap block).map clauseInstruction) a (true,false)).1 = true ↔ _
  rw [left_groups,and_iff_right rfl,CNF.eval_eq_true_iff]
  have localEq (p : Indexed) (hp : p ∈ f.zipIdx) : hits p a = p.1.eval x := by
    have pIn := List.fst_mem_of_mem_zipIdx hp
    have fixed (k : Nat) (kBound : k ≤ 2) :
        a (selector p.2 k) = x (pickLiteral p.1 k).1 := agree _ (entry_present hp kBound)
    rw [pick_exact _ (valid _ pIn).1 (valid _ pIn).2]
    simp only [hits,fixed 0 (by decide),fixed 1 (by decide),fixed 2 (by decide),Literal.eval]
  constructor
  · intro all c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have slot : i < f.zipIdx.length := by simpa using hi
    have present : (f[i],i) ∈ f.zipIdx := by simpa using List.getElem_mem slot
    exact (localEq _ present) ▸ all _ present
  · intro all p hp
    rw [localEq p hp]
    exact all _ (List.fst_mem_of_mem_zipIdx hp)

theorem projection (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3)
    (x : Assignment) :
    (∃ a : Assignment, (∀ e ∈ entries f, a e.1 = x e.2.1.1) ∧
      evaluate (left f) a = true ∧ evaluate (right f) a = true) ↔ f.eval x = true := by
  classical
  constructor
  · rintro ⟨a,agree,here,_⟩
    exact (left_exact f valid a x agree).mp here
  · intro sat
    let a : Assignment := fun v => if h : ∃ e ∈ entries f, e.1 = v then x h.choose.2.1.1 else false
    have agree (e : Entry) (he : e ∈ entries f) : a e.1 = x e.2.1.1 := by
      let h : ∃ g ∈ entries f, g.1 = e.1 := ⟨e,he,rfl⟩
      have same := entry_ext h.choose_spec.1 he h.choose_spec.2
      simp only [a,dite_eq_left h,same]
    exact ⟨a,agree,(left_exact f valid a x agree).mpr sat,(right_exact f valid a).mpr ⟨x,agree⟩⟩

theorem join_iff (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    (∃ a, evaluate (left f) a = true ∧ evaluate (right f) a = true) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha,hr⟩
    obtain ⟨x,agree⟩ := (right_exact f valid a).mp hr
    exact ⟨x,(left_exact f valid a x agree).mp ha⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a,_,yes,right⟩ := (projection f valid x).mpr hx
    exact ⟨a,yes,right⟩

theorem individually_satisfiable (f : CNF Nat) (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    (∃ a, evaluate (left f) a = true) ∧ (∃ a, evaluate (right f) a = true) := by
  classical
  let a : Assignment := fun v => if h : ∃ e ∈ entries f, e.1 = v then h.choose.2.1.2 else false
  have matchEntry (e : Entry) (he : e ∈ entries f) : a e.1 = e.2.1.2 := by
    let h : ∃ x ∈ entries f, x.1 = e.1 := ⟨e,he,rfl⟩
    have same := entry_ext h.choose_spec.1 he h.choose_spec.2
    simp only [a,dite_eq_left h,same]
  constructor
  · refine ⟨a,?_⟩
    change (run ((f.zipIdx.flatMap block).map clauseInstruction) a (true,false)).1 = true
    rw [left_groups,and_iff_right rfl]
    intro p hp
    have first := matchEntry _ (entry_present hp (by decide : 0 ≤ 2))
    change a (selector p.2 0) = (pickLiteral p.1 0).2 at first
    simp [hits,first]
  · exact ⟨fun _ => false,(right_exact f valid _).mpr ⟨fun _ => false,fun _ _ => rfl⟩⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.same_names
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.lengths
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.projection
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.join_iff
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.individually_satisfiable
