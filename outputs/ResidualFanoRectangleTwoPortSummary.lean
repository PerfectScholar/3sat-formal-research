import ResidualFanoRectangleComposeNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

abbrev Task := CNF Nat × List Nat
abbrev Entry := Clause Nat × Option Bool

def patterns : List Nat → List (Clause Nat)
  | [x,y] => [[(x,false),(y,false)],[(x,false),(y,true)],[(x,true),(y,false)],[(x,true),(y,true)]]
  | [x] => [[(x,false)],[(x,true)]]
  | _ => [[]]

def withPins (p : CNF Nat × Clause Nat) : CNF Nat := p.2.map (fun l => [l]) ++ p.1

def report (q : Task) : List Entry :=
  (patterns q.2).map (fun p => (p,Compose.localSolve (withPins (q.1,p))))

def block (pins : Clause Nat) : Clause Nat := pins.map Unate.flip

def finish (t : List Entry) : Option (CNF Nat) :=
  if t.all (fun e => e.2.isSome) then
    some ((t.filter (fun e => e.2 == some false)).map (fun e => block e.1))
  else none

def summary (q : Task) : Option (CNF Nat) :=
  if q.2.length ≤ 2 then finish (report q) else none

def Matches (a : Nat → Bool) (p : Clause Nat) : Prop := ∀ l ∈ p,a l.1 = l.2

def Admits (q : Task) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool,(∀ x ∈ q.2,w x = a x) ∧ q.1.eval w = true

theorem patterns_names {ns : List Nat} (short : ns.length ≤ 2) {p : Clause Nat}
    (seen : p ∈ patterns ns) : p.map Prod.fst = ns := by
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · simpa [patterns] using congrArg (List.map Prod.fst) (List.mem_singleton.mp seen)
  · simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> rfl
  · simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> rfl
  · simp at short

theorem patterns_observed {ns : List Nat} (short : ns.length ≤ 2) (a : Nat → Bool) :
    ns.map (fun x => (x,a x)) ∈ patterns ns := by
  rcases ns with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · simp [patterns]
  · cases hx : a x <;> simp [patterns,hx]
  · cases hx : a x <;> cases hy : a y <;> simp [patterns,hx,hy]
  · simp at short

theorem patterns_count (xs : List Nat) : (patterns xs).length ≤ 4 := by
  rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> simp [patterns]

theorem withPins_eval (f : CNF Nat) (p : Clause Nat) (a : Nat → Bool) :
    (withPins (f,p)).eval a = true ↔ Matches a p ∧ f.eval a = true := by
  simp only [withPins,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff a (p.map _),
    List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff,Matches]

theorem block_eval (p : Clause Nat) (a : Nat → Bool) :
    (block p).eval a = true ↔ ¬ Matches a p := by
  simp only [block,Clause.eval_eq_true_iff,List.mem_map,Matches]
  constructor
  · rintro ⟨l,⟨m,hm,rfl⟩,hit⟩ every
    have same := every m hm
    change a m.1 = !m.2 at hit
    rw [same] at hit
    obtain ⟨v,b⟩ := m
    cases b <;> simp at hit
  · intro nope
    push Not at nope
    obtain ⟨l,used,different⟩ := nope
    refine ⟨Unate.flip l,⟨l,used,rfl⟩,?_⟩
    change a l.1 = !l.2
    obtain ⟨v,b⟩ := l
    cases h : a v <;> cases b <;> simp_all

private theorem result_form {q : Task} {g : CNF Nat} (hit : summary q = some g) :
    q.2.length ≤ 2 ∧ (∀ p ∈ patterns q.2,(Compose.localSolve (withPins (q.1,p))).isSome = true) ∧
      g = (((report q).filter (fun e => e.2 == some false)).map (fun e => block e.1)) := by
  unfold summary at hit
  split at hit
  · rename_i small
    unfold finish at hit
    split at hit
    · rename_i complete
      refine ⟨small,fun p used => ?_,(Option.some.inj hit).symm⟩
      exact List.all_eq_true.mp complete _ (List.mem_map_of_mem used)
    · contradiction
  · contradiction

theorem summary_complete {q : Task} (short : q.2.length ≤ 2)
    (solved : ∀ p ∈ patterns q.2,(Compose.localSolve (withPins (q.1,p))).isSome = true) :
    ∃ s,summary q = some s := by
  have full : (report q).all (fun e => e.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro e used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    exact solved p hp
  exact ⟨((report q).filter (fun e => e.2 == some false)).map (fun e => block e.1),
    by simp [summary,short,finish,full]⟩

theorem summary_size {q : Task} {g : CNF Nat} (hit : summary q = some g) :
    g.length ≤ 4 ∧ LocalBinary.Binary g := by
  obtain ⟨short,_,eq⟩ := result_form hit
  rw [eq]
  constructor
  · rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simpa only [report,List.length_map] using patterns_count q.2)
  · intro r hr
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    have len := congrArg List.length (patterns_names short hp)
    simp only [List.length_map] at len
    simpa only [block,List.length_map] using len.le.trans short

theorem summary_exact {q : Task} {g : CNF Nat} (hit : summary q = some g) (a : Nat → Bool) :
    g.eval a = true ↔ Admits q a := by
  obtain ⟨short,done,eq⟩ := result_form hit
  rw [eq]
  constructor
  · intro model
    let p := q.2.map (fun v => (v,a v))
    have chosen : p ∈ patterns q.2 := patterns_observed short a
    have pinned : Matches a p := by
      intro l seen
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp seen
      rfl
    cases decision : Compose.localSolve (withPins (q.1,p)) with
    | none =>
      have possible := done p chosen
      simp [decision] at possible
    | some b =>
      cases b
      · have out : block p ∈ (((report q).filter (fun e => e.2 == some false)).map (fun e => block e.1)) :=
          List.mem_map.mpr ⟨(p,some false),List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨p,chosen,by simp [decision]⟩,rfl⟩,rfl⟩
        exact ((block_eval p a).mp ((CNF.eval_eq_true_iff ..).mp model _ out) pinned).elim
      · obtain ⟨w,modelW⟩ := (Compose.local_exact decision).mp rfl
        obtain ⟨agrees,localW⟩ := (withPins_eval q.1 p w).mp modelW
        exact ⟨w,fun x hx => agrees (x,a x) (List.mem_map_of_mem hx),localW⟩
  · rintro ⟨w,agrees,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨e,filtered,rfl⟩ := List.mem_map.mp used
    obtain ⟨found,refuted⟩ := List.mem_filter.mp filtered
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp found
    apply (block_eval p a).mpr
    intro all
    have pin : Matches w p := fun l seen =>
      (agrees _ ((patterns_names short hp) ▸ List.mem_map_of_mem (f := Prod.fst) seen)).trans (all l seen)
    have sat : (withPins (q.1,p)).Satisfiable := ⟨w,(withPins_eval q.1 p w).mpr ⟨pin,model⟩⟩
    exact Bool.false_ne_true ((Compose.local_exact (beq_iff_eq.mp refuted)).mpr sat)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort
