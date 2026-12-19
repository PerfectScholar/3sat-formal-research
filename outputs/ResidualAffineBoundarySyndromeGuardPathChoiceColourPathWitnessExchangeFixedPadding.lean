import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFixedSupport
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFixed

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed

open Cslib.Logic.PL Cslib.Complexity
open Realization.Recovery.Unordered (matchesRow_exact)

set_option maxHeartbeats 1550000
set_option maxRecDepth 5100

def original (x : Nat) : Nat := 3*x

def ports (x : Nat) : List Nat := [original x,original x+1,original x+2]

def blockTemplate : CNF Nat :=
  [[(0,true),(1,true),(2,false)],
    [(0,true),(1,false),(2,true)],
    [(0,false),(1,true),(2,true)],
    [(0,false),(1,false),(2,true)]]

def block (x : Nat) : CNF Nat := blockTemplate.relabel (fun v => original x+v)

def pad (f : CNF Nat) : CNF Nat :=
  let g := cleanSupports f
  g.relabel original ++ g.distinctVars.flatMap block

private theorem block_rows (x : Nat) : (block x).length = 4 := rfl

theorem pad_length (f : CNF Nat) :
    (pad f).length = (cleanSupports f).length + 4*(cleanSupports f).distinctVars.length := by
  simp [pad,CNF.relabel,List.length_flatMap,block_rows,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem block_scope {x : Nat} {c : Clause Nat} (used : c ∈ block x) :
    c.map Prod.fst = ports x := by
  change c ∈ [_,_,_,_] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> rfl

private theorem block_width {x : Nat} {c : Clause Nat} (used : c ∈ block x) : c.length = 3 := by
  have size := congrArg List.length (block_scope used)
  simpa [ports] using size

theorem pad_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) : ∀ c ∈ pad f,c.length ≤ 3 := by
  intro c used
  rcases List.mem_append.mp used with source | gadgets
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp source
    simpa using width d (cleanSupports_clauses f hd)
  · obtain ⟨_,_,hd⟩ := List.mem_flatMap.mp gadgets
    exact (block_width hd).le

private theorem block_under_quotient (a : Nat → Bool) (x : Nat) :
    (block x).eval (fun v => a (v / 3)) = true := by
  have left : original x / 3 = x := by unfold original; omega
  have mid : (original x+1) / 3 = x := by unfold original; omega
  have right : (original x+2) / 3 = x := by unfold original; omega
  cases h : a x <;>
    simp [block,blockTemplate,CNF.relabel,Clause.relabel,CNF.eval_cons,Clause.eval_cons,
      Literal.eval,left,mid,right,h]

theorem pad_exact (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  let g := cleanSupports f
  constructor
  · rintro ⟨a,yes⟩
    have base : (g.relabel original).Satisfiable := ⟨a,(CNF.eval_eq_true_iff ..).mpr
      (fun c used => (CNF.eval_eq_true_iff ..).mp yes c (List.mem_append_left _ used))⟩
    exact (cleanSupports_exact f).mp ((CNF.satisfiable_relabel (fun x y eq => by
      change 3*x = 3*y at eq; omega) g).mp base)
  · rintro model
    obtain ⟨a,yes⟩ := (cleanSupports_exact f).mpr model
    let b : Nat → Bool := fun v => a (v / 3)
    have same : b ∘ original = a := by
      funext x
      have div : original x / 3 = x := by unfold original; omega
      simp [b,div]
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c used
    rcases List.mem_append.mp used with source | gadgets
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp source
      rw [Clause.eval_relabel,same]
      exact (CNF.eval_eq_true_iff ..).mp yes d hd
    · obtain ⟨x,_,here⟩ := List.mem_flatMap.mp gadgets
      exact (CNF.eval_eq_true_iff ..).mp (block_under_quotient a x) c here

private def scope_from_segment {f : CNF Nat} {head tail : CNF Nat} {x v : Nat}
    (segment : f = head ++ block x ++ tail) (here : v ∈ ports x) :
    SurplusBlock f v := by
  have atBlock (j : Nat) (lt : j < 4) : f.getD (head.length+j) [] ∈ block x := by
    have haveRow : j < (block x).length := by rwa [block_rows]
    rw [segment,List.append_assoc,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_append_left haveRow,List.getElem?_eq_getElem haveRow,Option.getD_some]
    exact List.getElem_mem haveRow
  refine ⟨(List.range 4).map (fun j => head.length+j),ports x,?_ ,by simp [ports],?_,?_,?_⟩
  · exact List.nodup_range.map (fun a b eq => by omega)
  · intro i used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    have lt := List.mem_range.mp hj
    simp [segment,block_rows]
    omega
  · intro i used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    simpa only [block_scope (atBlock j (List.mem_range.mp hj))] using here
  · intro i used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    rw [block_scope (atBlock j (List.mem_range.mp hj))]

private theorem pad_has_block {f : CNF Nat} {x v : Nat} (var : x ∈ (cleanSupports f).vars)
    (here : v ∈ ports x) : Nonempty (SurplusBlock (pad f) v) := by
  let g := cleanSupports f
  obtain ⟨head,tail,split⟩ := List.append_of_mem (CNF.mem_distinctVars.mpr var)
  have segment : pad f =
      (g.relabel original ++ head.flatMap block) ++ block x ++ tail.flatMap block := by
    unfold pad
    change g.relabel original ++ g.distinctVars.flatMap block = _
    rw [split,List.flatMap_append]
    simp [List.append_assoc]
  exact ⟨scope_from_segment segment here⟩

theorem pad_surplus (f : CNF Nat) : SurplusCovered (pad f) := by
  intro v used
  obtain ⟨c,hc,b,literal⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with source | gadgets
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp source
    obtain ⟨l,hl,same⟩ := List.mem_map.mp literal
    have var : l.1 ∈ (cleanSupports f).vars := CNF.mem_vars.mpr ⟨d,hd,l.2,hl⟩
    have output : original l.1 = v := congrArg Prod.fst same
    exact pad_has_block var (by simp [ports,output])
  · obtain ⟨x,hx,atBlock⟩ := List.mem_flatMap.mp gadgets
    apply pad_has_block (CNF.mem_distinctVars.mp hx)
    rw [← block_scope atBlock]
    exact List.mem_map.mpr ⟨(v,b),literal,rfl⟩

theorem pad_fixed (f : CNF Nat) : reduceCNFFocused (pad f) = pad f :=
  covered_fixes_reducer (pad_surplus f)

private theorem relabel_unique {f : CNF Nat} (base : UniqueSupports f) {cast : Nat → Nat}
    (inj : Function.Injective cast) : UniqueSupports (f.relabel cast) := by
  have litInj : Function.Injective (Prod.map cast id : Literal Nat → Literal Nat) := by
    intro c d equal
    have names : cast c.1 = cast d.1 := congrArg (fun l : Literal Nat => l.1) equal
    have signs := congrArg (fun l : Literal Nat => l.2) equal
    change c.2 = d.2 at signs
    exact Prod.ext (inj names) signs
  have rowInj : Function.Injective (Clause.relabel cast) := List.map_injective_iff.mpr litInj
  refine ⟨base.1.map rowInj,?_⟩
  intro c hc d hd h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  apply congrArg (Clause.relabel cast)
  apply base.2 a ha b hb
  constructor
  · intro l hl
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (h.1 (List.mem_map_of_mem (f := Prod.map cast id) hl))
    exact (litInj eq) ▸ hr
  · intro l hl
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (h.2 (List.mem_map_of_mem (f := Prod.map cast id) hl))
    exact (litInj eq) ▸ hr

private theorem blockTemplate_unique : UniqueSupports blockTemplate := by
  refine ⟨by decide +kernel,?_⟩
  intro c hc d hd same
  simp only [blockTemplate,List.mem_cons,List.not_mem_nil,or_false] at hc hd
  rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;>
    (have matched := (matchesRow_exact ..).mpr same; revert matched; decide +kernel)

private theorem block_unique (x : Nat) : UniqueSupports (block x) :=
  relabel_unique blockTemplate_unique (fun _ _ equal => by omega)

private theorem same_block_id {x y : Nat} {c d : Clause Nat}
    (hc : c ∈ block x) (hd : d ∈ block y) (same : SameSupport c d) : x = y := by
  have h1 : original x ∈ c.map Prod.fst := by rw [block_scope hc]; simp [ports]
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp h1
  have h2 : original x ∈ d.map Prod.fst := List.mem_map.mpr ⟨l,same.1 hl,eq⟩
  rw [block_scope hd] at h2
  simp [ports,List.mem_cons,original] at h2
  omega

private theorem gadgets_unique {xs : List Nat} (unique : xs.Nodup) :
    UniqueSupports (xs.flatMap block) := by
  constructor
  · induction xs with
    | nil => simp
    | cons x rest ih =>
      obtain ⟨apart,nd⟩ := List.nodup_cons.mp unique
      apply List.nodup_append.mpr
      refine ⟨(block_unique x).1,ih nd,?_⟩
      intro c hc d hd eq
      subst d
      obtain ⟨y,hy,fromY⟩ := List.mem_flatMap.mp hd
      have same := same_block_id hc fromY ⟨fun _ h => h,fun _ h => h⟩
      exact apart (same ▸ hy)
  · intro c hc d hd same
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,_,j⟩ := List.mem_flatMap.mp hd
    have id := same_block_id h j same
    subst y
    exact (block_unique x).2 c h d j same

private theorem source_block_separate {g : CNF Nat} {c d : Clause Nat} {x : Nat}
    (originalRow : c ∈ g.relabel original) (gadgetRow : d ∈ block x) :
    ¬ SameSupport c d := by
  intro same
  have fresh : original x+1 ∈ d.map Prod.fst := by rw [block_scope gadgetRow]; simp [ports]
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp fresh
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp originalRow
  obtain ⟨p,_,encoded⟩ := List.mem_map.mp (same.2 hl)
  have bad : original p.1 = original x+1 := (congrArg Prod.fst encoded).trans eq
  unfold original at bad
  omega

theorem pad_unique (f : CNF Nat) : UniqueSupports (pad f) := by
  let g := cleanSupports f
  have source := relabel_unique (cleanSupports_unique f) (cast := original)
    (fun _ _ eq => by unfold original at eq; omega)
  have gadgets := gadgets_unique (CNF.nodup_distinctVars g)
  have apart (c d : Clause Nat) (hc : c ∈ g.relabel original) (hd : d ∈ g.distinctVars.flatMap block) :
      ¬ SameSupport c d := by
    obtain ⟨_,_,member⟩ := List.mem_flatMap.mp hd
    exact source_block_separate hc member
  constructor
  · refine List.nodup_append.mpr ⟨source.1,gadgets.1,?_⟩
    intro c hc d hd eq
    subst d
    exact apart c c hc hd ⟨fun _ h => h,fun _ h => h⟩
  · intro c hc d hd same
    rcases List.mem_append.mp hc with rawC | padC <;> rcases List.mem_append.mp hd with rawD | padD
    · exact source.2 c rawC d rawD same
    · exact (apart c d rawC padD same).elim
    · exact (apart d c rawD padC same.symm).elim
    · exact gadgets.2 c padC d padD same

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed
