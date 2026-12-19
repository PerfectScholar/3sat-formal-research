import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraphTrack

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph Proper Colourable Edge)
open Cofactor (Assignment)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4450

def Agrees (bs : Bank) (paint : Nat → Color) (a : Assignment) : Prop :=
  ∀ x ∈ railNames bs,paint (rail x true) = shade (a x)

def Models (bs : Bank) (a : Assignment) : Prop :=
  ∃ paint : Nat → Color,Proper (graph bs) paint ∧ Anchored paint ∧ Agrees bs paint a

private theorem rail_edge {bs : Bank} {x : Nat} (hx : x ∈ railNames bs) {e : Edge} (he : e ∈ rails x) :
    e ∈ edges bs :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,he⟩))

private theorem track_edge {bs : Bank} {t : Track} {r : Nat} (ht : (t,r) ∈ bs.zipIdx)
    {e : Edge} (he : e ∈ trackEdges r t) : e ∈ edges bs :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(t,r),ht,he⟩)

private theorem rail_other (b : Bool) (c : Color) (nz : c ≠ 0) (other : c ≠ shade b) :
    c = shade (!b) := by
  cases b <;> fin_cases c <;> simp_all [shade]

theorem ports_read {bs : Bank} {a : Assignment} {paint : Nat → Color}
    (good : Proper (graph bs) paint) (fixed : Anchored paint) (agrees : Agrees bs paint a)
    {t : Track} (ht : t ∈ bs) {s : Signal} (hs : s ∈ signals t) :
    paint (port s) = shade (read a s) := by
  obtain ⟨top,b⟩ := s
  cases top with
  | none =>
    cases b
    · exact fixed 1
    · exact fixed 2
  | some x =>
    have used : x ∈ railNames bs := variable_present ht hs rfl
    have sep := (proper_edges bs paint).mp good
    cases b
    · change paint (rail x false) = shade (!a x)
      have nz : paint (rail x false) ≠ 0 := by
        rw [← fixed 0]
        exact sep (rail x false,pole 0) (rail_edge used (by simp [rails]))
      apply rail_other (a x) _ nz
      rw [← agrees x used]
      exact (sep _ (rail_edge used (by simp [rails]) : (rail x true,rail x false) ∈ edges bs)).symm
    · exact agrees x used

private def makePaint (a : Assignment) (inner : Nat → Nat → Color) (v : Nat) : Color :=
  let k := Nat.unpair v
  match k.1 with
  | 0 => ⟨k.2 % 3,by omega⟩
  | 1 => shade (a (Nat.unpair k.2).1 == ((Nat.unpair k.2).2 == 1))
  | _ => inner (Nat.unpair k.2).1 (Nat.unpair k.2).2

private theorem make_fixed (a : Assignment) (inner : Nat → Nat → Color) :
    Anchored (makePaint a inner) := by
  intro c
  simp only [makePaint,pole,Nat.unpair_pair]
  exact Fin.ext (Nat.mod_eq_of_lt c.isLt)

private theorem make_rail (a : Assignment) (inner : Nat → Nat → Color) (x : Nat) (b : Bool) :
    makePaint a inner (rail x b) = shade (a x == b) := by
  cases b <;> simp [makePaint,rail,Nat.unpair_pair]

private theorem make_node (a : Assignment) (inner : Nat → Nat → Color) (r i : Nat) :
    makePaint a inner (node r i) = inner r i := by simp [makePaint,node,Nat.unpair_pair]

private theorem make_port (a : Assignment) (inner : Nat → Nat → Color) (p : Signal) :
    makePaint a inner (port p) = shade (read a p) := by
  obtain ⟨name,sign⟩ := p
  cases name with
  | none => cases sign <;> simp [makePaint,port,pole,read,shade,Nat.unpair_pair]
  | some x => exact make_rail a inner x sign

theorem graph_pointwise (bs : Bank) (a : Assignment) :
    Models bs a ↔ Holds ([],bs) a := by
  constructor
  · rintro ⟨paint,proper,fixed,railsAgree⟩
    refine ⟨fun _ h => False.elim (List.not_mem_nil h),?_⟩
    intro t ht
    obtain ⟨r,hit⟩ := List.mem_iff_getElem?.mp ht
    have indexed : (t,r) ∈ bs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
    have semantic := track_edges_exact a paint t r fixed
      (fun s hs => ports_read proper fixed railsAgree ht hs)
    exact (track_colouring a t).mpr ⟨_,semantic.mp (fun e he => (proper_edges bs paint).mp proper e (track_edge indexed he))⟩
  · rintro ⟨_,paths⟩
    classical
    have family (r : Fin bs.length) : ∃ f : Nat → Color,PathFit a bs[r.val] f :=
      (track_colouring a bs[r.val]).mp (paths _ (List.getElem_mem r.isLt))
    choose color fit using family
    let inner (r i : Nat) : Color := if hr : r < bs.length then color ⟨r,hr⟩ i else 0
    let paint := makePaint a inner
    have fixed := make_fixed a inner
    have positive (x : Nat) : paint (rail x true) = shade (a x) := by
      simpa using make_rail a inner x true
    have negative (x : Nat) : paint (rail x false) = shade (!a x) := by
      simpa using make_rail a inner x false
    refine ⟨paint,(proper_edges bs paint).mpr ?_,fixed,fun x _ => positive x⟩
    intro e he
    simp only [edges,List.mem_append,List.mem_flatMap] at he
    rcases he with (base | ⟨x,_,wire⟩) | ⟨⟨t,r⟩,indexed,chain⟩
    · have zero : paint (pole 0) = 0 := fixed 0
      have one : paint (pole 1) = 1 := fixed 1
      have two : paint (pole 2) = 2 := fixed 2
      simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at base
      rcases base with rfl | rfl | rfl <;> simp only [zero,one,two] <;> decide
    · have zero : paint (pole 0) = 0 := fixed 0
      simp only [rails,List.mem_cons,List.not_mem_nil,or_false] at wire
      rcases wire with rfl | rfl | rfl
      · change paint (rail x true) ≠ paint (rail x false)
        rw [positive,negative,shades_distinct]
        cases a x <;> decide
      · change paint (rail x true) ≠ paint (pole 0)
        rw [positive,zero]
        exact shade_nonzero _
      · change paint (rail x false) ≠ paint (pole 0)
        rw [negative,zero]
        exact shade_nonzero _
    · have look : bs[r]? = some t := List.mem_zipIdx_iff_getElem?.mp indexed
      obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp look
      have pathFit : PathFit a bs[r] (fun i => paint (node r i)) := by
        change PathFit a bs[r] (fun i => makePaint a inner (node r i))
        simp only [make_node,inner,dite_eq_left hr]
        exact fit ⟨r,hr⟩
      exact ((track_edges_exact a paint bs[r] r fixed (fun s _ => make_port a inner s)).mpr pathFit) e chain

def readRails (paint : Nat → Color) : Assignment := fun x => paint (rail x true) == 1

theorem read_agrees {bs : Bank} {paint : Nat → Color}
    (proper : Proper (graph bs) paint) (fixed : Anchored paint) : Agrees bs paint (readRails paint) := by
  intro x hx
  have nz : paint (rail x true) ≠ 0 := by
    rw [← fixed 0]
    exact (proper_edges bs paint).mp proper (rail x true,pole 0) (rail_edge hx (by simp [rails]))
  unfold readRails
  generalize paint (rail x true) = c at nz ⊢
  fin_cases c <;> simp_all [shade]

private def recode (l m c : Color) : Color := if c = l then 0 else if c = m then 1 else 2

private theorem recode_injective (l m : Color) :
    l ≠ m → ∀ x y : Color,recode l m x = recode l m y → x = y := by
  have all : ∀ l m : Color,l ≠ m → ∀ x y : Color,recode l m x = recode l m y → x = y := by
    decide +kernel
  exact all l m

theorem graph_sat (bs : Bank) : Colourable (graph bs) 3 ↔ Satisfiable ([],bs) := by
  constructor
  · rintro ⟨colors,proper⟩
    have edge (e : Edge) (h : e ∈ triangle) : colors e.1 ≠ colors e.2 :=
      (proper_edges bs colors).mp proper e (List.mem_append_left _ (List.mem_append_left _ h))
    have diff01 : colors (pole 0) ≠ colors (pole 1) := edge (pole 0,pole 1) (by simp [triangle])
    have diff12 : colors (pole 1) ≠ colors (pole 2) := edge (pole 1,pole 2) (by simp [triangle])
    have diff20 : colors (pole 2) ≠ colors (pole 0) := edge (pole 2,pole 0) (by simp [triangle])
    let paint := recode (colors (pole 0)) (colors (pole 1)) ∘ colors
    have fit : Proper (graph bs) paint := fun x hx y hy near eq =>
      proper x hx y hy near (recode_injective _ _ diff01 _ _ eq)
    have anchored : Anchored paint := by
      intro c
      fin_cases c <;> simp [paint,recode,diff01.symm,diff12.symm,diff20]
    exact ⟨readRails paint,(graph_pointwise bs _).mp ⟨paint,fit,anchored,read_agrees fit anchored⟩⟩
  · rintro ⟨a,declared⟩
    obtain ⟨paint,fit,_,_⟩ := (graph_pointwise bs a).mpr declared
    exact ⟨paint,fit⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization
