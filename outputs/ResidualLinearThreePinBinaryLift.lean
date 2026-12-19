import ResidualLinearTwoPinBinaryFrame

/-! A proper three-colouring of binary row supports gives an exact linear lift. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.ThreePin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support)

set_option maxHeartbeats 750000

abbrev Edge := Nat × (Literal Nat × Literal Nat)

def ends (e : Edge) : Finset Nat := {e.2.1.1,e.2.2.1}

def Proper (es : List Edge) : Prop :=
  (∀ e ∈ es, e.1 < 3 ∧ e.2.1.1 ≠ e.2.2.1) ∧
    ∀ e ∈ es, ∀ d ∈ es, e ≠ d →
      (ends e ∩ ends d).card ≤ 1 ∧ (e.1 = d.1 → Disjoint (ends e) (ends d))

def shift (v : Nat) := v + 3
def move (l : Literal Nat) : Literal Nat := (shift l.1,l.2)
def row (e : Edge) : Clause Nat := [(e.1,true),move e.2.1,move e.2.2]
def plain (es : List Edge) : CNF Nat := es.map (fun e => [e.2.1,e.2.2])
def lift (es : List Edge) : CNF Nat := es.map row

def pins : Clause Nat := [(0,false),(1,false),(2,false)]

private theorem shift_injective : Function.Injective shift := by
  intro x y eq
  exact Nat.add_right_cancel eq

private theorem support_row (e : Edge) : support (row e) = insert e.1 ((ends e).image shift) := by
  simp [row,move,ends,DistinctSupports.support]

private theorem guard_outside (e : Edge) (h : e.1 < 3) (s : Finset Nat) : e.1 ∉ s.image shift := by
  rintro member
  obtain ⟨v,_,same⟩ := Finset.mem_image.mp member
  unfold shift at same
  omega

theorem lift_linear {es : List Edge} (proper : Proper es) : HornPair.LinearThree (lift es) := by
  constructor
  · intro r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨small,different⟩ := proper.1 e he
    refine ⟨rfl,?_⟩
    rw [support_row,Finset.card_insert_of_notMem (guard_outside e small _),
      Finset.card_image_of_injective _ shift_injective]
    have num : (ends e).card = 2 := Finset.card_pair different
    omega
  · intro r hr s hs apart
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
    have eSmall := (proper.1 e he).1
    have dSmall := (proper.1 d hd).1
    have bound := proper.2 e he d hd (fun same => apart (congrArg row same))
    have overlap (v : Nat) (used : v ∈ support (row e) ∩ support (row d)) :
        (v = e.1 ∧ v = d.1) ∨ v ∈ ((ends e ∩ ends d).image shift) := by
      rw [support_row,support_row] at used
      obtain ⟨left,right⟩ := Finset.mem_inter.mp used
      rcases Finset.mem_insert.mp left with rfl | left
      · rcases Finset.mem_insert.mp right with eq | right
        · exact Or.inl ⟨rfl,eq⟩
        · exact (guard_outside e eSmall _ right).elim
      · rcases Finset.mem_insert.mp right with rfl | right
        · exact (guard_outside d dSmall _ left).elim
        · obtain ⟨u,hu,spot⟩ := Finset.mem_image.mp left
          obtain ⟨w,hw,same⟩ := Finset.mem_image.mp right
          have eq := shift_injective (spot.trans same.symm)
          exact Or.inr (Finset.mem_image.mpr ⟨u,Finset.mem_inter.mpr ⟨hu,eq.symm ▸ hw⟩,spot⟩)
    by_cases same : e.1 = d.1
    · have single : support (row e) ∩ support (row d) ⊆ ({e.1} : Finset Nat) := by
        intro v used
        rcases overlap v used with eq | bad
        · exact Finset.mem_singleton.mpr eq.1
        · obtain ⟨w,hw,_⟩ := Finset.mem_image.mp bad
          obtain ⟨left,right⟩ := Finset.mem_inter.mp hw
          exact (Finset.disjoint_left.mp (bound.2 same) left right).elim
      simpa using Finset.card_le_card single
    · have free : support (row e) ∩ support (row d) ⊆ (ends e ∩ ends d).image shift := by
        intro v used
        exact (overlap v used).resolve_left (fun h => same (h.1.symm.trans h.2))
      have le := Finset.card_le_card free
      rw [Finset.card_image_of_injective _ shift_injective] at le
      exact le.trans bound.1

private theorem mem_guard {v : Nat} (h : v < 3) : v ∈ ({0,1,2} : Finset Nat) := by
  have choices : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases choices with rfl | rfl | rfl <;> simp

theorem lift_cofactor_binary {es : List Edge} (proper : Proper es) :
    LocalBinary.Binary ((lift es).restrictList pins) := by
  intro r used
  obtain ⟨s,seen,eq⟩ := restrict_view used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp seen
  have exactNames : ((pins.map Prod.fst).toFinset : Finset Nat) = {0,1,2} := by simp [pins]
  rw [exactNames] at eq
  have size := support_length_of_residual (lift_linear proper) used
  have rowSize := (lift_linear proper).1 (row e) (List.mem_map_of_mem he)
  have inside : e.1 ∈ support (row e) := by rw [support_row]; exact Finset.mem_insert_self ..
  have nonempty : 0 < (support (row e) ∩ {0,1,2}).card :=
    Finset.card_pos.mpr ⟨e.1,Finset.mem_inter.mpr ⟨inside,mem_guard (proper.1 e he).1⟩⟩
  have balance := Finset.card_sdiff_add_card_inter (support (row e)) ({0,1,2} : Finset Nat)
  rw [← size,eq,without_support]
  omega

theorem lift_eval {es : List Edge} (bounded : ∀ e ∈ es,e.1 < 3) (a : Nat → Bool)
    (off : ∀ v < 3,a v = false) : (lift es).eval a = true ↔ (plain es).eval (fun v => a (shift v)) = true := by
  have eq (e : Edge) (he : e ∈ es) :
      (row e).eval a = Clause.eval (fun v => a (shift v)) [e.2.1,e.2.2] := by
    simp [row,move,Clause.eval_cons,Clause.eval_nil,Literal.eval,off e.1 (bounded e he)]
  constructor
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact (eq e he).symm ▸ (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem he)
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact (eq e he) ▸ (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem he)

theorem lift_cofactor_sat {es : List Edge} (bounded : ∀ e ∈ es,e.1 < 3) :
    ((lift es).restrictList pins).Satisfiable ↔ (plain es).Satisfiable := by
  have distinct : (pins.map Prod.fst).Nodup := by decide +kernel
  rw [CNF.satisfiable_restrictList_iff _ distinct]
  constructor
  · rintro ⟨a,fixed,yes⟩
    refine ⟨fun v => a (shift v),(lift_eval bounded a ?_).mp yes⟩
    intro v hv
    have cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    have listed : ((v,false) : Literal Nat) ∈ pins := by
      rcases cases with rfl | rfl | rfl <;> simp [pins]
    exact fixed (v,false) listed
  · rintro ⟨a,yes⟩
    let extend (v : Nat) := if v < 3 then false else a (v-3)
    have off (v : Nat) (hv : v < 3) : extend v = false := by simp [extend,hv]
    refine ⟨extend,?_,(lift_eval bounded extend off).mpr ?_⟩
    · intro l used
      simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl <;> rfl
    · have agree : (fun v => extend (shift v)) = a := by
        funext v
        simp [extend,shift]
      rwa [agree]

theorem lifted_check_exact {es : List Edge} (proper : Proper es) :
    check (lift es,pins) = true ↔ (plain es).Satisfiable := by
  rw [check_exact]
  have allKept : kept (lift es) pins = (lift es).restrictList pins :=
    List.filter_eq_self.mpr (fun r used => decide_eq_true (lift_cofactor_binary proper r used))
  rw [allKept]
  exact lift_cofactor_sat (fun e he => (proper.1 e he).1)

theorem lift_satisfiable (es : List Edge) : (lift es).Satisfiable := by
  refine ⟨fun _ => true,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(e.1,true),List.mem_cons_self,rfl⟩

theorem refutes_three_false {es : List Edge} (no : check (lift es,pins) = false)
    (a : Nat → Bool) (model : (lift es).eval a = true) : a 0 = true ∨ a 1 = true ∨ a 2 = true := by
  by_contra rejected
  push Not at rejected
  have h0 : a 0 = false := Bool.eq_false_iff.mpr rejected.1
  have h1 : a 1 = false := Bool.eq_false_iff.mpr rejected.2.1
  have h2 : a 2 = false := Bool.eq_false_iff.mpr rejected.2.2
  apply check_false_sound no
  refine (CNF.satisfiable_restrictList_iff _ (by decide +kernel : (pins.map Prod.fst).Nodup)).mpr
    ⟨a,?_,model⟩
  intro l used
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> assumption

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev E := encPair encNat (encPair L L)
abbrev encEdges := encList E

private theorem move_poly : ComputableInPolyTime move L L :=
  (binary_add' (fst encNat encBool) (const 3)).prod (snd encNat encBool)

private theorem row_poly : ComputableInPolyTime row E R := by
  let s := snd encNat (encPair L L)
  let head := (fst encNat (encPair L L)).prod (const (encOut := encBool) true)
  exact cons' head (cons' (move_poly.comp s.fst') (cons' (move_poly.comp s.snd') (const [])))

theorem lift_poly : ComputableInPolyTime lift encEdges C := map row_poly

theorem lifted_check_poly : ComputableInPolyTime (fun es => check (lift es,pins)) encEdges encBool :=
  check_poly.comp (lift_poly.prod (const pins))

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.ThreePin
