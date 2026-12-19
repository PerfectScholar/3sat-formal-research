import ResidualColourNeighbourhoodBoundaryNAEEdgeQuotient

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
  (mix mix_iff)

set_option maxRecDepth 17000
set_option maxHeartbeats 1950000

def relative (r l : Lit) : Lit := (l.1,l.2 ^^ r.2)

def requirements (bank : Row) (ref : Lit) : Row := bank.filter (· != ref)

def sharedAnchor (b : Banks) : Option (Lit × Lit) :=
  b.1.findSome? (fun l => (b.2.find? (fun m => m.1 == l.1)).map (l,·))

theorem shared_anchor_spec {b : Banks} {r s : Lit} (read : sharedAnchor b = some (r,s)) :
    r ∈ b.1 ∧ s ∈ b.2 ∧ r.1 = s.1 := by
  obtain ⟨l,used,chosen⟩ := List.exists_of_findSome?_eq_some read
  obtain ⟨m,found,exactly⟩ := Option.map_eq_some_iff.mp chosen
  cases exactly
  have same : (s.1 == r.1) = true := List.find?_some (p := fun m : Lit => m.1 == r.1) found
  exact ⟨used,List.mem_of_find?_eq_some found,(beq_iff_eq.mp same).symm⟩

def smallBank (r : Row) : Bool := decide (r.length ≤ 1)

def agrees (a : Nat → Bool) (r l : Lit) : Prop := l.eval a = r.eval a

theorem coherent_from_member {bank : Row} {r : Lit} (used : r ∈ bank) (a : Nat → Bool) :
    Coherent a bank ↔ ∀ l ∈ requirements bank r, agrees a r l := by
  constructor
  · rintro ⟨b,same⟩ l inReq
    exact (same l (List.mem_filter.mp inReq).1).trans (same r used).symm
  · intro rest
    refine ⟨r.eval a,fun l live => ?_⟩
    by_cases same : l = r
    · simp [same]
    · exact rest l (List.mem_filter.mpr ⟨live,bne_iff_ne.mpr same⟩)

theorem coherent_small {a : Nat → Bool} {r : Row} (h : smallBank r = true) :
    Coherent a r := by
  have size : r.length ≤ 1 := of_decide_eq_true h
  rcases r with _ | ⟨l,_ | ⟨m,ms⟩⟩
  · exact ⟨false,by simp⟩
  · exact ⟨l.eval a,by simp⟩
  · simp at size

theorem coherent_congr {a b : Nat → Bool} {r : Row}
    (agreement : ∀ l ∈ r, a l.1 = b l.1) : Coherent a r ↔ Coherent b r := by
  unfold Coherent
  apply exists_congr
  intro bit
  apply forall₂_congr
  intro l found
  simp only [Literal.eval,agreement l found]

theorem block_congr {a b : Nat → Bool} {banks : Banks}
    (left : ∀ l ∈ banks.1, a l.1 = b l.1) (right : ∀ l ∈ banks.2, a l.1 = b l.1) :
    Block a banks ↔ Block b banks :=
  or_congr (coherent_congr left) (coherent_congr right)

private theorem relative_bits :
    ∀ s t x y : Bool, (y == (s ^^ t)) ≠ x ↔ (y == s) = (x == t) := by decide

private theorem anchor_bits :
    ∀ x y z : Bool, mix x y z = true ↔ y ≠ x ∨ z ≠ x := by decide

private theorem selector_bits : ∀ x y sign : Bool, (y == sign) ≠ x ↔ (y ^^ x) = sign := by decide

private theorem relative_agrees (a : Nat → Bool) (r l : Lit) :
    (relative r l).eval a ≠ a r.1 ↔ agrees a r l := by
  exact relative_bits l.2 r.2 (a r.1) (a l.1)

private theorem anchor_triple (a : Nat → Bool) (x : Nat) (l m : Lit) :
    Mix a [(x,true),l,m] ↔ l.eval a ≠ a x ∨ m.eval a ≠ a x := by
  rw [mix_triple]
  simpa [Literal.eval] using anchor_bits (a x) (l.eval a) (m.eval a)

def cross (a : Lit) (b : Lit) (left right : Row) : Formula :=
  left.flatMap (fun l => right.map (fun m => [(a.1,true),relative a l,relative b m]))

def selected (e : Edge) (ref : Lit) (side : Bool) (req : Row) : Formula :=
  req.map (fun l => [(ref.1,true),(e.1,side),relative ref l])

def useCross (left right : Row) : Bool := smallBank left || smallBank right

def emit (e : Edge) (b : Banks) (r s : Lit) : Formula :=
  let left := requirements b.1 r
  let right := requirements b.2 s
  if useCross left right then cross r s left right
  else selected e r true left ++ selected e s false right

private theorem cross_exact {r s : Lit} (same : r.1 = s.1) (left right : Row) (a : Nat → Bool) :
    (cross r s left right).evalNAE a = true ↔
      (∀ l ∈ left, agrees a r l) ∨ (∀ m ∈ right, agrees a s m) := by
  classical
  have every : (cross r s left right).evalNAE a = true ↔
      ∀ l ∈ left, ∀ m ∈ right, agrees a r l ∨ agrees a s m := by
    rw [cross,CNF.evalNAE_flatMap_eq_true_iff]
    apply forall₂_congr
    intro l _
    rw [models_iff,List.forall_mem_map]
    apply forall₂_congr
    intro m _
    rw [anchor_triple,relative_agrees,same,relative_agrees]
  rw [every]
  constructor
  · intro all
    by_cases pass : ∀ l ∈ left, agrees a r l
    · exact Or.inl pass
    · push Not at pass
      obtain ⟨l,used,miss⟩ := pass
      exact Or.inr (fun m found => (all l used m found).resolve_left miss)
  · intro one l used m found
    exact one.imp (fun yes => yes l used) (fun yes => yes m found)

private theorem selected_exact (e : Edge) (r : Lit) (side : Bool) (req : Row) (a : Nat → Bool) :
    (selected e r side req).evalNAE a = true ↔
      (a e.1 ^^ a r.1) = side ∨ (∀ l ∈ req, agrees a r l) := by
  classical
  rw [selected,models_iff,List.forall_mem_map]
  have pointwise (l : Lit) :
      Mix a [(r.1,true),(e.1,side),relative r l] ↔ (a e.1 ^^ a r.1) = side ∨ agrees a r l := by
    rw [anchor_triple,relative_agrees]
    exact or_congr (selector_bits ..) Iff.rfl
  simp_rw [pointwise]
  by_cases b : (a e.1 ^^ a r.1) = side <;> simp [b]

theorem emit_exact {e : Edge} {b : Banks} {r s : Lit} (hr : r ∈ b.1) (hs : s ∈ b.2)
    (same : r.1 = s.1) (a : Nat → Bool) :
    (emit e b r s).evalNAE a = true ↔
      if useCross (requirements b.1 r) (requirements b.2 s) then Block a b else
        ((a e.1 ^^ a r.1) = true ∨ Coherent a b.1) ∧
        ((a e.1 ^^ a r.1) = false ∨ Coherent a b.2) := by
  let l := requirements b.1 r
  let m := requirements b.2 s
  change CNF.evalNAE a (if useCross l m then cross r s l m
    else selected e r true l ++ selected e s false m) = true ↔
      if useCross l m then Block a b else
        ((a e.1 ^^ a r.1) = true ∨ Coherent a b.1) ∧
        ((a e.1 ^^ a r.1) = false ∨ Coherent a b.2)
  by_cases small : useCross l m = true
  · simp only [small,ite_true]
    exact (cross_exact same _ _ a).trans
      (or_congr (coherent_from_member hr a).symm (coherent_from_member hs a).symm)
  · rw [ite_eq_right small,ite_eq_right small,models_append,selected_exact,selected_exact]
    change ((a e.1 ^^ a r.1) = true ∨ (∀ x ∈ requirements b.1 r, agrees a r x)) ∧
      ((a e.1 ^^ a s.1) = false ∨ (∀ x ∈ requirements b.2 s, agrees a s x)) ↔ _
    rw [← coherent_from_member hr,← coherent_from_member hs,← same]

theorem emit_sound {e : Edge} {b : Banks} {r s : Lit} (hr : r ∈ b.1) (hs : s ∈ b.2)
    (same : r.1 = s.1) {a : Nat → Bool} (good : (emit e b r s).evalNAE a = true) : Block a b := by
  have truth := (emit_exact hr hs same a).mp good
  split at truth
  · exact truth
  · cases chosen : a e.1 ^^ a r.1
    · exact Or.inl (truth.1.resolve_left (by simp [chosen]))
    · exact Or.inr (truth.2.resolve_left (by simp [chosen]))

theorem emit_of_phase {e : Edge} {b : Banks} {r s : Lit} (hr : r ∈ b.1) (hs : s ∈ b.2)
    (same : r.1 = s.1) {a : Nat → Bool}
    (left : (a e.1 ^^ a r.1) = false → Coherent a b.1)
    (right : (a e.1 ^^ a r.1) = true → Coherent a b.2) :
    (emit e b r s).evalNAE a = true := by
  apply (emit_exact hr hs same a).mpr
  cases chosen : a e.1 ^^ a r.1
  · have valid := left chosen
    split
    · exact Or.inl valid
    · exact ⟨Or.inr valid,Or.inl rfl⟩
  · have valid := right chosen
    split
    · exact Or.inr valid
    · exact ⟨Or.inl rfl,Or.inr valid⟩

def recipe (e : Edge) (b : Banks) : Option Formula :=
  if smallBank b.1 || smallBank b.2 then some []
  else (sharedAnchor b).map (fun ab => emit e b ab.1 ab.2)

theorem recipe_spec {e : Edge} {b : Banks} {g : Formula} (read : recipe e b = some g) :
    (g = [] ∧ (∀ a, Block a b)) ∨
      (∃ r s, sharedAnchor b = some (r,s) ∧ g = emit e b r s) := by
  unfold recipe at read
  split at read
  next easy =>
    refine Or.inl ⟨(Option.some.inj read).symm,fun a => ?_⟩
    exact (Bool.or_eq_true_iff.mp easy).imp coherent_small coherent_small
  next _ =>
    obtain ⟨⟨r,s⟩,found,eq⟩ := Option.map_eq_some_iff.mp read
    exact Or.inr ⟨r,s,found,eq.symm⟩

theorem recipe_sound {e : Edge} {b : Banks} {g : Formula} (read : recipe e b = some g)
    {a : Nat → Bool} (good : g.evalNAE a = true) : Block a b := by
  rcases recipe_spec read with ⟨_,solved⟩ | ⟨r,s,found,rfl⟩
  · exact solved a
  · obtain ⟨hr,hs,same⟩ := shared_anchor_spec found
    exact emit_sound hr hs same good

private theorem requirements_length (r : Row) (ref : Lit) :
    (requirements r ref).length ≤ r.length :=
  List.filter_sublist.length_le

private theorem cross_length (r s : Lit) (left right : Row) :
    (cross r s left right).length = left.length * right.length := by
  induction left with
  | nil => simp [cross]
  | cons l ls ih =>
    change ((right.map (fun m => [(r.1,true),relative r l,relative s m])) ++
      cross r s ls right).length = (ls.length+1) * right.length
    simp only [List.length_append,List.length_map,ih,Nat.succ_mul]
    omega

theorem emit_length (e : Edge) (b : Banks) (r s : Lit) : (emit e b r s).length ≤ b.1.length + b.2.length := by
  let left := requirements b.1 r
  let right := requirements b.2 s
  have leftLe : left.length ≤ b.1.length := requirements_length _ _
  have rightLe : right.length ≤ b.2.length := requirements_length _ _
  change (if useCross left right then cross r s left right
    else selected e r true left ++ selected e s false right).length ≤ _
  split
  next small =>
    rw [cross_length]
    rcases Bool.or_eq_true_iff.mp small with l | r
    · have bound := Nat.mul_le_mul_right right.length (show left.length ≤ 1 from of_decide_eq_true l)
      omega
    · have bound := Nat.mul_le_mul_left left.length (show right.length ≤ 1 from of_decide_eq_true r)
      omega
  next _ => simpa [selected] using Nat.add_le_add leftLe rightLe

#print axioms shared_anchor_spec
#print axioms emit_exact
#print axioms recipe_sound
#print axioms emit_length

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

