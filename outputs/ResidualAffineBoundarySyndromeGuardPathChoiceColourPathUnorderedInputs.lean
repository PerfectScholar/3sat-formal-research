import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathRecoverClass

/-! Order-independent comparison and an exterior adjacency reader for the raw encoding. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color exterior forbid outside_data outside_used key_eq)
open ColourApexFold (Graph adjacent adjacent_iff)
open Cofactor (Assignment)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def Reordered (f g : CNF Nat) : Prop :=
  ∃ order : CNF Nat,f.Perm order ∧ List.Forall₂ List.Perm order g

def matchesRow (p : Clause Nat × Clause Nat) : Bool :=
  p.1.all p.2.contains && p.2.all p.1.contains

def covered (f g : CNF Nat) : Bool := f.all (fun c => g.any (fun d => matchesRow (c,d)))

def sameSupport (p : CNF Nat × CNF Nat) : Bool := covered p.1 p.2 && covered p.2 p.1

theorem matchesRow_exact (c d : Clause Nat) :
    matchesRow (c,d) = true ↔ c ⊆ d ∧ d ⊆ c := by
  simp only [matchesRow,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  rfl

private theorem covered_exact (f g : CNF Nat) :
    covered f g = true ↔ ∀ c ∈ f,∃ d ∈ g,c ⊆ d ∧ d ⊆ c := by
  simp [covered,List.all_eq_true,List.any_eq_true,matchesRow_exact]

theorem rows_exist {f g : CNF Nat} (order : Reordered f g)
    (P : Clause Nat → Prop) (eq : ∀ c d,c.Perm d → (P c ↔ P d)) :
    (∃ c ∈ f,P c) ↔ ∃ d ∈ g,P d := by
  obtain ⟨xs,perm,paired⟩ := order
  have through : (∃ c ∈ f,P c) ↔ ∃ c ∈ xs,P c :=
    exists_congr (fun c => and_congr (perm.mem_iff) Iff.rfl)
  apply through.trans
  clear through perm f
  induction paired with
  | nil => simp
  | cons same _ ih =>
    simp only [List.mem_cons,exists_eq_or_imp]
    exact (eq _ _ same).or ih

private theorem row_transport {f g : CNF Nat} (order : Reordered f g) :
    (∀ c ∈ f,∃ d ∈ g,c.Perm d) ∧ (∀ d ∈ g,∃ c ∈ f,c.Perm d) := by
  constructor
  · intro c hc
    have works (x y : Clause Nat) (p : x.Perm y) : (c.Perm x ↔ c.Perm y) :=
      ⟨fun one => one.trans p,fun two => two.trans p.symm⟩
    exact (rows_exist order (List.Perm c) works).mp ⟨c,hc,List.Perm.refl _⟩
  · intro d hd
    have works (x y : Clause Nat) (p : x.Perm y) : (x.Perm d ↔ y.Perm d) :=
      ⟨fun one => p.symm.trans one,fun two => p.trans two⟩
    exact (rows_exist order (fun c => c.Perm d) works).mpr ⟨d,hd,List.Perm.refl _⟩

theorem reordered_matches {f g : CNF Nat} (order : Reordered f g) : sameSupport (f,g) = true := by
  obtain ⟨fwd,back⟩ := row_transport order
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(covered_exact f g).mpr ?_,(covered_exact g f).mpr ?_⟩
  · intro c hc
    obtain ⟨d,hd,h⟩ := fwd c hc
    exact ⟨d,hd,h.subset,h.symm.subset⟩
  · intro d hd
    obtain ⟨c,hc,h⟩ := back d hd
    exact ⟨c,hc,h.symm.subset,h.subset⟩

theorem matches_swap (f g : CNF Nat) : sameSupport (f,g) = sameSupport (g,f) :=
  Bool.and_comm _ _

theorem matches_eval {f g : CNF Nat} (same : sameSupport (f,g) = true) (a : Assignment) :
    f.eval a = g.eval a := by
  have eqRow (c d : Clause Nat) (sub : c ⊆ d) (back : d ⊆ c) :
      c.eval a = true ↔ d.eval a = true := by
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    exact exists_congr (fun l => and_congr ⟨fun h => sub h,fun h => back h⟩ Iff.rfl)
  have incl := Bool.and_eq_true_iff.mp same
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes d hd
    obtain ⟨c,hc,p,q⟩ := (covered_exact g f).mp incl.2 d hd
    exact (eqRow c d q p).mp (yes c hc)
  · intro yes c hc
    obtain ⟨d,hd,p,q⟩ := (covered_exact f g).mp incl.1 c hc
    exact (eqRow c d p q).mpr (yes d hd)

theorem matches_sat {f g : CNF Nat} (same : sameSupport (f,g) = true) :
    f.Satisfiable ↔ g.Satisfiable := by
  exact exists_congr (fun a => by rw [matches_eval same a])

theorem reordered_binary_length {f g : CNF Nat} (order : Reordered f g) :
    (OneMiddle.binaryPart f).length = (OneMiddle.binaryPart g).length := by
  obtain ⟨xs,perm,paired⟩ := order
  have first : (OneMiddle.binaryPart f).length = (OneMiddle.binaryPart xs).length :=
    (perm.filter OneMiddle.narrow).length_eq
  refine first.trans ?_
  clear first perm f
  induction paired with
  | nil => rfl
  | @cons c d cs ds same _ ih =>
    have flag : OneMiddle.narrow c = OneMiddle.narrow d := by simp [OneMiddle.narrow,same.length_eq]
    unfold OneMiddle.binaryPart at ih
    simp only [OneMiddle.binaryPart,List.filter_cons,flag]
    cases OneMiddle.narrow d <;> simp_all

def vertices (f : CNF Nat) : List Nat := (f.flatten.map (fun l => l.1/3)).dedup

def zeroLit (v : Nat) : Literal Nat := (3*v,false)

def readsAdjacent (binary : CNF Nat) (u v : Nat) : Bool :=
  (u != v) && binary.any (fun c => c.contains (zeroLit u) && c.contains (zeroLit v))

theorem reordered_vertex {g : Graph} {f : CNF Nat} (order : Reordered f (raw g)) {v : Nat}
    (listed : v ∈ g.1) : v ∈ vertices f := by
  have retained : ∃ c ∈ raw g,lit v 0 ∈ c := by
    have rowSeen : row v ∈ rows g := List.mem_map_of_mem (List.mem_dedup.mpr listed)
    exact ⟨row v,List.mem_append_right _ rowSeen,List.mem_map_of_mem (List.mem_finRange (0 : Color))⟩
  obtain ⟨c,hc,hit⟩ := (rows_exist order (fun c => lit v 0 ∈ c) (fun _ _ h => h.mem_iff)).mpr retained
  apply List.mem_dedup.mpr
  apply List.mem_map.mpr
  refine ⟨lit v 0,List.mem_flatten.mpr ⟨c,hc,hit⟩,?_⟩
  change (3*v+0)/3 = v
  exact Nat.mul_div_cancel_left v (by decide)

private theorem two_lits (u v : Nat) (g : Graph) :
    (∃ c ∈ exterior g,zeroLit u ∈ c ∧ zeroLit v ∈ c) ↔
      ∃ e ∈ g.2,(u = e.1 ∨ u = e.2) ∧ (v = e.1 ∨ v = e.2) := by
  have side (x : Nat) (e : ColourApexFold.Edge) (c : Color) :
      zeroLit x ∈ forbid e c ↔ (x = e.1 ∨ x = e.2) ∧ c = 0 := by
    change (PairCompatibility.ObservedColour.key x 0,false) ∈ forbid e c ↔ _
    simp only [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq,and_true,key_eq]
    constructor
    · rintro (⟨h,shade⟩ | ⟨h,shade⟩)
      · exact ⟨Or.inl h,shade.symm⟩
      · exact ⟨Or.inr h,shade.symm⟩
    · rintro ⟨h,rfl⟩
      exact h.imp (fun h => ⟨h,rfl⟩) (fun h => ⟨h,rfl⟩)
  constructor
  · rintro ⟨r,hr,hu,hv⟩
    obtain ⟨e,he,c,rfl⟩ := outside_data hr
    exact ⟨e,he,((side u e c).mp hu).1,((side v e c).mp hv).1⟩
  · rintro ⟨e,he,hu,hv⟩
    exact ⟨forbid e 0,outside_used he 0,(side u e 0).mpr ⟨hu,rfl⟩,(side v e 0).mpr ⟨hv,rfl⟩⟩

theorem readsAdjacent_exact {g : Graph} {f : CNF Nat} (order : Reordered f (raw g))
    {u v : Nat} (different : u ≠ v) :
    readsAdjacent (OneMiddle.binaryPart f) u v = true ↔ adjacent g u v = true := by
  simp only [readsAdjacent,Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.contains_iff_mem]
  rw [and_iff_right different]
  have permRow (a b : Clause Nat) (p : a.Perm b) :
      (OneMiddle.narrow a = true ∧ zeroLit u ∈ a ∧ zeroLit v ∈ a) ↔
        (OneMiddle.narrow b = true ∧ zeroLit u ∈ b ∧ zeroLit v ∈ b) := by
    simp only [OneMiddle.narrow,p.length_eq,p.mem_iff]
  have eq := rows_exist order (fun c => OneMiddle.narrow c = true ∧ zeroLit u ∈ c ∧ zeroLit v ∈ c) permRow
  have supports (p : CNF Nat) :
      (∃ c ∈ OneMiddle.binaryPart p,zeroLit u ∈ c ∧ zeroLit v ∈ c) ↔
        ∃ c ∈ p,OneMiddle.narrow c = true ∧ zeroLit u ∈ c ∧ zeroLit v ∈ c := by
    simp only [OneMiddle.binaryPart,List.mem_filter,and_assoc]
  rw [supports,eq,← supports,(raw_parts g).1,two_lits,adjacent_iff]
  constructor
  · rintro ⟨⟨x,y⟩,he,(rfl | rfl),(rfl | rfl)⟩
    · exact (different rfl).elim
    · exact Or.inl he
    · exact Or.inr he
    · exact (different rfl).elim
  · rintro (he | he)
    · exact ⟨(u,v),he,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨(v,u),he,Or.inr rfl,Or.inl rfl⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered
