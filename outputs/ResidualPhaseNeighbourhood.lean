import ResidualPhaseRectangleNative

/-! Share explicit phase pairs with the same right neighbourhood. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood

open Cslib.Logic.PL
open Rectangle (Cut Pair)

abbrev Group := List (CNF Nat) × List (CNF Nat)
abbrev Split := Pair × List Group

def neighbours (ps : List Pair) (l : CNF Nat) : List (CNF Nat) :=
  (Rectangle.rights ps).filter fun r => ps.contains (l,r)

def states (ps : List Pair) : List (List (CNF Nat)) :=
  ((Rectangle.lefts ps).map (neighbours ps)).dedup

def members (ps : List Pair) (s : List (CNF Nat)) : List (CNF Nat) :=
  (Rectangle.lefts ps).filter fun l => neighbours ps l == s

theorem mem_neighbours {ps : List Pair} {l r : CNF Nat} :
    r ∈ neighbours ps l ↔ (l,r) ∈ ps := by
  simp only [neighbours,List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨Rectangle.mem_rights.mpr ⟨(l,r),h,rfl⟩,h⟩⟩

theorem neighbours_eq_iff {ps : List Pair} {l l' : CNF Nat} :
    neighbours ps l = neighbours ps l' ↔ ∀ r, ((l,r) ∈ ps ↔ (l',r) ∈ ps) := by
  constructor
  · intro same r
    rw [← mem_neighbours,← mem_neighbours,same]
  · intro same
    apply List.filter_congr
    intro r _
    exact Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same r)

theorem mem_states {ps : List Pair} {s : List (CNF Nat)} :
    s ∈ states ps ↔ ∃ l ∈ Rectangle.lefts ps, neighbours ps l = s := by
  simp only [states,List.mem_dedup,List.mem_map]

theorem mem_members {ps : List Pair} {l : CNF Nat} {s : List (CNF Nat)} :
    l ∈ members ps s ↔ l ∈ Rectangle.lefts ps ∧ neighbours ps l = s := by
  simp only [members,List.mem_filter,beq_iff_eq]

theorem pair_exact {ps : List Pair} {l r : CNF Nat} :
    (l,r) ∈ ps ↔ ∃ s ∈ states ps, l ∈ members ps s ∧ r ∈ s := by
  constructor
  · intro h
    have hl := Rectangle.mem_lefts.mpr ⟨(l,r),h,rfl⟩
    exact ⟨neighbours ps l,mem_states.mpr ⟨l,hl,rfl⟩,
      mem_members.mpr ⟨hl,rfl⟩,mem_neighbours.mpr h⟩
  · rintro ⟨s,_,hl,hr⟩
    exact mem_neighbours.mp ((mem_members.mp hl).2.symm ▸ hr)

theorem member_state_unique {ps : List Pair} {l : CNF Nat} {s t : List (CNF Nat)}
    (hs : l ∈ members ps s) (ht : l ∈ members ps t) : s = t :=
  (mem_members.mp hs).2.symm.trans (mem_members.mp ht).2

theorem state_nonempty {ps : List Pair} {s : List (CNF Nat)} (hs : s ∈ states ps) :
    ∃ r, r ∈ s := by
  obtain ⟨l,hl,rfl⟩ := mem_states.mp hs
  obtain ⟨⟨_,r⟩,hp,rfl⟩ := Rectangle.mem_lefts.mp hl
  exact ⟨r,mem_neighbours.mpr hp⟩

theorem states_le_pairs (ps : List Pair) : (states ps).length ≤ ps.length := by
  have first : (states ps).length ≤ (Rectangle.lefts ps).length := by
    simpa only [states,List.length_map] using
      (List.dedup_sublist ((Rectangle.lefts ps).map (neighbours ps))).length_le
  have second : (Rectangle.lefts ps).length ≤ ps.length := by
    simpa only [Rectangle.lefts,List.length_map] using
      (List.dedup_sublist (ps.map Prod.fst)).length_le
  exact first.trans second

theorem deterministic_state_lower (ps : List Pair) {κ : Type*} [Fintype κ]
    (label : CNF Nat → κ)
    (sound : ∀ l ∈ Rectangle.lefts ps, ∀ l' ∈ Rectangle.lefts ps,
      label l = label l' → neighbours ps l = neighbours ps l') :
    (states ps).length ≤ Fintype.card κ := by
  classical
  have repr (i : Fin (states ps).length) :=
    mem_states.mp (List.get_mem (states ps) i)
  choose chooseLeft seen represented using repr
  have inj : Function.Injective (fun i => label (chooseLeft i)) := by
    intro i j eq
    apply (List.nodup_iff_injective_get.mp (List.nodup_dedup _))
    exact (represented i).symm.trans ((sound _ (seen i) _ (seen j) eq).trans (represented j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem equivalent_labels_exact (ps : List Pair) {κ : Type*}
    (label : CNF Nat → κ) (allowed : κ → CNF Nat → Prop)
    (exactPairs : ∀ l ∈ Rectangle.lefts ps, ∀ r, allowed (label l) r ↔ (l,r) ∈ ps)
    {l l' : CNF Nat} (hl : l ∈ Rectangle.lefts ps) (hl' : l' ∈ Rectangle.lefts ps)
    (same : label l = label l') : neighbours ps l = neighbours ps l' := by
  apply neighbours_eq_iff.mpr
  intro r
  rw [← exactPairs l hl r,← exactPairs l' hl' r,same]

def compile (p : Cut) : Split :=
  let ps := Rectangle.pairs p
  (Rectangle.slice p.2 p.1.1,(states ps).map fun s => (members ps s,s))

def evalGroup (g : Group) (a : Nat → Bool) : Bool :=
  g.1.any (·.eval a) && g.2.any (·.eval a)

def eval (s : Split) (a : Nat → Bool) : Bool :=
  (s.1.1.eval a && s.1.2.eval a) && s.2.any fun g => evalGroup g a

private theorem slice_eval (bs : List Nat) (f : CNF Nat) (a : Nat → Bool) :
    ((Rectangle.slice bs f).1.eval a && (Rectangle.slice bs f).2.eval a) = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  exact (PairProjection.eval_filter_split f (TwoTerminal.touches bs) a).symm

theorem eval_compile (p : Cut) (a : Nat → Bool) : eval (compile p) a = evalFactor p.1 a := by
  simp only [eval,compile,evalFactor,slice_eval]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_map,evalGroup,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,⟨l,hl,goodL⟩,⟨r,hr,goodR⟩⟩
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp (pair_exact.mpr ⟨s,hs,hl,hr⟩ : (l,r) ∈ Rectangle.pairs p)
    refine ⟨f,hf,?_⟩
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    exact (slice_eval p.2 f a).symm ▸ Bool.and_eq_true_iff.mpr ⟨left.symm ▸ goodL,right.symm ▸ goodR⟩
  · rintro ⟨f,hf,good⟩
    let q := Rectangle.slice p.2 f
    have inPairs : q ∈ Rectangle.pairs p := List.mem_map.mpr ⟨f,hf,rfl⟩
    obtain ⟨s,hs,hl,hr⟩ := pair_exact.mp inPairs
    have both := Bool.and_eq_true_iff.mp ((slice_eval p.2 f a).trans good)
    exact ⟨(members (Rectangle.pairs p) s,s),⟨s,hs,rfl⟩,⟨q.1,hl,both.1⟩,⟨q.2,hr,both.2⟩⟩

end CanonicalResidual.PhaseJoin.Neighbourhood

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.eval_compile
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.deterministic_state_lower
