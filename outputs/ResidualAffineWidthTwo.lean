import ResidualAffineHorn
import BoundaryStates

/-! Recognize width-two presentations by checking the full unary and binary affine consequence system. -/
namespace CanonicalResidual.PhaseJoin.AffineWidthTwo

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)

def Narrow (F : Equations) : Prop := ∀ e ∈ F, e.vars.length ≤ 2

def Equivalent (F G : Equations) : Prop := ∀ a : Assignment, F.Holds a ↔ G.Holds a

def negate (e : Eqn) : Eqn := ⟨e.vars,!e.rhs⟩

def implies (p : Equations × Eqn) : Bool := !XORSAT.solve (negate p.2 :: p.1)

theorem negate_exact (e : Eqn) (a : Assignment) : (negate e).Holds a ↔ ¬ e.Holds a := by
  unfold negate AffineEquation.Holds
  dsimp only
  generalize (e.vars.map a).sum = s
  cases s <;> cases e.rhs <;> decide

theorem implies_exact (F : Equations) (e : Eqn) : implies (F,e) = true ↔ ∀ a, F.Holds a → e.Holds a := by
  have complement : implies (F,e) = true ↔ ¬ XORSAT.Satisfiable (negate e :: F) := by
    simp [implies,Bool.eq_false_iff,XORSAT.solve_eq_true_iff]
  rw [complement]
  simp only [XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_cons,negate_exact,not_exists]
  exact ⟨fun h a model => Classical.byContradiction (fun bad => h a ⟨bad,model⟩),
    fun h a bad => bad.1 (h a bad.2)⟩

def supports (ns : List Nat) : List (List Nat) :=
  [] :: (ns.map (fun v => [v]) ++ ns.flatMap fun v => ns.map fun w => [v,w])

def alternatives (vs : List Nat) : Equations := [⟨vs,false⟩,⟨vs,true⟩]

def candidates (F : Equations) : Equations := (supports (XORSAT.labels F)).flatMap alternatives

def consequences (F : Equations) : Equations := (candidates F).filter fun e => implies (F,e)

def replace (F : Equations) : Option Equations :=
  let G := consequences F
  if F.all (fun e => implies (G,e)) then some G else none

private theorem in_candidates {F : Equations} {vs : List Nat} (present : vs ∈ supports (XORSAT.labels F))
    (b : Bool) : (AffineEquation.mk vs b) ∈ candidates F := by
  apply List.mem_flatMap.mpr
  refine ⟨vs,present,?_⟩
  cases b <;> simp [alternatives]

private theorem support_nil (ns : List Nat) : [] ∈ supports ns := List.mem_cons_self

private theorem support_one {ns : List Nat} {v : Nat} (seen : v ∈ ns) : [v] ∈ supports ns :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem seen))

private theorem support_pair {ns : List Nat} {v w : Nat} (left : v ∈ ns) (right : w ∈ ns) : [v,w] ∈ supports ns :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,left,List.mem_map_of_mem right⟩))

private theorem width_support {ns : List Nat} {vs : List Nat} (seen : vs ∈ supports ns) : vs.length ≤ 2 := by
  rcases List.mem_cons.mp seen with rfl | rest
  · decide
  rcases List.mem_append.mp rest with one | pair
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp one
    exact Nat.le_succ _
  · obtain ⟨_,_,atPair⟩ := List.mem_flatMap.mp pair
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp atPair
    exact le_rfl

theorem consequences_narrow (F : Equations) : Narrow (consequences F) := by
  intro e present
  obtain ⟨inCandidates,_⟩ := List.mem_filter.mp present
  obtain ⟨vs,hvs,h⟩ := List.mem_flatMap.mp inCandidates
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact width_support hvs

theorem consequences_sound {F : Equations} {a : Assignment} (h : F.Holds a) : (consequences F).Holds a := by
  intro e seen
  exact (implies_exact F e).mp (List.mem_filter.mp seen).2 a h

private theorem consequence {F : Equations} {a : Assignment} (model : (consequences F).Holds a)
    {e : Eqn} (candidate : e ∈ candidates F) (verified : ∀ b, F.Holds b → e.Holds b) : e.Holds a :=
  model e (List.mem_filter.mpr ⟨candidate,(implies_exact F e).mpr verified⟩)

theorem replace_spec (F G : Equations) : replace F = some G ↔ G = consequences F ∧ Equivalent F G := by
  constructor
  · unfold replace
    dsimp only
    split
    · rename_i ok
      intro found
      have eq := Option.some.inj found
      subst G
      refine ⟨rfl,fun a => ⟨consequences_sound,?_⟩⟩
      exact fun h e he => (implies_exact _ _).mp (List.all_eq_true.mp ok e he) a h
    · intro impossible
      cases impossible
  · rintro ⟨rfl,equivalent⟩
    have check : F.all (fun e => implies (consequences F,e)) = true := by
      apply List.all_eq_true.mpr
      exact fun e he => (implies_exact _ _).mpr (fun a h => (equivalent a).mpr h e he)
    simp [replace,check]

theorem mix3 {F : Equations} {a b c : Assignment} (ha : F.Holds a) (hb : F.Holds b) (hc : F.Holds c) :
    F.Holds (fun v => a v + b v + c v) := by
  intro e he
  have va := ha e he
  have vb := hb e he
  have vc := hc e he
  unfold AffineEquation.Holds at va vb vc ⊢
  rw [List.sum_map_add,List.sum_map_add,va,vb,vc]
  cases e.rhs <;> decide

private theorem nonempty_of_consequences {F : Equations} {a : Assignment} (h : (consequences F).Holds a) :
    XORSAT.Satisfiable F := by
  by_contra empty
  have impossible : (AffineEquation.mk [] true).Holds a := consequence h (in_candidates (support_nil _) true)
    (fun b hb => (empty ⟨b,hb⟩).elim)
  simp [AffineEquation.Holds,Bool.zero_eq_false] at impossible

private theorem bit_other {x y : Bool} (different : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private theorem single_extension {F : Equations} {a : Assignment} (h : (consequences F).Holds a)
    {v : Nat} (seen : v ∈ XORSAT.labels F) : ∃ b, F.Holds b ∧ b v = a v := by
  by_contra miss
  have different (b : Assignment) (hb : F.Holds b) : b v = !(a v) :=
    bit_other (fun he => miss ⟨b,hb,he⟩)
  have bad : (AffineEquation.mk [v] (!(a v))).Holds a := consequence h
    (in_candidates (support_one seen) _) (fun b hb => by simpa [AffineEquation.Holds] using different b hb)
  cases a v <;> simp_all [AffineEquation.Holds]

private theorem pair_extension {F : Equations} {a : Assignment} (h : (consequences F).Holds a)
    {u v : Nat} (hu : u ∈ XORSAT.labels F) (hv : v ∈ XORSAT.labels F) :
    ∃ b, F.Holds b ∧ b u = a u ∧ b v = a v := by
  by_contra miss
  obtain ⟨l,hl,lu⟩ := single_extension h hu
  obtain ⟨r,hr,rv⟩ := single_extension h hv
  have lv := bit_other (fun eq => miss ⟨l,hl,lu,eq⟩)
  have ru := bit_other (fun eq => miss ⟨r,hr,eq,rv⟩)
  have law (b : Assignment) (hb : F.Holds b) : b u + b v = !(a u + a v) := by
    by_cases atU : b u = a u
    · have atV := bit_other (fun eq => miss ⟨b,hb,atU,eq⟩)
      rw [atU,atV]
      cases a u <;> cases a v <;> decide
    · by_cases atV : b v = a v
      · rw [bit_other atU,atV]
        cases a u <;> cases a v <;> decide
      · exfalso
        apply miss
        refine ⟨fun w => b w + l w + r w,mix3 hb hl hr,?_,?_⟩
        · change b u + l u + r u = a u
          rw [bit_other atU,lu,ru]
          cases a u <;> decide
        · change b v + l v + r v = a v
          rw [bit_other atV,lv,rv]
          cases a v <;> decide
  have bad : (AffineEquation.mk [u,v] (!(a u + a v))).Holds a := consequence h
    (in_candidates (support_pair hu hv) _) (fun b hb => by simpa [AffineEquation.Holds] using law b hb)
  change a u + (a v + 0) = !(a u + a v) at bad
  rw [add_zero] at bad
  generalize a u + a v = x at bad
  cases x <;> contradiction

theorem reconstruct_of_majority {F : Equations} (closed : BoundaryStates.MajorityClosed F.Holds) :
    Equivalent F (consequences F) := by
  intro a
  refine ⟨consequences_sound,fun h => ?_⟩
  let bindings := (XORSAT.labels F).map fun v => (v,a v)
  have hit (p : BoundaryStates.Binding Nat) (hp : p ∈ bindings) : p.1 ∈ XORSAT.labels F ∧ p.2 = a p.1 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact ⟨hv,rfl⟩
  have test : BoundaryStates.PairTests F.Holds bindings := by
    intro check len included
    rcases check with _ | ⟨p,_ | ⟨q,_ | ⟨r,rest⟩⟩⟩
    · obtain ⟨b,hb⟩ := nonempty_of_consequences h
      exact ⟨b,hb,by simp [BoundaryStates.Fits]⟩
    · obtain ⟨inside,val⟩ := hit p (included p List.mem_cons_self)
      obtain ⟨b,hb,eq⟩ := single_extension h inside
      exact ⟨b,hb,by simpa [BoundaryStates.Fits,val] using eq⟩
    · obtain ⟨first,pval⟩ := hit p (included p List.mem_cons_self)
      obtain ⟨second,qval⟩ := hit q (included q (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨b,hb,ep,eq⟩ := pair_extension h first second
      exact ⟨b,hb,by simp [BoundaryStates.Fits,pval,qval,ep,eq]⟩
    · simp at len
  obtain ⟨b,hb,agrees⟩ := BoundaryStates.extendFromPairTests F.Holds closed bindings test
  intro e he
  unfold AffineEquation.Holds at ⊢
  rw [List.map_congr_left (g := b) (fun v hv =>
    (agrees (v,a v) (List.mem_map_of_mem (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))).symm)]
  exact hb e he

end CanonicalResidual.PhaseJoin.AffineWidthTwo

#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.replace_spec
#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.reconstruct_of_majority
