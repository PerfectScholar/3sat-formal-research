import ResidualAffineBoundedOverlapNative
import ResidualAffineWidthTwoNative
import ResidualHornSharedProductFactoredTransversalTriangleCoverage

/-! Charge a denial using one remaining parent when that parent covers its
    intersections with all still pending denials. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.OverlapPeel

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Covered bad deny deny_exact mem_worlds nonempty_worlds rejected worlds weight
  weight_exact scopeOf eqnsScope cnfScope rejected_lt_worlds)

set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

abbrev Row := Clause Nat
abbrev State := CNF Nat × Nat
abbrev Charge := Equations → Row → CNF Nat → Option Nat

def entailsDenial (F : Equations) (r : Row) : Bool :=
  (deny r).all fun e => AffineWidthTwo.implies (F,e)

def overlapBoards (F : Equations) (c : Row) (rest : CNF Nat) : List Equations :=
  rest.map fun d => deny (c ++ d) ++ F

def coversAll (boards : List Equations) (p : Row) : Bool :=
  boards.all fun board => entailsDenial board p

def guards (F : Equations) (c p : Row) (rest : CNF Nat) : Bool :=
  coversAll (overlapBoards F c rest) p

def findParent (F : Equations) (c : Row) (rest : CNF Nat) : Option Row :=
  let boards := overlapBoards F c rest
  rest.find? (coversAll boards)

theorem find_parent_eq (F : Equations) (c : Row) (rest : CNF Nat) :
    findParent F c rest = rest.find? (fun p => guards F c p rest) := rfl

def Guards (F : Equations) (c p : Row) (rest : CNF Nat) : Prop :=
  ∀ d ∈ rest,∀ a : Assignment,F.Holds a → c.eval a = false → d.eval a = false → p.eval a = false

def charge (F : Equations) (c : Row) (rest : CNF Nat) : Option Nat :=
  if rest.isEmpty then some (weight 6 F c)
  else (findParent F c rest).map fun p =>
    weight 6 F c - weight 6 F (c ++ p)

def offerWith (pay : Charge) (F : Equations) (f : CNF Nat) (picked : Row × Nat) : Option State :=
  let rest := f.eraseIdx picked.2
  (pay F picked.1 rest).map (rest,·)

def chooseWith (pay : Charge) (F : Equations) (f : CNF Nat) : Option State :=
  f.zipIdx.findSome? (offerWith pay F f)

def tickWith (pay : Charge) (F : Equations) (s : Option State) : Option State :=
  s.bind fun p => if p.1.isEmpty then some p else
    (chooseWith pay F p.1).map fun q => (q.1,p.2+q.2)

def totalWith (pay : Charge) (q : Query) : Option Nat :=
  (q.2.foldl (fun s _ => tickWith pay q.1 s) (some (q.2,0))).bind fun p =>
    if p.1.isEmpty then some p.2 else none

abbrev offer := offerWith charge
abbrev choose := chooseWith charge
abbrev tick := tickWith charge
abbrev total := totalWith charge

def solve (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if AffineClauseVolume.fits q then (total q).map (fun n => decide (n < 64)) else none
  else some false

def solveCNF (f : CNF Nat) : Option Bool :=
  (solve ([],f)).orElse fun _ => Coverage.solveCNF f

theorem entails_denial_exact (F : Equations) (r : Row) :
    entailsDenial F r = true ↔ ∀ a : Assignment,F.Holds a → r.eval a = false := by
  rw [entailsDenial,List.all_eq_true]
  constructor
  · intro h a model
    exact (deny_exact ..).mp (fun e used => ((AffineWidthTwo.implies_exact F e).mp (h e used)) a model)
  · intro h e used
    exact (AffineWidthTwo.implies_exact F e).mpr (fun a model => ((deny_exact ..).mpr (h a model)) e used)

private theorem eval_append (a : Assignment) (c d : Row) :
    (c ++ d).eval a = (c.eval a || d.eval a) := by
  induction c with
  | nil => rfl
  | cons l c ih => simp only [List.cons_append,Clause.eval_cons,ih,Bool.or_assoc]

theorem guards_exact (F : Equations) (c p : Row) (rest : CNF Nat) :
    guards F c p rest = true ↔ Guards F c p rest := by
  have left (a : Assignment) (d : Row) :
      (deny (c ++ d) ++ F).Holds a ↔ (c.eval a = false ∧ d.eval a = false) ∧ F.Holds a := by
    have split : (deny (c ++ d) ++ F).Holds a ↔ (deny (c ++ d)).Holds a ∧ F.Holds a := by
      simp only [AffineSystem.Holds,List.forall_mem_append]
    rw [split,deny_exact,eval_append,Bool.or_eq_false_iff]
  simp only [Guards,guards,coversAll,overlapBoards,List.all_map,List.all_eq_true,Function.comp_def,
    entails_denial_exact,left]
  constructor
  · intro h d used a board left right
    exact h d used a ⟨⟨left,right⟩,board⟩
  · rintro h d used a ⟨⟨left,right⟩,board⟩
    exact h d used a board left right

private theorem any_failed {f : CNF Nat} {a : Assignment} (h : f.eval a = false) :
    ∃ d ∈ f,d.eval a = false := by
  by_contra absent
  have all := (CNF.eval_eq_true_iff ..).mpr fun d used => Bool.eq_true_of_not_eq_false (fun no =>
    absent ⟨d,used,no⟩)
  exact Bool.false_ne_true (h.symm.trans all)

theorem rejected_union (s : Finset Nat) (F : Equations) (c : Row) (rest : CNF Nat) :
    rejected s F (c::rest) = bad s F c ∪ rejected s F rest := by
  classical
  ext a
  simp only [rejected,bad,Finset.mem_union,Finset.mem_filter,CNF.eval_cons,Bool.and_eq_false_iff]
  tauto

theorem single_parent_intersection {s : Finset Nat} {F : Equations} {c p : Row} {rest : CNF Nat}
    (inside : p ∈ rest) (covers : Guards F c p rest) :
    bad s F (c ++ p) = bad s F c ∩ rejected s F rest := by
  classical
  ext a
  simp only [bad,rejected,Finset.mem_inter,Finset.mem_filter,eval_append,Bool.or_eq_false_iff]
  constructor
  · rintro ⟨board,left,right⟩
    have no : rest.eval (AffineClauseVolume.extend s a) = false := Bool.eq_false_of_not_eq_true fun good =>
      Bool.false_ne_true (right.symm.trans ((CNF.eval_eq_true_iff ..).mp good p inside))
    exact ⟨⟨board,left⟩,board,no⟩
  · rintro ⟨⟨board,left⟩,_,no⟩
    obtain ⟨d,used,right⟩ := any_failed no
    exact ⟨board,left,covers d used _ (mem_worlds.mp board) left right⟩

def Uses (s : Finset Nat) (f : CNF Nat) : Prop := ∀ r ∈ f,∀ l ∈ r,l.1 ∈ s
def Width (f : CNF Nat) : Prop := ∀ r ∈ f,r.length ≤ 3

def ExactCharge (scale : Nat) (pay : Charge) : Prop :=
  ∀ {s : Finset Nat} {F : Equations} {c : Row} {rest : CNF Nat} {w : Nat},
    Covered s F → Uses s (c::rest) → Width (c::rest) → pay F c rest = some w →
    w * (worlds s F).card + scale * (rejected s F rest).card =
      scale * (rejected s F (c::rest)).card

def BoundedCharge (cap : Nat) (pay : Charge) : Prop :=
  ∀ {F : Equations} {c : Row} {rest : CNF Nat} {w : Nat}, pay F c rest = some w → w ≤ cap

theorem charge_exact {s : Finset Nat} {F : Equations} {c : Row} {rest : CNF Nat} {w : Nat}
    (scope : Covered s F)
    (uses : Uses s (c::rest)) (width : Width (c::rest)) (hit : charge F c rest = some w) :
    w * (worlds s F).card + 64 * (rejected s F rest).card =
      64 * (rejected s F (c::rest)).card := by
  have single : weight 6 F c * (worlds s F).card = 64 * (bad s F c).card :=
    weight_exact s 6 F c scope (uses c List.mem_cons_self) ((width c List.mem_cons_self).trans (by decide))
  by_cases empty : rest.isEmpty = true
  · have eq := List.isEmpty_iff.mp empty
    subst rest
    have same : weight 6 F c = w := by simpa [charge] using hit
    rw [← same,rejected_union,single]
    have nil_ : rejected s F [] = ∅ := by
      classical
      ext a
      simp [rejected]
    rw [nil_,Finset.union_empty,Finset.card_empty]
    omega
  · have result : (rest.find? fun p => guards F c p rest).map (fun p =>
          weight 6 F c - weight 6 F (c ++ p)) = some w := by simpa [charge,empty,find_parent_eq] using hit
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp result
    have present := List.mem_of_find?_eq_some found
    have included := (guards_exact F c p rest).mp (List.find?_some (p := fun p => guards F c p rest) found)
    have bothUses : ∀ l ∈ c ++ p,l.1 ∈ s := by
      intro l seen
      exact (List.mem_append.mp seen).elim (uses c List.mem_cons_self l)
        (uses p (List.mem_cons_of_mem _ present) l)
    have bothWidth : (c ++ p).length ≤ 6 := by
      rw [List.length_append]
      exact Nat.add_le_add (width c List.mem_cons_self) (width p (List.mem_cons_of_mem _ present))
    have pair : weight 6 F (c++p) * (worlds s F).card = 64 * (bad s F (c++p)).card :=
      weight_exact s 6 F (c ++ p) scope bothUses bothWidth
    rw [single_parent_intersection present included] at pair
    classical
    have le : (bad s F c ∩ rejected s F rest).card ≤ (bad s F c).card :=
      Finset.card_le_card (Finset.inter_subset_left)
    have cards := Finset.card_union_add_card_inter (bad s F c) (rejected s F rest)
    rw [Nat.sub_mul,single,pair,rejected_union]
    omega

private theorem erase_perm {A : Type} {xs : List A} {i : Nat} {x : A} (found : xs[i]? = some x) :
    (x::xs.eraseIdx i).Perm xs := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.eraseIdx_eq_take_drop_succ,← eq]
  exact (List.perm_middle (a := xs[i])).symm.trans
    (.of_eq (by rw [List.getElem_cons_drop hi,List.take_append_drop]))

theorem choose_with_hit {pay : Charge} {F : Equations} {f : CNF Nat} {p : State}
    (hit : chooseWith pay F f = some p) :
    ∃ c i, f[i]? = some c ∧ f.eraseIdx i = p.1 ∧ pay F c p.1 = some p.2 := by
  obtain ⟨⟨c,i⟩,used,offered⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨w,paid,rfl⟩ := Option.map_eq_some_iff.mp offered
  exact ⟨c,i,List.mk_mem_zipIdx_iff_getElem?.mp used,rfl,paid⟩

theorem choose_hit {F : Equations} {f : CNF Nat} {p : State} (hit : choose F f = some p) :
    ∃ c i, f[i]? = some c ∧ f.eraseIdx i = p.1 ∧ charge F c p.1 = some p.2 :=
  choose_with_hit hit

theorem choose_with_sublist {pay : Charge} {F : Equations} {f : CNF Nat} {p : State}
    (hit : chooseWith pay F f = some p) :
    p.1.Sublist f ∧ p.1.length+1 = f.length := by
  obtain ⟨c,i,seen,rest,_⟩ := choose_with_hit hit
  rw [← rest]
  exact ⟨List.eraseIdx_sublist _ _,(erase_perm seen).length_eq⟩

theorem choose_sublist {F : Equations} {f : CNF Nat} {p : State} (hit : choose F f = some p) :
    p.1.Sublist f ∧ p.1.length+1 = f.length :=
  choose_with_sublist hit

private theorem perm_rejected {s : Finset Nat} {F : Equations} {f g : CNF Nat} (perm : f.Perm g) :
    rejected s F f = rejected s F g := by
  classical
  have same (a : Assignment) : f.eval a = g.eval a := by
    apply Bool.eq_iff_iff.mpr
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [perm.mem_iff]
  ext a
  simp only [rejected,Finset.mem_filter,same]

theorem choose_with_exact {pay : Charge} {scale : Nat} (law : ExactCharge scale pay)
    {s : Finset Nat} {F : Equations} {f : CNF Nat} {p : State}
    (scope : Covered s F) (uses : Uses s f) (width : Width f)
    (hit : chooseWith pay F f = some p) :
    p.2 * (worlds s F).card + scale * (rejected s F p.1).card = scale * (rejected s F f).card := by
  obtain ⟨c,i,seen,rest,paid⟩ := choose_with_hit hit
  have perm : (c::p.1).Perm f := rest ▸ erase_perm seen
  have update := law scope (fun r h => uses r (perm.mem_iff.mp h))
    (fun r h => width r (perm.mem_iff.mp h)) paid
  rwa [perm_rejected perm] at update

theorem choose_exact {s : Finset Nat} {F : Equations} {f : CNF Nat} {p : State}
    (scope : Covered s F) (uses : Uses s f) (width : Width f)
    (hit : choose F f = some p) :
    p.2 * (worlds s F).card + 64 * (rejected s F p.1).card = 64 * (rejected s F f).card :=
  choose_with_exact (scale := 64) charge_exact scope uses width hit

theorem weight_le (F : Equations) (c : Row) (k : Nat) : weight k F c ≤ 2^k := by
  induction k generalizing F c with
  | zero => by_cases h : XORSAT.solve F = true <;> simp [weight,h]
  | succ k ih =>
    cases c with
    | nil => by_cases h : XORSAT.solve F = true <;> simp [weight,h]
    | cons l rest =>
      have prev := ih (AffineClauseLearning.pin (AffineClauseVolume.opposite l)::F) rest
      rw [pow_succ]
      simp only [weight]
      split <;> omega

theorem charge_weight_le : BoundedCharge 64 charge := by
  intro F c rest w paid
  have atMost : weight 6 F c ≤ 64 := weight_le F c 6
  by_cases empty : rest.isEmpty = true
  · have same : weight 6 F c = w := by simpa [charge,empty] using paid
    rwa [same] at atMost
  · have found : (rest.find? fun r => guards F c r rest).map (fun r =>
        weight 6 F c - weight 6 F (c ++ r)) = some w := by simpa [charge,empty,find_parent_eq] using paid
    obtain ⟨r,_,same⟩ := Option.map_eq_some_iff.mp found
    exact same ▸ (Nat.sub_le .. |>.trans atMost)

theorem choose_weight_le {F : Equations} {f : CNF Nat} {p : State} (hit : choose F f = some p) : p.2 ≤ 64 := by
  obtain ⟨_,_,_,_,paid⟩ := choose_hit hit
  exact charge_weight_le paid

private theorem fold_exact {pay : Charge} {scale : Nat} (law : ExactCharge scale pay)
    {s : Finset Nat} {F : Equations} {f : CNF Nat} {v : Nat}
    {p : State} (scope : Covered s F) (uses : Uses s f) (width : Width f)
    (steps : CNF Nat) (hit : steps.foldl (fun st _ => tickWith pay F st) (some (f,v)) = some p) :
    p.2 * (worlds s F).card + scale * (rejected s F p.1).card =
      v * (worlds s F).card + scale * (rejected s F f).card := by
  have dead (rows : CNF Nat) : rows.foldl (fun st _ => tickWith pay F st) none = none := by
    induction rows with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction steps generalizing f v with
  | nil =>
    obtain rfl : (f,v) = p := Option.some.inj hit
    rfl
  | cons _ rest ih =>
    rw [List.foldl_cons] at hit
    by_cases nil_ : f = []
    · exact ih uses width (by simpa [tickWith,nil_] using hit)
    · cases chosen : chooseWith pay F f with
      | none =>
        have failed : tickWith pay F (some (f,v)) = none := by simp [tickWith,nil_,chosen]
        rw [failed,dead rest] at hit
        contradiction
      | some q =>
        have retained := (choose_with_sublist chosen).1
        have next := ih (v := v+q.2) (fun r h => uses r (retained.subset h)) (fun r h => width r (retained.subset h))
          (by simpa [tickWith,nil_,chosen] using hit)
        have correction := choose_with_exact law scope uses width chosen
        rw [Nat.add_mul] at next
        omega

theorem total_with_exact {pay : Charge} {scale : Nat} (law : ExactCharge scale pay)
    {s : Finset Nat} {q : Query} {w : Nat} (scope : Covered s q.1) (uses : Uses s q.2) (width : Width q.2)
    (hit : totalWith pay q = some w) :
    w * (worlds s q.1).card = scale * (rejected s q.1 q.2).card := by
  obtain ⟨⟨rest,val⟩,found,finish⟩ := Option.bind_eq_some_iff.mp hit
  have exact_ := fold_exact law scope uses width q.2 found
  by_cases nil_ : rest.isEmpty = true
  · obtain rfl := List.isEmpty_iff.mp nil_
    have eq : val = w := by simpa using finish
    subst val
    simpa [rejected] using exact_
  · simp [nil_] at finish

theorem total_exact {q : Query} {w : Nat} (width : Width q.2)
    (hit : total q = some w) :
    w * (worlds (scopeOf q) q.1).card = 64 * (rejected (scopeOf q) q.1 q.2).card :=
  total_with_exact (scale := 64) charge_exact (eqnsScope q) (cnfScope q) width hit

theorem solve_exact {q : Query} {out : Bool} (hit : solve q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve q.1 = true
  · by_cases width : AffineClauseVolume.fits q = true
    · have done : (total q).map (fun n => decide (n < 64)) = some out := by simpa [solve,live,width] using hit
      obtain ⟨score,found,rfl⟩ := Option.map_eq_some_iff.mp done
      have w := (worlds (scopeOf q) q.1).card
      have on := (XORSAT.solve_eq_true_iff _).mp live
      have positive := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr on)
      have eq := total_exact (by simpa [Width,AffineClauseVolume.fits,List.all_eq_true] using width) found
      rw [decide_eq_true_eq,← rejected_lt_worlds]
      constructor
      · intro small
        have lt := Nat.mul_lt_mul_of_pos_right small positive
        rw [eq] at lt
        omega
      · intro less
        have lt := Nat.mul_lt_mul_of_pos_left less (by decide : 0 < 64)
        rw [← eq] at lt
        exact Nat.lt_of_mul_lt_mul_right lt
    · simp [solve,live,width] at hit
  · have eq : false = out := by simpa [solve,live] using hit
    subst out
    exact iff_of_false Bool.false_ne_true (fun ⟨a,board,_⟩ =>
      live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

theorem solve_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases trial : solve ([],f) with
  | none => exact Coverage.solve_cnf_exact (by simpa [solveCNF,trial] using hit)
  | some b =>
    have eq : b = out := by simpa [solveCNF,trial] using hit
    subst out
    simpa [AffineClauseVolume.Satisfiable,CNF.Satisfiable,AffineSystem.Holds] using solve_exact trial

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.OverlapPeel
