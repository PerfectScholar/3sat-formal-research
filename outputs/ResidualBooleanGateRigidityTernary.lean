import ResidualBooleanGateRigidityCNF
import ResidualTernaryMixedRelationNative

namespace CanonicalResidual.BooleanGateRigidity.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryMixedRelation (Point Coordinate Relation Table reads points indices toggle mode output
  encCoordinate encLocalCNF encPoint encTable)

set_option maxRecDepth 5500
set_option maxHeartbeats 1680000

def antipode (p : Point) : Point := (!p.1,!p.2.1,!p.2.2)
def EdgeIndependent (t : Relation) : Prop :=
  ∀ p i,t p = true → t (toggle p i) = false

private theorem antipode_twice (p : Point) : antipode (antipode p) = p := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c <;> rfl

private theorem opposite_parity_neighbors (p q : Point) :
    TernaryMixedRelation.parity p ≠ TernaryMixedRelation.parity q →
      q = antipode p ∨ q = toggle p 0 ∨ q = toggle p 1 ∨ q = toggle p 2 := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide +kernel

private theorem across_parity {t : Relation} (independent : EdgeIndependent t) {p q : Point}
    (hp : t p = true) (hq : t q = true) (different : TernaryMixedRelation.parity p ≠ TernaryMixedRelation.parity q) :
    q = antipode p := by
  rcases opposite_parity_neighbors p q different with eq | eq | eq | eq
  · exact eq
  all_goals
    subst q
    exact Bool.noConfusion ((independent _ _ hp).symm.trans hq)

theorem ternary_dichotomy {t : Relation} (independent : EdgeIndependent t) :
    TernaryMixedRelation.ConstantParity t ∨
      ∃ p,t p = true ∧ t (antipode p) = true ∧ ∀ q,t q = true → q = p ∨ q = antipode p := by
  classical
  by_cases aligned : TernaryMixedRelation.ConstantParity t
  · exact Or.inl aligned
  · have point : ∃ p,t p = true := by
      by_contra none
      push Not at none
      exact aligned ⟨false,fun p yes => (none p yes).elim⟩
    obtain ⟨p,hp⟩ := point
    have another : ∃ q,t q = true ∧ TernaryMixedRelation.parity p ≠ TernaryMixedRelation.parity q := by
      by_contra none
      push Not at none
      exact aligned ⟨TernaryMixedRelation.parity p,fun q hq => (none q hq).symm⟩
    obtain ⟨q,hq,different⟩ := another
    have diagonally := across_parity independent hp hq different
    refine Or.inr ⟨p,hp,diagonally ▸ hq,?_⟩
    intro x hx
    by_cases off : TernaryMixedRelation.parity p ≠ TernaryMixedRelation.parity x
    · exact Or.inr (across_parity independent hp hx off)
    · have other : TernaryMixedRelation.parity q ≠ TernaryMixedRelation.parity x :=
        fun no => different ((Classical.not_not.mp off).trans no.symm)
      have eq := across_parity independent hq hx other
      exact Or.inl (eq.trans ((congrArg antipode diagonally).trans (antipode_twice p)))

private theorem distinct_neighbors (p : Point) :
    toggle p 0 ≠ toggle p 1 ∧ toggle p 0 ≠ toggle p 2 ∧ toggle p 1 ≠ toggle p 2 := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem independent_representable {t : Relation} (independent : EdgeIndependent t) :
    TernaryMixedRelation.Representable t := by
  apply (TernaryMixedRelation.classification t).mpr
  rcases ternary_dichotomy independent with same | ⟨p,_,_,members⟩
  · exact Or.inr same
  · left
    rintro ⟨q,_,yes⟩
    obtain ⟨diff01,diff02,diff12⟩ := distinct_neighbors q
    have z := members _ (yes 0)
    have o := members _ (yes 1)
    have t := members _ (yes 2)
    rcases z with z | z <;> rcases o with o | o <;> rcases t with t | t <;> grind

def truth (f : CNF Coordinate) : Table := points.filter fun p => f.eval (reads p)

theorem truth_exact (f : CNF Coordinate) (p : Point) :
    (truth f).contains p = true ↔ f.eval (reads p) = true := by
  simp [truth,TernaryMixedRelation.points_complete p]

private theorem points_adjacent (p : Point) (i : Coordinate) :
    Adjacent (reads p) (reads (toggle p i)) i := by
  refine ⟨?_,?_⟩
  · fin_cases i <;> simp [reads,toggle]
  · intro j neq
    fin_cases i <;> fin_cases j <;> simp_all [reads,toggle]

theorem truth_independent {f : CNF Coordinate} (full : FullRows f) (rigid : NoProperAutarky f) :
    EdgeIndependent (truth f).contains := by
  have edgeFree := (autarky_rigidity_iff_edge_free (by decide : 2 ≤ 3) full).mp rigid
  intro p i hp
  apply Bool.eq_false_iff.mpr
  intro hq
  exact edgeFree _ _ i (points_adjacent p i) ((truth_exact f p).mp hp) ((truth_exact f _).mp hq)

abbrev Factored := Option Bool × CNF Coordinate

def learn (f : CNF Coordinate) : Option Factored :=
  let t := truth f
  (mode t).map fun rhs => (rhs,output t rhs)

theorem rigid_has_factoring {f : CNF Coordinate} (full : FullRows f) (rigid : NoProperAutarky f) :
    ∃ result,learn f = some result := by
  have ready := (TernaryMixedRelation.mode_domain (truth f)).mpr (independent_representable (truth_independent full rigid))
  cases choice : mode (truth f) with
  | none => simp [choice] at ready
  | some rhs => exact ⟨(rhs,output (truth f) rhs),by simp [learn,choice]⟩

theorem learn_exact {f : CNF Coordinate} {result : Factored} (got : learn f = some result) (p : Point) :
    f.eval (reads p) = true ↔
      (∀ rhs ∈ result.1.toList,TernaryMixedRelation.parity p = rhs) ∧ result.2.eval (reads p) = true := by
  obtain ⟨rhs,found,rfl⟩ := Option.map_eq_some_iff.mp got
  exact (truth_exact f p).symm.trans (TernaryMixedRelation.output_exact found p)

theorem learn_binary_remainder {f : CNF Coordinate} {result : Factored} (got : learn f = some result) :
    ∀ r ∈ result.2,r.length ≤ 2 := by
  obtain ⟨rhs,_,rfl⟩ := Option.map_eq_some_iff.mp got
  exact TernaryMixedRelation.output_width _ _

private abbrev C := encLocalCNF
private abbrev I := encCoordinate
private abbrev P := encPoint
private abbrev T := encTable
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encPair O C

private theorem reads_poly : ComputableInPolyTime (fun q : Point × Coordinate => reads q.1 q.2) (encPair P I) B := by
  let p := fst P I
  let i := snd P I
  exact ((decide_eq' i (const (encOut := I) 0)).ite p.fst'
    ((decide_eq' i (const (encOut := I) 1)).ite p.snd'.fst' p.snd'.snd')).of_enc_eq (fun q => by
      by_cases h0 : q.2 = 0 <;> by_cases h1 : q.2 = 1 <;> simp [reads,h0,h1])

theorem truth_poly : ComputableInPolyTime truth C T := by
  let job := encPair C P
  let bit := reads_poly.comp ((fst job I).snd'.prod (snd job I))
  let checked := CNF.computableInPolyTime_eval (σ := fun q : CNF Coordinate × Point => reads q.2) (fst C P) bit
  exact filterWithInput (test := fun (f : CNF Coordinate) p => f.eval (reads p)) (const (encOut := T) points) checked

theorem learn_poly : ComputableInPolyTime learn C (encOption E) := by
  let rhs := snd T O
  let patch := TernaryMixedRelation.output_poly
  let run := optionMapWithInput (f := fun (t : Table) rhs => (rhs,output t rhs))
    TernaryMixedRelation.mode_poly (rhs.prod patch)
  exact (run.comp truth_poly).of_enc_eq (fun _ => rfl)

def forbid (p : Point) : Clause Coordinate := [(0,!p.1),(1,!p.2.1),(2,!p.2.2)]
def realize (t : Table) : CNF Coordinate := (points.filter fun p => !t.contains p).map forbid

theorem realize_full (t : Table) : FullRows (realize t) := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  rw [show (forbid p).map Prod.fst = ([0,1,2] : List Coordinate) from rfl]
  refine ⟨by decide,?_⟩
  intro i
  fin_cases i <;> decide

private theorem forbid_eval (p q : Point) : (forbid p).eval (reads q) = false ↔ p = q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide +kernel

theorem realize_exact (t : Table) (p : Point) : (realize t).eval (reads p) = true ↔ t.contains p = true := by
  constructor
  · intro good
    apply Bool.eq_true_of_not_eq_false
    intro miss
    have bad : forbid p ∈ realize t := List.mem_map_of_mem (List.mem_filter.mpr
      ⟨TernaryMixedRelation.points_complete p,by simp only [miss,Bool.not_false]⟩)
    exact Bool.noConfusion (((CNF.eval_eq_true_iff ..).mp good _ bad).symm.trans ((forbid_eval ..).mpr rfl))
  · intro chosen
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    apply Bool.eq_true_of_not_eq_false
    intro off
    have eq := (forbid_eval q p).mp off
    subst q
    have denied : (!t.contains p) = true := (List.mem_filter.mp hq).2
    simp only [Bool.not_eq_true'] at denied
    exact Bool.noConfusion (chosen.symm.trans denied)

private def andTable : Table :=
  [(false,false,false),(false,false,true),(false,true,false),(true,true,true)]

theorem and_total_with_proper_autarky : TotalExtension (realize andTable) ∧
    ¬ NoProperAutarky (realize andTable) := by
  constructor
  · intro x
    refine ⟨x 0 && x 1,?_⟩
    let p : Point := (x 0 && x 1,x 0,x 1)
    have eq : reads p = prepend (x 0 && x 1) x := by
      funext i
      fin_cases i <;> rfl
    rw [← eq]
    have member (a b : Bool) : andTable.contains (a && b,a,b) = true := by
      cases a <;> cases b <;> decide +kernel
    exact (realize_exact andTable p).mpr (member (x 0) (x 1))
  · intro rigid
    have edgeFree := (autarky_rigidity_iff_edge_free (by decide : 2 ≤ 3) (realize_full andTable)).mp rigid
    have left : (realize andTable).eval (reads (false,false,false)) = true :=
      (realize_exact ..).mpr (by decide +kernel)
    have right : (realize andTable).eval (reads (toggle (false,false,false) 1)) = true :=
      (realize_exact ..).mpr (by decide +kernel)
    exact edgeFree _ _ 1 (points_adjacent (false,false,false) 1) left right

private def partialEven : Table := [(false,false,false),(false,true,true),(true,false,true)]
private def pairAcrossParity : Table := [(false,false,false),(true,true,true)]

theorem partial_parity_requires_one_binary_patch :
    (learn (realize partialEven)).map (fun r => (r.1,r.2.length)) = some (some false,1) := by
  decide +kernel

theorem antipodal_pair_has_binary_factoring :
    (learn (realize pairAcrossParity)).map Prod.fst = some none := by
  decide +kernel

end CanonicalResidual.BooleanGateRigidity.Ternary
