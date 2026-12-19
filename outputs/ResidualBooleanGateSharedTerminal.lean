import ResidualBooleanGateRigidityTernary

namespace CanonicalResidual.BooleanGateRigidity.SharedTerminal

open Cslib Cslib.Logic.PL
open TernaryMixedRelation (Point Table points)
open Ternary (EdgeIndependent antipode ternary_dichotomy)

set_option maxRecDepth 5500
set_option maxHeartbeats 1650000

abbrev Law := Bool × Bool × Bool
abbrev Gate := (Nat × Nat) × Table
abbrev Routed := Gate × Law
abbrev Mixed := AffineSystem Nat × CNF Nat

def domain (t : Table) (x y : Bool) : Bool := t.contains (false,x,y) || t.contains (true,x,y)

def outputOf (law : Law) (x y : Bool) : Bool :=
  ((if law.1 then x else false) ^^ (if law.2.1 then y else false)) ^^ law.2.2

def Correct (t : Table) (law : Law) : Prop :=
  ∀ b x y,t.contains (b,x,y) = true ↔ domain t x y = true ∧ b = outputOf law x y

def fits (q : Table × Law) : Bool :=
  points.all fun p => (q.1.contains p) ==
    (domain q.1 p.2.1 p.2.2 && (p.1 == outputOf q.2 p.2.1 p.2.2))

def infer (t : Table) : Option Law :=
  points.find? fun law => fits (t,law)

theorem fits_exact (t : Table) (law : Law) : fits (t,law) = true ↔ Correct t law := by
  unfold fits
  rw [List.all_eq_true]
  constructor
  · intro good b x y
    have found := beq_iff_eq.mp (good (b,x,y) (TernaryMixedRelation.points_complete (b,x,y)))
    exact (Bool.eq_iff_iff.mp found).trans (Bool.and_eq_true_iff.trans (and_congr_right fun _ => beq_iff_eq))
  · rintro good ⟨b,x,y⟩ _
    exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ((good b x y).trans
      (Bool.and_eq_true_iff.trans (and_congr_right fun _ => beq_iff_eq)).symm))

private theorem correct_of_agrees {t : Table} {law : Law}
    (consistent : ∀ p : Point,t.contains p = true → p.1 = outputOf law p.2.1 p.2.2) : Correct t law := by
  intro b x y
  constructor
  · intro good
    refine ⟨?_,consistent (b,x,y) good⟩
    cases b
    · exact Bool.or_eq_true_iff.mpr (Or.inl good)
    · exact Bool.or_eq_true_iff.mpr (Or.inr good)
  · rintro ⟨possible,output⟩
    rcases Bool.or_eq_true_iff.mp possible with f | t'
    · have same := (consistent (false,x,y) f).trans output.symm
      simpa only [← same] using f
    · have same := (consistent (true,x,y) t').trans output.symm
      simpa only [← same] using t'

private theorem parity_solves (p : Point) (rhs : Bool) :
    TernaryMixedRelation.parity p = rhs → p.1 = outputOf (true,true,rhs) p.2.1 p.2.2 := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases rhs <;> decide +kernel

private theorem antipodes_law (p : Point) :
    p.1 = outputOf (true,false,p.1 ^^ p.2.1) p.2.1 p.2.2 ∧
    (antipode p).1 = outputOf (true,false,p.1 ^^ p.2.1) (antipode p).2.1 (antipode p).2.2 := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem rigid_has_affine_output {t : Table} (rigid : EdgeIndependent t.contains) :
    ∃ law,Correct t law := by
  rcases ternary_dichotomy rigid with ⟨rhs,normal⟩ | ⟨p,_,_,only⟩
  · exact ⟨(true,true,rhs),correct_of_agrees (fun p hp => parity_solves p rhs (normal p hp))⟩
  · refine ⟨(true,false,p.1 ^^ p.2.1),correct_of_agrees ?_⟩
    intro q hq
    rcases only q hq with eq | eq
    · rw [eq]; exact (antipodes_law p).1
    · rw [eq]; exact (antipodes_law p).2

theorem infer_complete {t : Table} (rigid : EdgeIndependent t.contains) :
    ∃ law,infer t = some law := by
  obtain ⟨law,good⟩ := rigid_has_affine_output rigid
  cases h : infer t with
  | none =>
    have no := List.find?_eq_none.mp h law (TernaryMixedRelation.points_complete law)
    exact (no ((fits_exact ..).mpr good)).elim
  | some l => exact ⟨l,rfl⟩

def frames (gs : List Gate) : List Routed :=
  gs.map fun g => (g,(infer g.2).getD (false,false,false))

def accepts (r : Routed) : Bool := fits (r.1.2,r.2)

def inputs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def domainRows (g : Gate) : CNF Nat :=
  (inputs.filter fun p => !domain g.2 p.1 p.2).map fun p => [(g.1.1,!p.1),(g.1.2,!p.2)]

def terms (r : Routed) : List Nat :=
  (if r.2.1 then [r.1.1.1] else []) ++ (if r.2.2.1 then [r.1.1.2] else [])

def routeValue (r : Routed) (a : Nat → Bool) : Bool :=
  outputOf r.2 (a r.1.1.1) (a r.1.1.2)

def agreeRow (q : Routed × Routed) : AffineEquation Nat :=
  ⟨terms q.1 ++ terms q.2,q.1.2.2.2 ^^ q.2.2.2.2⟩

def agreements : List Routed → AffineSystem Nat
  | [] => []
  | first :: rest => rest.map fun r => agreeRow (first,r)

def normalize (rs : List Routed) : Mixed :=
  (agreements rs,rs.flatMap fun r => domainRows r.1)

def project (gs : List Gate) : Option Mixed :=
  let rs := frames gs
  if rs.all accepts then some (normalize rs) else none

def Valid (m : Mixed) (a : Nat → Bool) : Prop := m.1.Holds a ∧ m.2.eval a = true

def HoldsGate (g : Gate) (a : Nat → Bool) (hidden : Bool) : Prop :=
  g.2.contains (hidden,a g.1.1,a g.1.2) = true

def Projects (gs : List Gate) (a : Nat → Bool) : Prop := ∃ hidden,∀ g ∈ gs,HoldsGate g a hidden

theorem domain_rows_exact (g : Gate) (a : Nat → Bool) :
    (domainRows g).eval a = true ↔ domain g.2 (a g.1.1) (a g.1.2) = true := by
  have evaluation (x y : Bool) :
      Clause.eval a [(g.1.1,!x),(g.1.2,!y)] = false ↔ x = a g.1.1 ∧ y = a g.1.2 := by
    simp only [Clause.eval_cons,Literal.eval,Clause.eval_nil,Bool.or_false]
    generalize a g.1.1 = b
    generalize a g.1.2 = c
    cases b <;> cases c <;> cases x <;> cases y <;> decide +kernel
  constructor
  · intro ok
    apply Bool.eq_true_of_not_eq_false
    intro failed
    have input : (a g.1.1,a g.1.2) ∈ inputs := by
      generalize a g.1.1 = x
      generalize a g.1.2 = y
      cases x <;> cases y <;> decide
    have rIn : [(g.1.1,!(a g.1.1)),(g.1.2,!(a g.1.2))] ∈ domainRows g :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨input,by simp [failed]⟩)
    have hit := (CNF.eval_eq_true_iff ..).mp ok _ rIn
    exact Bool.noConfusion (hit.symm.trans ((evaluation ..).mpr ⟨rfl,rfl⟩))
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨⟨x,y⟩,where_,rfl⟩ := List.mem_map.mp used
    apply Bool.eq_true_of_not_eq_false
    intro failed
    obtain ⟨rfl,rfl⟩ := (evaluation x y).mp failed
    have bad : (!domain g.2 (a g.1.1) (a g.1.2)) = true := (List.mem_filter.mp where_).2
    simp [good] at bad

private theorem term_sum (r : Routed) (a : Nat → Bool) :
    ((terms r).map a).sum =
      ((if r.2.1 then a r.1.1.1 else false) ^^ (if r.2.2.1 then a r.1.1.2 else false)) := by
  cases x : r.2.1 <;> cases y : r.2.2.1 <;> simp [terms,x,y] <;> rfl

theorem agreement_exact (q : Routed × Routed) (a : Nat → Bool) :
    (agreeRow q).Holds a ↔ routeValue q.1 a = routeValue q.2 a := by
  have offset (x y p q : Bool) : (x + y = (p ^^ q)) ↔ (x ^^ p) = (y ^^ q) := by
    cases x <;> cases y <;> cases p <;> cases q <;> decide +kernel
  have result (r : Routed) : routeValue r a = (((terms r).map a).sum ^^ r.2.2.2) := by
    rw [term_sum]
    rfl
  simp only [agreeRow,AffineEquation.Holds,List.map_append,List.sum_append,result,offset]

private theorem normalize_exact (rs : List Routed) (a : Nat → Bool)
    (laws : ∀ r ∈ rs,Correct r.1.2 r.2) :
    Valid (normalize rs) a ↔ ∃ hidden,∀ r ∈ rs,HoldsGate r.1 a hidden := by
  have clausePart :
      (normalize rs).2.eval a = true ↔ ∀ r ∈ rs,domain r.1.2 (a r.1.1.1) (a r.1.1.2) = true := by
    rw [normalize,CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun r _ => domain_rows_exact r.1 a
  have localGate (r : Routed) (hr : r ∈ rs) (hidden : Bool) :
      HoldsGate r.1 a hidden ↔
      domain r.1.2 (a r.1.1.1) (a r.1.1.2) = true ∧ hidden = routeValue r a := laws r hr _ _ _
  cases rs with
  | nil => simp [normalize,agreements,Valid,AffineSystem.Holds,CNF.eval]
  | cons first rest =>
    constructor
    · rintro ⟨eqns,binary⟩
      refine ⟨routeValue first a,?_⟩
      intro r hr
      apply (localGate r hr _).mpr
      refine ⟨clausePart.mp binary _ hr,?_⟩
      rcases List.mem_cons.mp hr with rfl | tail
      · rfl
      · exact (agreement_exact (first,r) a).mp (eqns _ (List.mem_map_of_mem tail))
    · rintro ⟨h,model⟩
      refine ⟨?_,clausePart.mpr fun r hr => ((localGate r hr h).mp (model r hr)).1⟩
      intro e he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      have setup := ((localGate first List.mem_cons_self h).mp (model _ List.mem_cons_self)).2
      have other := ((localGate r (List.mem_cons_of_mem _ hr) h).mp (model _ (List.mem_cons_of_mem _ hr))).2
      exact (agreement_exact (first,r) a).mpr (setup.symm.trans other)

theorem project_exact {gs : List Gate} {m : Mixed} (done : project gs = some m) (a : Nat → Bool) :
    Valid m a ↔ Projects gs a := by
  change (if (frames gs).all accepts then some (normalize (frames gs)) else none) = some m at done
  split at done
  · rename_i check
    cases done
    have laws : ∀ r ∈ frames gs,Correct r.1.2 r.2 := fun r hr =>
      (fits_exact ..).mp (List.all_eq_true.mp check _ hr)
    rw [normalize_exact _ a laws,Projects]
    exact exists_congr fun h => ⟨fun model g hg => model _ (List.mem_map_of_mem hg),fun model r hr => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
      exact model _ hg⟩
  · cases done

theorem rigid_project_complete {gs : List Gate} (rigid : ∀ g ∈ gs,EdgeIndependent g.2.contains) :
    ∃ m,project gs = some m := by
  have ready : (frames gs).all accepts = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    obtain ⟨law,hit⟩ := infer_complete (rigid _ hg)
    have valid := List.find?_some (p := fun law => fits (g.2,law)) hit
    simpa only [accepts,hit,Option.getD_some] using valid
  exact ⟨_,by unfold project; rw [ite_eq_left ready]⟩

theorem project_size {gs : List Gate} {m : Mixed} (done : project gs = some m) :
    m.1.length = gs.length-1 ∧ m.2.length ≤ 4*gs.length := by
  change (if (frames gs).all accepts then some (normalize (frames gs)) else none) = some m at done
  split at done
  · cases done
    have eqCount (xs : List Routed) : (agreements xs).length = xs.length-1 := by
      cases xs <;> simp [agreements]
    have binaryCount (xs : List Routed) : (xs.flatMap fun r => domainRows r.1).length ≤ 4 * xs.length := by
      induction xs with
      | nil => simp
      | cons r xs ih =>
        have localRow : (domainRows r.1).length ≤ 4 := by
          simp only [domainRows,List.length_map]
          exact List.length_filter_le ..
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
        omega
    simpa only [normalize,frames,List.length_map,eqCount] using
      And.intro (eqCount (frames gs)) (binaryCount (frames gs))
  · cases done

end CanonicalResidual.BooleanGateRigidity.SharedTerminal
