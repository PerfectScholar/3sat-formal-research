import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineObservation

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open Direction (TallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach (Point Column Columns)
open Period (Mask)
set_option maxHeartbeats 1900000

def unitVector (m : Mask) : Vector := m.map fun x=>(x,1)

theorem unit_mass (m : Mask) : TallyProject.mass (unitVector m)=m.length := by
  simp [TallyProject.mass,Reach.magnitudes,unitVector,List.map_map,Function.comp_def]

theorem unit_equation (m : Mask) (b : Bool) : TallyAffine.equation (unitVector m) b=⟨m,b⟩ := by
  induction m with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    simp [TallyAffine.equation,TallyAffine.parityCore,unitVector,WidePortObstruction.ParityRow.Bank.equation,
      AffineProjection.odd,List.map_map,Function.comp_def,List.filter_map,List.countP_map]

def budget (cap : Nat) (m : Mask) : Nat := cap+m.length

def hits (r : TallyRow) (m : Mask) (b : Bool) (p : Point) : Bool :=
  r.2.contains p.1 && TallyAffine.residue (unitVector m) b p.2

def points (cap : Nat) (r : TallyRow) (m : Mask) : List Point :=
  JointReach.reach (budget cap m) (JointReach.align r.1 (unitVector m))

def possible (cap : Nat) (r : TallyRow) (m : Mask) (b : Bool) : Bool :=
  (points cap r m).any (hits r m b)

theorem points_exact (cap : Nat) (r : TallyRow) (m : Mask) (bounded : TallyProject.mass r.1≤cap) (p : Point) :
    p∈points cap r m↔∃ a : Nat→Bool,(Gram.read a r.1,Gram.read a (unitVector m))=p := by
  apply JointReach.aligned_reachable
  · exact bounded.trans (Nat.le_add_right ..)
  · rw [unit_mass]
    exact Nat.le_add_left ..

theorem hits_exact (r : TallyRow) (m : Mask) (b : Bool) (a : Nat→Bool) :
    hits r m b (Gram.read a r.1,Gram.read a (unitVector m))=true↔
      Direction.Holds a r ∧ (AffineEquation.mk m b).Holds a := by
  simp only [hits,Bool.and_eq_true,List.contains_iff_mem,TallyAffine.residue_exact,unit_equation,Direction.Holds]

theorem possible_exact (cap : Nat) (r : TallyRow) (m : Mask) (b : Bool) (bounded : TallyProject.mass r.1≤cap) :
    possible cap r m b=true↔∃ a : Nat→Bool,Direction.Holds a r ∧ (AffineEquation.mk m b).Holds a := by
  constructor
  · intro yes
    obtain ⟨p,pm,fit⟩ := List.any_eq_true.mp yes
    obtain ⟨a,eq⟩ := (points_exact cap r m bounded p).mp pm
    exact ⟨a,(hits_exact r m b a).mp (eq.symm ▸ fit)⟩
  · rintro ⟨a,fit⟩
    exact List.any_eq_true.mpr ⟨_,(points_exact cap r m bounded _).mpr ⟨a,rfl⟩,(hits_exact r m b a).mpr fit⟩

def backtrack (cap : Nat) : Columns→Point→Mask
  | [],_=>[]
  | c::cs,p=>
    let pos := JointReach.minus p c.2
    if (JointReach.reach cap cs).contains pos then c.1::backtrack cap cs pos
    else if (JointReach.reach cap cs).contains (JointReach.plus p c.2) then backtrack cap cs (JointReach.plus p c.2)
    else []

theorem backtrack_scope (cap : Nat) (cs : Columns) (p : Point) : backtrack cap cs p⊆JointReach.names cs := by
  induction cs generalizing p with
  | nil => simp [backtrack,JointReach.names]
  | cons c cs ih =>
    cases yes : (JointReach.reach cap cs).contains (JointReach.minus p c.2) with
    | false =>
      simp only [backtrack,yes,Bool.false_eq_true,ite_false]
      split
      · exact fun x xm=>List.mem_cons_of_mem _ (ih _ xm)
      · exact fun _ xm=>False.elim (List.not_mem_nil xm)
    | true =>
      simp only [backtrack,yes,ite_true]
      intro x xm
      rcases List.mem_cons.mp xm with rfl|tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ tail)

theorem read_backtrack (cap : Nat) (cs : Columns) (p : Point) (valid : JointReach.Valid cap cs)
    (live : p∈JointReach.reach cap cs) : JointReach.read (backtrack cap cs p).contains cs=p := by
  induction cs generalizing p with
  | nil =>
    have eq : p=(0,0) := by simpa [JointReach.reach] using live
    exact eq.symm
  | cons c cs ih =>
    have nd := List.nodup_cons.mp valid.1
    have masses : c.2.1.natAbs+JointReach.massFirst cs≤cap ∧ c.2.2.natAbs+JointReach.massSecond cs≤cap := valid.2
    have tailValid : JointReach.Valid cap cs := ⟨nd.2,by omega,by omega⟩
    have choices : JointReach.minus p c.2∈JointReach.reach cap cs ∨ JointReach.plus p c.2∈JointReach.reach cap cs := by
      rw [JointReach.reach_cons,JointReach.step] at live
      simpa [JointReach.accepted] using (List.mem_filter.mp live).2
    cases yes : (JointReach.reach cap cs).contains (JointReach.minus p c.2) with
    | false =>
      have outside : JointReach.minus p c.2∉JointReach.reach cap cs := by simpa using yes
      have remaining := choices.resolve_left outside
      have tail := ih _ tailValid remaining
      have neg : (JointReach.reach cap cs).contains (JointReach.plus p c.2)=true := List.contains_iff_mem.mpr remaining
      have off : c.1∉backtrack cap cs (JointReach.plus p c.2) := fun h=>nd.1 (backtrack_scope _ _ _ h)
      simp only [backtrack,yes,neg,Bool.false_eq_true,ite_false,ite_true]
      change JointReach.plus (JointReach.contribution ((backtrack cap cs (JointReach.plus p c.2)).contains c.1) c.2)
        (JointReach.read (backtrack cap cs (JointReach.plus p c.2)).contains cs)=p
      rw [tail,show (backtrack cap cs (JointReach.plus p c.2)).contains c.1=false by simpa using off]
      apply Prod.ext <;> simp [JointReach.plus,JointReach.contribution]
    | true =>
      have tail := ih _ tailValid (List.contains_iff_mem.mp yes)
      let ms := backtrack cap cs (JointReach.minus p c.2)
      have agree : JointReach.read (c.1::ms).contains cs=JointReach.read ms.contains cs := by
        apply JointReach.read_agree
        intro x xm
        have ne : x≠c.1 := fun eq=>nd.1 (eq ▸ xm)
        simp [ne]
      simp only [backtrack,yes,ite_true]
      change JointReach.plus (JointReach.contribution ((c.1::ms).contains c.1) c.2)
        (JointReach.read (c.1::ms).contains cs)=p
      rw [agree,show JointReach.read ms.contains cs=JointReach.minus p c.2 from tail]
      apply Prod.ext <;> simp [JointReach.plus,JointReach.minus,JointReach.contribution]

def witness (cap : Nat) (r : TallyRow) (m : Mask) (b : Bool) : Option Mask :=
  ((points cap r m).find? (hits r m b)).map (backtrack (budget cap m) (JointReach.align r.1 (unitVector m)))

theorem witness_sound (cap : Nat) (r : TallyRow) (m : Mask) (b : Bool) (bounded : TallyProject.mass r.1≤cap)
    (w : Mask) (hit : witness cap r m b=some w) :
    Direction.Holds w.contains r ∧ (AffineEquation.mk m b).Holds w.contains := by
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have vb : TallyProject.mass r.1≤budget cap m := bounded.trans (Nat.le_add_right ..)
  have wb : TallyProject.mass (unitVector m)≤budget cap m := by rw [unit_mass]; exact Nat.le_add_left ..
  have valid := JointReach.align_valid (budget cap m) r.1 (unitVector m) vb wb
  have live := List.mem_of_find?_eq_some found
  have reads := read_backtrack _ _ _ valid live
  rw [JointReach.align_read] at reads
  have works := List.find?_some found
  exact (hits_exact r m b _).mp (reads.symm ▸ works)

theorem witness_total (cap : Nat) (r : TallyRow) (m : Mask) (b : Bool) :
    (witness cap r m b).isSome=true↔possible cap r m b=true := by
  unfold witness possible
  cases h : (points cap r m).find? (hits r m b) with
  | none =>
    simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    intro yes
    obtain ⟨p,pm,works⟩ := List.any_eq_true.mp yes
    exact List.find?_eq_none.mp h p pm works
  | some p =>
    simp only [Option.map_some,Option.isSome_some,true_iff]
    exact List.any_eq_true.mpr ⟨p,List.mem_of_find?_eq_some h,List.find?_some h⟩

abbrev Walk := Columns×Point×Mask

def advance (cap : Nat) (s : Walk) : Walk :=
  match s.1 with
  | []=>s
  | c::cs=>
    let pos := JointReach.minus s.2.1 c.2
    let neg := JointReach.plus s.2.1 c.2
    let tail := JointReach.reach cap cs
    if tail.contains pos then (cs,pos,c.1::s.2.2)
    else if tail.contains neg then (cs,neg,s.2.2)
    else ([],(0,0),s.2.2)

theorem walk_eq (cap : Nat) (cs : Columns) (p : Point) (acc : Mask) :
    ((advance cap)^[cs.length] (cs,p,acc)).2.2=(backtrack cap cs p).reverse++acc := by
  induction cs generalizing p acc with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    cases h : (JointReach.reach cap cs).contains (JointReach.minus p c.2) with
    | true => simp only [advance,backtrack,h,ite_true,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
    | false =>
      cases q : (JointReach.reach cap cs).contains (JointReach.plus p c.2) with
      | true => simp only [advance,backtrack,h,q,Bool.false_eq_true,ite_false,ite_true,ih]
      | false =>
        have fixed : advance cap ([],(0,0),acc)=([],(0,0),acc) := rfl
        simp only [advance,backtrack,h,q,Bool.false_eq_true,ite_false,Function.iterate_fixed fixed,List.reverse_nil,List.nil_append]

def runBacktrack (cap : Nat) (cs : Columns) (p : Point) : Mask :=
  ((advance cap)^[cs.length] (cs,p,[])).2.2.reverse

theorem run_eq (cap : Nat) (cs : Columns) (p : Point) : runBacktrack cap cs p=backtrack cap cs p := by
  unfold runBacktrack
  rw [walk_eq]
  simp

#print axioms unit_equation
#print axioms possible_exact
#print axioms backtrack_scope
#print axioms read_backtrack
#print axioms witness_sound
#print axioms witness_total
#print axioms run_eq

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineObservation

