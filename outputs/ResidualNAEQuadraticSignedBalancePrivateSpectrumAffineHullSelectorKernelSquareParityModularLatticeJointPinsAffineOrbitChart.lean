import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitCoverageNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit.Chart

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 3500000



abbrev Data := Point×Points

def pivot (F : XORSAT.Dense.System) : Option XORSAT.Dense.Row := F.find? (fun r=>r.coeffs.headD false)

def liftBase (p : Option XORSAT.Dense.Row) (a : Point) : Point :=
  (p.elim false (fun r=>r.rhs ^^ XORSAT.Dense.dot r.coeffs.tail a))::a

def liftMove (p : Option XORSAT.Dense.Row) (a : Point) : Point :=
  (p.elim false (fun r=>XORSAT.Dense.dot r.coeffs.tail a))::a

def freeMove (n : Nat) : Point := true::List.replicate n false

def liftChart (p : Option XORSAT.Dense.Row) (c : Data) : Data :=
  let ms := c.2.map (liftMove p)
  (liftBase p c.1,if p.isSome then ms else ms++[freeMove c.1.length])

def chartRec : Nat→XORSAT.Dense.System→Data
  | 0,_ => ([],[])
  | k+1,F => liftChart (pivot F) (chartRec k (XORSAT.Dense.step F))

def Shaped (n : Nat) (c : Data) : Prop :=
  c.1.length=n∧(∀ g∈c.2,g.length=n)∧c.2.length≤n

theorem lift_shaped (n : Nat) (p : Option XORSAT.Dense.Row) (c : Data) (shape : Shaped n c) :
    Shaped (n+1) (liftChart p c) := by
  obtain ⟨a,ms,count⟩ := shape
  cases p <;> simp [Shaped,liftChart,liftBase,liftMove,freeMove,a,ms,count]
  all_goals omega

theorem chart_shaped (n : Nat) (F : XORSAT.Dense.System) : Shaped n (chartRec n F) := by
  induction n generalizing F with
  | zero => simp [chartRec,Shaped]
  | succ n ih => exact lift_shaped n _ _ (ih _)

theorem normalize_self (n : Nat) (p : Point) (len : p.length=n) : normalize n p=p := by
  apply List.ext_getElem
  · simp [normalize,len]
  · intro i hi hp
    simp only [normalize,List.getElem_map,List.getElem_range]
    rw [List.getD_eq_getElem _ _ hp]

theorem flip_zip (n : Nat) (g p : Point) (gl : g.length=n) (pl : p.length=n) :
    flip n g p=p.zipWith Bool.xor g := by
  apply List.ext_getElem
  · simp [flip,List.length_zipWith,gl,pl]
  · intro i hi hz
    have hp : i<p.length := by simpa [flip,pl] using hi
    have hg : i<g.length := by simpa [flip,gl] using hi
    simp only [flip,List.getElem_map,List.getElem_range,List.getElem_zipWith]
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hg]

theorem dot_xor_right (cs a b : Point) (len : a.length=b.length) :
    XORSAT.Dense.dot cs (a.zipWith Bool.xor b)=XORSAT.Dense.dot cs a+XORSAT.Dense.dot cs b := by
  induction cs generalizing a b with
  | nil => simp [XORSAT.Dense.dot,Bool.zero_eq_false]
  | cons c cs ih =>
    cases a with
    | nil =>
      have eq : b=[] := List.eq_nil_of_length_eq_zero (len.symm.trans rfl)
      subst b
      simp [XORSAT.Dense.dot,Bool.zero_eq_false]
    | cons x a =>
      cases b with
      | nil => simp at len
      | cons y b =>
        have h : a.length=b.length := by simpa using len
        simp only [List.zipWith_cons_cons,XORSAT.Dense.dot,←Bool.add_eq_xor,mul_add,ih a b h]
        abel

theorem lift_flip (n : Nat) (p : Option XORSAT.Dense.Row) (g a : Point) (gl : g.length=n) (al : a.length=n) :
    flip (n+1) (liftMove p g) (liftBase p a)=liftBase p (flip n g a) := by
  rw [flip_zip _ _ _ (by simp [liftMove,gl]) (by simp [liftBase,al]),flip_zip n g a gl al]
  cases p with
  | none => rfl
  | some r =>
    simp only [liftBase,liftMove,Option.elim_some,List.zipWith_cons_cons,dot_xor_right r.coeffs.tail a g (al.trans gl.symm),Bool.add_eq_xor]
    cases r.rhs <;> cases XORSAT.Dense.dot r.coeffs.tail a <;> cases XORSAT.Dense.dot r.coeffs.tail g <;> rfl

theorem expanded_width (n : Nat) (ps : Points) (g : Point) (width : ∀ p∈ps,p.length=n) :
    ∀ p∈expand n ps g,p.length=n := by
  intro p pm
  rcases List.mem_append.mp pm with old|new
  · exact width p old
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp new
    simp [flip]

theorem lift_expand (n : Nat) (p : Option XORSAT.Dense.Row) (g : Point) (ps : Points)
    (gl : g.length=n) (width : ∀ a∈ps,a.length=n) :
    expand (n+1) (ps.map (liftBase p)) (liftMove p g)=(expand n ps g).map (liftBase p) := by
  unfold expand
  simp only [List.map_map,List.map_append,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a am
  exact lift_flip n p g a gl (width a am)

theorem lift_fold (n : Nat) (p : Option XORSAT.Dense.Row) (moves ps : Points)
    (mw : ∀ g∈moves,g.length=n) (pw : ∀ a∈ps,a.length=n) :
    (moves.map (liftMove p)).foldl (expand (n+1)) (ps.map (liftBase p))=
      (moves.foldl (expand n) ps).map (liftBase p) := by
  induction moves generalizing ps with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,lift_expand n p g ps (mw g List.mem_cons_self) pw]
    exact ih _ (fun q qm=>mw q (List.mem_cons_of_mem _ qm)) (expanded_width n ps g pw)

theorem flip_free (n : Nat) (a : Point) (al : a.length=n) :
    flip (n+1) (freeMove n) (false::a)=true::a := by
  rw [flip_zip _ _ _ (by simp [freeMove]) (by simp [al])]
  simp only [freeMove,List.zipWith_cons_cons]
  congr 1
  have h : a.zipWith Bool.xor (List.replicate a.length false)=a := by
    induction a with
    | nil => rfl
    | cons b a ih => simp [List.length_cons,List.replicate_succ,List.zipWith_cons_cons,ih]
  simpa [al] using h

theorem orbit_width (n : Nat) (base : Point) (moves : Points) :
    ∀ a∈orbit n base moves,a.length=n := by
  have h (ps : Points) (todo : Points) (w : ∀ p∈ps,p.length=n) :
      ∀ p∈todo.foldl (expand n) ps,p.length=n := by
    induction todo generalizing ps with
    | nil => exact w
    | cons g gs ih => exact ih _ (expanded_width n ps g w)
  exact h [normalize n base] moves (by simp [normalize])

theorem orbit_lift_some (n : Nat) (r : XORSAT.Dense.Row) (c : Data) (shape : Shaped n c) :
    orbit (n+1) (liftChart (some r) c).1 (liftChart (some r) c).2=
      (orbit n c.1 c.2).map (liftBase (some r)) := by
  have a := shape.1
  have w := shape.2.1
  simp only [liftChart,Option.isSome_some,ite_true,orbit]
  rw [normalize_self _ _ (by simp [liftBase,a]),normalize_self _ _ a]
  exact lift_fold n (some r) c.2 [c.1] w (by simp [a])

theorem orbit_lift_none (n : Nat) (c : Data) (shape : Shaped n c) :
    orbit (n+1) (liftChart none c).1 (liftChart none c).2=
      (orbit n c.1 c.2).map (fun a=>false::a)++(orbit n c.1 c.2).map (fun a=>true::a) := by
  have a := shape.1
  have w := shape.2.1
  simp only [liftChart,Option.isSome_none,Bool.false_eq_true,ite_false,orbit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [normalize_self _ _ (by simp [liftBase,a]),normalize_self _ _ a]
  rw [lift_fold n none c.2 [c.1] w (by simp [a])]
  change expand (n+1) ((c.2.foldl (expand n) [c.1]).map (fun a=>false::a)) (freeMove c.1.length)=_
  unfold expand
  simp only [List.map_map,Function.comp_def,a]
  congr 1
  apply List.map_congr_left
  intro q qm
  have qw : q.length=n := by
    apply orbit_width n c.1 c.2
    simpa [orbit,normalize_self n c.1 a] using qm
  exact flip_free n q qw

#print axioms lift_shaped
#print axioms chart_shaped
#print axioms dot_xor_right
#print axioms lift_flip
#print axioms orbit_lift_some
#print axioms orbit_lift_none

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit.Chart

