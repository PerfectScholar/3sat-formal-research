import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitChart

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit.Chart

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 3500000

theorem dot_head (e : XORSAT.Dense.Row) (b : Bool) (a : Point) :
    XORSAT.Dense.dot e.coeffs (b::a)=e.coeffs.headD false*b+XORSAT.Dense.dot e.coeffs.tail a := by
  cases e.coeffs <;> rfl

def HeadOK (p : Option XORSAT.Dense.Row) (b : Bool) (a : Point) : Prop :=
  match p with
  | none => True
  | some r => b=r.rhs ^^ XORSAT.Dense.dot r.coeffs.tail a

theorem dense_step_exact (n : Nat) (F : XORSAT.Dense.System) (width : XORSAT.Dense.Width (n+1) F)
    (b : Bool) (a : Point) :
    XORSAT.Dense.Holds F (b::a)↔XORSAT.Dense.Holds (XORSAT.Dense.step F) a∧HeadOK (pivot F) b a := by
  unfold pivot
  cases hp : F.find? (fun r : XORSAT.Dense.Row=>r.coeffs.headD false) with
  | none =>
    have zero (e : XORSAT.Dense.Row) (em : e∈F) : e.coeffs.headD false=false :=
      Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hp e em)
    have stepEq : XORSAT.Dense.step F=F.map (fun r=>⟨r.coeffs.tail,r.rhs⟩) := by
      simp only [XORSAT.Dense.step,hp,Option.getD_none]
      apply List.map_congr_left
      intro e em
      simp [XORSAT.Dense.clear,zero e em]
    rw [stepEq]
    constructor
    · intro fit
      refine ⟨fun r rm=>?_,trivial⟩
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp rm
      have h := fit e em
      rw [dot_head,zero e em] at h
      simpa only [←Bool.zero_eq_false,zero_mul,zero_add] using h
    · rintro ⟨fit,_⟩ e em
      rw [dot_head,zero e em]
      simpa only [←Bool.zero_eq_false,zero_mul,zero_add] using fit _ (List.mem_map_of_mem em)
  | some p =>
    have pm := List.mem_of_find?_eq_some hp
    have head : p.coeffs.headD false=true := List.find?_some hp
    have stepEq : XORSAT.Dense.step F=F.map (XORSAT.Dense.clear p) := by simp [XORSAT.Dense.step,hp]
    have hpiff : XORSAT.Dense.dot p.coeffs (b::a)=p.rhs↔b=p.rhs ^^ XORSAT.Dense.dot p.coeffs.tail a := by
      rw [dot_head,head,show (true:Bool)=1 from rfl,one_mul,←Bool.add_eq_xor]
      cases b <;> cases p.rhs <;> cases XORSAT.Dense.dot p.coeffs.tail a <;> decide
    rw [stepEq]
    constructor
    · intro fit
      have pfit := fit p pm
      refine ⟨fun r rm=>?_,hpiff.mp pfit⟩
      obtain ⟨old,om,rfl⟩ := List.mem_map.mp rm
      exact (XORSAT.Dense.clear_holds_iff p old ((width old om).trans (width p pm).symm) b a head pfit).mpr (fit old om)
    · rintro ⟨fit,hb⟩ e em
      have pfit := hpiff.mpr hb
      exact (XORSAT.Dense.clear_holds_iff p e ((width e em).trans (width p pm).symm) b a head pfit).mp
        (fit _ (List.mem_map_of_mem em))

theorem chart_rec_exact (n : Nat) (F : XORSAT.Dense.System) (width : XORSAT.Dense.Width n F)
    (sat : XORSAT.Dense.Satisfiable n F) (a : Point) :
    a∈orbit n (chartRec n F).1 (chartRec n F).2↔a.length=n∧XORSAT.Dense.Holds F a := by
  induction n generalizing F a with
  | zero =>
    obtain ⟨b,blen,bfit⟩ := sat
    have eq : b=[] := List.eq_nil_of_length_eq_zero blen
    subst b
    change a∈[[]]↔a.length=0∧XORSAT.Dense.Holds F a
    constructor
    · intro h
      rw [List.mem_singleton.mp h]
      exact ⟨rfl,bfit⟩
    · rintro ⟨h,_⟩
      rw [List.eq_nil_of_length_eq_zero h]
      exact List.mem_cons_self
  | succ n ih =>
    let c := chartRec n (XORSAT.Dense.step F)
    have shape := chart_shaped n (XORSAT.Dense.step F)
    have residual := (XORSAT.Dense.satisfiable_step_iff width).mpr sat
    have tail (q : Point) : q∈orbit n c.1 c.2↔q.length=n∧XORSAT.Dense.Holds (XORSAT.Dense.step F) q :=
      ih _ (XORSAT.Dense.width_step width) residual q
    change a∈orbit (n+1) (liftChart (pivot F) c).1 (liftChart (pivot F) c).2↔
      a.length=n+1∧XORSAT.Dense.Holds F a
    cases hp : pivot F with
    | none =>
      rw [orbit_lift_none n c shape]
      constructor
      · intro h
        rcases List.mem_append.mp h with h|h
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp h
          obtain ⟨ql,fit⟩ := (tail q).mp qm
          refine ⟨by simp [ql],(dense_step_exact _ _ width false q).mpr ⟨fit,?_⟩⟩
          simp [hp,HeadOK]
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp h
          obtain ⟨ql,fit⟩ := (tail q).mp qm
          refine ⟨by simp [ql],(dense_step_exact _ _ width true q).mpr ⟨fit,?_⟩⟩
          simp [hp,HeadOK]
      · rintro ⟨len,fit⟩
        cases a with
        | nil => simp at len
        | cons b q =>
          have ql : q.length=n := by simpa using len
          have qfit := ((dense_step_exact _ _ width b q).mp fit).1
          have qm := (tail q).mpr ⟨ql,qfit⟩
          cases b
          · exact List.mem_append_left _ (List.mem_map_of_mem qm)
          · exact List.mem_append_right _ (List.mem_map_of_mem qm)
    | some p =>
      rw [orbit_lift_some n p c shape]
      constructor
      · intro h
        obtain ⟨q,qm,rfl⟩ := List.mem_map.mp h
        obtain ⟨ql,fit⟩ := (tail q).mp qm
        refine ⟨by simp [liftBase,ql],?_⟩
        change XORSAT.Dense.Holds F ((p.rhs ^^ XORSAT.Dense.dot p.coeffs.tail q)::q)
        exact (dense_step_exact _ _ width _ q).mpr ⟨fit,by simp [HeadOK,hp]⟩
      · rintro ⟨len,fit⟩
        cases a with
        | nil => simp at len
        | cons b q =>
          have ql : q.length=n := by simpa using len
          obtain ⟨qfit,head⟩ := (dense_step_exact _ _ width b q).mp fit
          have qm := (tail q).mpr ⟨ql,qfit⟩
          have he : b=p.rhs ^^ XORSAT.Dense.dot p.coeffs.tail q := by simpa [hp,HeadOK] using head
          exact List.mem_map.mpr ⟨q,qm,by simp [liftBase,he]⟩

def BoardScope (n : Nat) (g : Equations) : Prop := ∀ e∈g,∀ i∈e.vars,i<n

def scopeCheck (n : Nat) (g : Equations) : Bool := g.all (fun e=>e.vars.all (fun i=>decide (i<n)))

theorem scope_check_exact (n : Nat) (g : Equations) : scopeCheck n g=true↔BoardScope n g := by
  simp [scopeCheck,BoardScope,List.all_eq_true]

def denseRows (n : Nat) (g : Equations) : XORSAT.Dense.System :=
  g.map fun e=>⟨(List.range n).map (XORSAT.coefficient e.vars),e.rhs⟩

theorem dense_width (n : Nat) (g : Equations) : XORSAT.Dense.Width n (denseRows n g) := by
  intro r rm
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp rm
  simp

theorem dot_maps (ls : List Nat) (f a : Nat→Bool) :
    XORSAT.Dense.dot (ls.map f) (ls.map a)=(ls.map fun i=>f i*a i).sum := by
  induction ls with
  | nil => rfl
  | cons i ls ih => simp only [List.map_cons,XORSAT.Dense.dot,List.sum_cons,ih]

theorem coefficient_read (n : Nat) (vs : List Nat) (a : Nat→Bool) (scope : ∀ i∈vs,i<n) :
    ((List.range n).map fun i=>XORSAT.coefficient vs i*a i).sum=(vs.map a).sum := by
  induction vs with
  | nil => simp [XORSAT.coefficient]
  | cons v vs ih =>
    have hv := scope v List.mem_cons_self
    have tail := ih (fun i im=>scope i (List.mem_cons_of_mem _ im))
    simp only [XORSAT.coefficient,List.map_cons,List.sum_cons,add_mul] at tail ⊢
    rw [List.sum_map_add,tail]
    have one : ((List.range n).map fun i=>decide (v=i)*a i).sum=a v := by
      rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
      have h : (∑ i∈Finset.range n,decide (v=i)*a i)=(∑ i∈Finset.range n,if i=v then a v else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases eq : i=v
        · subst i; simp
        · simp [eq,Ne.symm eq]
      rw [h]
      simp [hv]
    rw [one]

theorem dense_row_read (n : Nat) (e : Eqn) (p : Point) (len : p.length=n)
    (scope : ∀ i∈e.vars,i<n) :
    XORSAT.Dense.dot ((List.range n).map (XORSAT.coefficient e.vars)) p=
      (e.vars.map (fun i=>p.getD i false)).sum := by
  have h := dot_maps (List.range n) (XORSAT.coefficient e.vars) (fun i=>p.getD i false)
  change XORSAT.Dense.dot ((List.range n).map (XORSAT.coefficient e.vars)) (normalize n p)=_ at h
  rw [normalize_self n p len] at h
  rw [h,coefficient_read n e.vars _ scope]

theorem dense_board_exact (n : Nat) (g : Equations) (p : Point) (len : p.length=n) (scope : BoardScope n g) :
    XORSAT.Dense.Holds (denseRows n g) p↔g.Holds (fun i=>p.getD i false) := by
  constructor
  · intro fit e em
    have h := fit _ (List.mem_map_of_mem em)
    change XORSAT.Dense.dot ((List.range n).map (XORSAT.coefficient e.vars)) p=e.rhs at h
    rw [dense_row_read n e p len (scope e em)] at h
    exact h
  · intro fit r rm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp rm
    change XORSAT.Dense.dot ((List.range n).map (XORSAT.coefficient e.vars)) p=e.rhs
    rw [dense_row_read n e p len (scope e em)]
    exact fit e em

theorem dense_board_satisfiable (n : Nat) (g : Equations) (scope : BoardScope n g) :
    XORSAT.Dense.Satisfiable n (denseRows n g)↔∃ a : Nat→Bool,g.Holds a := by
  constructor
  · rintro ⟨p,len,fit⟩
    exact ⟨fun i=>p.getD i false,(dense_board_exact n g p len scope).mp fit⟩
  · rintro ⟨a,fit⟩
    let p := (List.range n).map a
    have len : p.length=n := by simp [p]
    refine ⟨p,len,(dense_board_exact n g p len scope).mpr ?_⟩
    intro e em
    have h : (e.vars.map (fun i=>p.getD i false))=e.vars.map a := by
      apply List.map_congr_left
      intro i im
      exact List.getD_map_range _ false (scope e em i im)
    change (e.vars.map (fun i=>p.getD i false)).sum=e.rhs
    rw [h]
    exact fit e em

def boardChart (n : Nat) (g : Equations) : Option Data :=
  let F := denseRows n g
  if scopeCheck n g && XORSAT.Dense.decide ⟨n,F⟩ then some (chartRec n F) else none

theorem board_chart_some (n : Nat) (g : Equations) (c : Data) (hit : boardChart n g=some c) :
    ∀ p,p∈orbit n c.1 c.2↔p.length=n∧g.Holds (fun i=>p.getD i false) := by
  unfold boardChart at hit
  split at hit
  · rename_i yes
    have h := Bool.and_eq_true_iff.mp yes
    have scope := (scope_check_exact n g).mp h.1
    have sat := (XORSAT.Dense.decide_eq_true_iff _).mp h.2
    have eq := Option.some.inj hit
    subst c
    intro p
    rw [chart_rec_exact n _ (dense_width n g) sat.2]
    exact and_congr_right (fun len=>dense_board_exact n g p len scope)
  · contradiction

theorem board_chart_none (n : Nat) (g : Equations) (scope : BoardScope n g) :
    boardChart n g=none↔¬∃ a : Nat→Bool,g.Holds a := by
  rw [boardChart,(scope_check_exact n g).mpr scope]
  simp only [Bool.true_and]
  cases h : XORSAT.Dense.decide ⟨n,denseRows n g⟩
  · simp only [Bool.false_eq_true,ite_false,true_iff]
    intro a
    have sat := (dense_board_satisfiable n g scope).mpr a
    have yes := (XORSAT.Dense.decide_eq_true_iff _).mpr ⟨dense_width n g,sat⟩
    rw [h] at yes
    contradiction
  · simp only [ite_true,reduceCtorEq,false_iff,not_not]
    exact (dense_board_satisfiable n g scope).mp ((XORSAT.Dense.decide_eq_true_iff _).mp h).2

#print axioms dense_step_exact
#print axioms chart_rec_exact
#print axioms dense_board_exact
#print axioms dense_board_satisfiable
#print axioms board_chart_some
#print axioms board_chart_none

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit.Chart

