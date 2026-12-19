import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCentered

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open Gram (Vector)
open Iteration (Feasible evalInteger evalInteger_exact)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 2200000

abbrev Report := TallyRow×Plan
abbrev Reports := List Report

def names (rs : Reports) : List Nat := rs.flatMap fun p=>TallyProject.names p.1.1

def origin (rs : Reports) : Nat := (names rs).sum+1

theorem origin_fresh (rs : Reports) (p : Report) (pm : p∈rs) (v : Nat) (vm : v∈TallyProject.names p.1.1) :
    v≠origin rs := by
  have bound : v≤(names rs).sum := List.le_sum_of_mem (List.mem_flatMap.mpr ⟨p,pm,vm⟩ : v∈names rs)
  exact Nat.ne_of_lt (Nat.lt_succ_of_le bound)

def decode (h : Nat) (a : Nat→Bool) (v : Nat) : Bool := a v==a h

def lift (h : Nat) (a : Nat→Bool) (v : Nat) : Bool := if v=h then true else a v

theorem lift_read (rs : Reports) (p : Report) (pm : p∈rs) (a : Nat→Bool) :
    Gram.read (decode (origin rs) (lift (origin rs) a)) p.1.1=Gram.read a p.1.1 := by
  apply TallyProject.read_agree
  intro w wm
  have away := origin_fresh rs p pm w.1 (List.mem_map_of_mem wm)
  unfold decode lift
  simp [away]

theorem spin_decode (h : Nat) (a : Nat→Bool) (v : Nat) :
    Gram.spinVal (decode h a v)=Gram.spinVal (a h)*Gram.spinVal (a v) := by
  cases hh : a h <;> cases hv : a v <;> simp [decode,Gram.spinVal,hh,hv]

theorem decoded_read (h : Nat) (a : Nat→Bool) (v : Vector) :
    Gram.read (decode h a) v=Gram.spinVal (a h)*Gram.read a v := by
  induction v with
  | nil => simp [Gram.read]
  | cons x xs ih =>
    change Gram.entryValue (decode h a) x+Gram.read (decode h a) xs=
      Gram.spinVal (a h)*(Gram.entryValue a x+Gram.read a xs)
    rw [ih]
    unfold Gram.entryValue
    rw [spin_decode]
    ring

def shifted (h : Nat) (r : TallyRow) (p : Plan) : Vector :=
  (r.1.map fun w=>(w.1,2*w.2))++[(h,-center p)]

theorem scaled_read (a : Nat→Bool) (v : Vector) :
    Gram.read a (v.map fun w=>(w.1,2*w.2))=2*Gram.read a v := by
  induction v with
  | nil => simp [Gram.read]
  | cons w ws ih =>
    change Gram.entryValue a (w.1,2*w.2)+Gram.read a (ws.map fun w=>(w.1,2*w.2))=
      2*(Gram.entryValue a w+Gram.read a ws)
    rw [ih]
    unfold Gram.entryValue
    ring

theorem shifted_read (h : Nat) (r : TallyRow) (p : Plan) (a : Nat→Bool) :
    Gram.read a (shifted h r p)=Gram.spinVal (a h)*(2*Gram.read (decode h a) r.1-center p) := by
  have split : Gram.read a (shifted h r p)=2*Gram.read a r.1-center p*Gram.spinVal (a h) := by
    unfold shifted Gram.read
    rw [List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change Gram.read a (r.1.map fun w=>(w.1,2*w.2))+Gram.entryValue a (h,-center p)=_
    rw [scaled_read]
    change 2*Gram.read a r.1+(-center p)*Gram.spinVal (a h)=2*Gram.read a r.1-center p*Gram.spinVal (a h)
    ring
  rw [split,decoded_read]
  cases a h <;> simp [Gram.spinVal]
  ring

def edges (h : Nat) (p : Report) : List Coupling :=
  (Gram.interactions (shifted h p.1 p.2)).map fun e=>(e.1,signedValue (negative p.2) e.2)

def diag (h : Nat) (p : Report) : Int := signedValue (negative p.2) (Gram.diagonal (shifted h p.1 p.2))

theorem signed_edges_read (b : Bool) (es : List Coupling) (a : Nat→Bool) :
    evalInteger (es.map fun e=>(e.1,signedValue b e.2)) a=signedValue b (evalInteger es a) := by
  induction es with
  | nil => cases b <;> rfl
  | cons e es ih =>
    change intSpin (a e.1.1==a e.1.2) (signedValue b e.2)+
      evalInteger (es.map fun e=>(e.1,signedValue b e.2)) a=
      signedValue b (intSpin (a e.1.1==a e.1.2) e.2+evalInteger es a)
    rw [ih]
    cases b <;> cases (a e.1.1==a e.1.2) <;> simp [signedValue,intSpin] <;> ring

theorem report_read (h : Nat) (p : Report) (a : Nat→Bool) :
    evalInteger (edges h p) a+diag h p=cost p.2 (Gram.read (decode h a) p.1.1) := by
  have base := Gram.vector_square a (shifted h p.1 p.2)
  rw [shifted_read] at base
  unfold edges diag cost score
  rw [signed_edges_read]
  cases b : negative p.2 <;> cases hh : a h <;>
    simp [signedValue,Gram.spinVal,hh] at base ⊢ <;> linarith

def totalCost (ps : Reports) (a : Nat→Bool) : Int := (ps.map fun p=>cost p.2 (Gram.read a p.1.1)).sum

def totalLimit (ps : Reports) : Int := (ps.map fun p=>ceiling p.2).sum

def totalDiag (h : Nat) (ps : Reports) : Int := (ps.map (diag h)).sum

def totalEdges (h : Nat) (ps : Reports) : List Coupling := ps.flatMap (edges h)

def raw (ps : Reports) : Energy :=
  let h := origin ps
  (totalLimit ps-totalDiag h ps,totalEdges h ps)

theorem total_read (h : Nat) (ps : Reports) (a : Nat→Bool) :
    evalInteger (totalEdges h ps) a+totalDiag h ps=totalCost ps (decode h a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := report_read h p a
    have append (xs ys : List Coupling) : evalInteger (xs++ys) a=evalInteger xs a+evalInteger ys a := by
      simp [evalInteger,List.map_append,List.sum_append]
    change evalInteger (edges h p++totalEdges h ps) a+(diag h p+totalDiag h ps)=
      cost p.2 (Gram.read (decode h a) p.1.1)+totalCost ps (decode h a)
    rw [append]
    omega

theorem raw_exact (ps : Reports) (a : Nat→Bool) :
    energyCost a (raw ps).2≤((raw ps).1:ℚ)↔totalCost ps (decode (origin ps) a)≤totalLimit ps := by
  rw [←evalInteger_exact]
  have eq := total_read (origin ps) ps a
  change (evalInteger (totalEdges (origin ps) ps) a:ℚ)≤((totalLimit ps-totalDiag (origin ps) ps:Int):ℚ)↔_
  exact_mod_cast (show evalInteger (totalEdges (origin ps) ps) a≤totalLimit ps-totalDiag (origin ps) ps↔_ by omega)

def reports (cap : Nat) (s : TallyState) : Reports := s.2.map fun r=>(r,profile cap r)

theorem report_facts (cap : Nat) (s : TallyState) (valid : ValidState cap s) (p : Report) (pm : p∈reports cap s) :
    Facts p.1 p.2 := by
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm
  exact profile_facts cap r (valid r rm)

theorem model_live (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a) :
    (reports cap s).all (fun p=>live p.2)=true := by
  apply List.all_eq_true.mpr
  intro p pm
  have source : p.1∈s.2 := by obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm; exact rm
  exact ((report_facts cap s valid p pm).1 a (fit.2 p.1 source)).1

theorem raw_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (fit : ∃ a,Direction.Models s a) :
    Feasible (raw (reports cap s)) := by
  obtain ⟨a,ha⟩ := fit
  let ps := reports cap s
  let h := origin ps
  refine ⟨lift h a,(raw_exact ps (lift h a)).mpr ?_⟩
  unfold totalCost totalLimit
  apply List.sum_le_sum
  intro p pm
  have source : p.1∈s.2 := by obtain ⟨r,rm,rfl⟩ := List.mem_map.mp pm; exact rm
  have facts := report_facts cap s valid p pm
  rw [lift_read ps p pm]
  exact (facts.1 a (ha.2 p.1 source)).2

theorem total_tight (ps : Reports) (a : Nat→Bool) (facts : ∀ p∈ps,Facts p.1 p.2)
    (all : ∀ p∈ps,tight p.2=true) (small : totalCost ps a≤totalLimit ps) :
    ∀ p∈ps,Direction.Holds a p.1 := by
  induction ps with
  | nil => intro p pm; contradiction
  | cons p ps ih =>
    have head := (facts p List.mem_cons_self).2.1 (all p List.mem_cons_self) a
    have ff : ∀ p∈ps,Facts p.1 p.2 := fun q qm=>facts q (List.mem_cons_of_mem _ qm)
    have aa : ∀ p∈ps,tight p.2=true := fun q qm=>all q (List.mem_cons_of_mem _ qm)
    have tail : totalLimit ps≤totalCost ps a := by
      unfold totalLimit totalCost
      apply List.sum_le_sum
      intro q qm
      exact ((ff q qm).2.1 (aa q qm) a).1
    change cost p.2 (Gram.read a p.1.1)+totalCost ps a≤ceiling p.2+totalLimit ps at small
    have same : cost p.2 (Gram.read a p.1.1)=ceiling p.2 := by omega
    intro q qm
    rcases List.mem_cons.mp qm with rfl|rest
    · exact head.2 same
    · exact ih ff aa (by omega) q rest

theorem raw_complete (cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (empty : s.1=[]) (all : (reports cap s).all (fun p=>tight p.2)=true)
    (fit : Feasible (raw (reports cap s))) : ∃ a,Direction.Models s a := by
  obtain ⟨b,hb⟩ := fit
  let ps := reports cap s
  let a := decode (origin ps) b
  have rows := total_tight ps a (report_facts cap s valid) (fun p pm=>List.all_eq_true.mp all p pm)
    ((raw_exact ps b).mp hb)
  refine ⟨a,?_,?_⟩
  · rw [empty]
    intro e em
    exact False.elim (List.not_mem_nil em)
  · intro r rm
    exact rows (r,profile cap r) (List.mem_map_of_mem rm)

def compiled (ps : Reports) : Energy := Budget.normalize (raw ps)

theorem compiled_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (fit : ∃ a,Direction.Models s a) :
    Feasible (compiled (reports cap s)) :=
  ⟨(raw_sound cap s valid fit).choose,(Budget.normalize_exact _ _).mpr (raw_sound cap s valid fit).choose_spec⟩

theorem compiled_complete (cap : Nat) (s : TallyState) (valid : ValidState cap s)
    (empty : s.1=[]) (all : (reports cap s).all (fun p=>tight p.2)=true)
    (fit : Feasible (compiled (reports cap s))) : ∃ a,Direction.Models s a :=
  raw_complete cap s valid empty all ⟨fit.choose,(Budget.normalize_exact _ _).mp fit.choose_spec⟩

#print axioms shifted_read
#print axioms report_read
#print axioms raw_exact
#print axioms raw_sound
#print axioms total_tight
#print axioms raw_complete
#print axioms compiled_sound
#print axioms compiled_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered
