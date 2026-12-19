import ResidualNAEQuadraticSignedBalanceBoundaryProjectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryRewrite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances)
open TwoTerminal (Names)
open BoundaryAgreement (Valid support)
open BoundaryProjection (OptionSat)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Rule := Balances→Option Balances

def Allows (root : Nat) (ports : Names) (pattern : Nat→Bool) (rs : Balances) : Prop :=
  ∃ a : Nat→Bool,HoldsBalances a rs ∧ BoundaryAgreement.Agrees root ports pattern a

def OptionAllows (root : Nat) (ports : Names) (pattern : Nat→Bool) (rs : Option Balances) : Prop :=
  match rs with
  | none => False
  | some out => Allows root ports pattern out

/-- Local elimination preserves the interface relation and does not
introduce names outside the old support and the interface. -/
structure Good (root : Nat) (ports : Names) (run : Rule) : Prop where
  exact : ∀ rs pattern,pattern root=false→
    (OptionAllows root ports pattern (run rs)↔Allows root ports pattern rs)
  support : ∀ rs out,run rs=some out→∀ x∈support out,x∉ports→x∈support rs

def reports (run : Rule) (ps : List Balances) : List (Option Balances) := ps.map run

def rewritten (run : Rule) (ps : List Balances) : Option (List Balances) :=
  let xs := reports run ps
  if xs.all Option.isSome then some (xs.map (fun x=>x.getD [])) else none

theorem rewritten_some (run : Rule) (ps outs : List Balances)
    (hit : rewritten run ps=some outs) :
    (∀ q∈ps,∃ out∈outs,run q=some out) ∧ (∀ out∈outs,∃ q∈ps,run q=some out) := by
  by_cases all : (reports run ps).all Option.isSome=true
  · have eq : (reports run ps).map (fun x=>x.getD [])=outs := by simpa [rewritten,all] using hit
    subst outs
    constructor
    · intro q qm
      have live := List.all_eq_true.mp all _ (List.mem_map_of_mem qm)
      cases h : run q with
      | none => simp [h] at live
      | some out => exact ⟨out,List.mem_map.mpr ⟨some out,List.mem_map.mpr ⟨q,qm,h⟩,rfl⟩,rfl⟩
    · intro out om
      obtain ⟨x,xm,eq⟩ := List.mem_map.mp om
      obtain ⟨q,qm,h⟩ := List.mem_map.mp xm
      cases x with
      | none => have live := List.all_eq_true.mp all _ xm; simp at live
      | some y =>
        have eq' : y=out := eq
        exact ⟨q,qm,h.trans (congrArg some eq')⟩
  · simp [rewritten,all] at hit

theorem rewritten_failure (run : Rule) (ps : List Balances) (hit : rewritten run ps=none) :
    ∃ q∈ps,run q=none := by
  have notAll : (reports run ps).all Option.isSome=false := by
    cases h : (reports run ps).all Option.isSome
    · rfl
    · simp [rewritten,h] at hit
  by_contra no
  have all : (reports run ps).all Option.isSome=true := by
    apply List.all_eq_true.mpr
    intro x xm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp xm
    cases h : run q
    · exact (no ⟨q,qm,h⟩).elim
    · rfl
  rw [all] at notAll
  contradiction

theorem rewritten_valid {root : Nat} {ports : Names} {run : Rule}
    (good : Good root ports run) (rs : Balances) (ps outs : List Balances) (valid : Valid rs ps ports)
    (hit : rewritten run ps=some outs) : Valid outs.flatten outs ports := by
  refine ⟨fun _=>List.mem_flatten,?_⟩
  intro u um v vm x xu xv off
  have origin := (rewritten_some run ps outs hit).2
  obtain ⟨a,am,ha⟩ := origin u um
  obtain ⟨b,bm,hb⟩ := origin v vm
  have inA := good.support a u ha x xu off
  have inB := good.support b v hb x xv off
  have eq := valid.apart a am b bm x inA inB off
  rw [eq,hb] at ha
  exact (Option.some.inj ha).symm

theorem rewritten_relation {root : Nat} {ports : Names} {run : Rule}
    (good : Good root ports run) (rootIn : root∈ports) (rs : Balances) (ps outs : List Balances)
    (valid : Valid rs ps ports) (hit : rewritten run ps=some outs)
    (pattern : Nat→Bool) (rootZero : pattern root=false) :
    Allows root ports pattern outs.flatten↔Allows root ports pattern rs := by
  rw [Allows,BoundaryAgreement.boundary_exact outs.flatten outs ports
    (rewritten_valid good rs ps outs valid hit) root rootIn pattern rootZero,
    Allows,BoundaryAgreement.boundary_exact rs ps ports valid root rootIn pattern rootZero]
  obtain ⟨forward,backward⟩ := rewritten_some run ps outs hit
  constructor
  · intro all q qm
    obtain ⟨o,om,h⟩ := forward q qm
    have eq := good.exact q pattern rootZero
    rw [h] at eq
    exact eq.mp (all o om)
  · intro all o om
    obtain ⟨q,qm,h⟩ := backward o om
    have eq := good.exact q pattern rootZero
    rw [h] at eq
    exact eq.mpr (all q qm)

def rewrite (run : Rule) (ports : Names) (rs : Balances) : Option Balances :=
  (rewritten run (BoundaryDiscover.split ports rs)).map List.flatten

theorem rewrite_relation {root : Nat} {ports : Names} {run : Rule}
    (good : Good root ports run) (rootIn : root∈ports) (rs : Balances)
    (pattern : Nat→Bool) (rootZero : pattern root=false) :
    OptionAllows root ports pattern (rewrite run ports rs)↔Allows root ports pattern rs := by
  let ps := BoundaryDiscover.split ports rs
  have valid := BoundaryDiscover.valid ports rs
  cases h : rewritten run ps with
  | none =>
    obtain ⟨q,qm,hq⟩ := rewritten_failure run ps h
    have no := good.exact q pattern rootZero
    rw [hq] at no
    constructor
    · simp [rewrite,ps,h,OptionAllows]
    · rintro ⟨a,fit,agree⟩
      have localFit : Allows root ports pattern q :=
        ⟨a,fun r rm=>fit r ((BoundaryDiscover.piece_sublist ports rs qm).subset rm),agree⟩
      exact (no.mpr localFit).elim
  | some outs =>
    simpa [rewrite,ps,h,OptionAllows] using rewritten_relation good rootIn rs ps outs valid h pattern rootZero

theorem rewrite_exact {root : Nat} {ports : Names} {run : Rule}
    (good : Good root ports run) (rootIn : root∈ports) (rs : Balances) :
    OptionSat (rewrite run ports rs)↔∃ a : Nat→Bool,HoldsBalances a rs := by
  have rel (a : Nat→Bool) := rewrite_relation good rootIn rs (Articulation.normalize root a)
    (Articulation.normalize_at root a)
  cases out : rewrite run ports rs with
  | none =>
    simp only [OptionSat,false_iff]
    rintro ⟨a,fit⟩
    have no := (rel a).mpr ⟨a,fit,fun _ _=>rfl⟩
    rw [out] at no
    exact no.elim
  | some q =>
    constructor
    · rintro ⟨a,fit⟩
      have h : OptionAllows root ports (Articulation.normalize root a) (rewrite run ports rs) := by
        rw [out]
        exact ⟨a,fit,fun _ _=>rfl⟩
      obtain ⟨b,yes,_⟩ := (rel a).mp h
      exact ⟨b,yes⟩
    · rintro ⟨a,fit⟩
      have h := (rel a).mpr ⟨a,fit,fun _ _=>rfl⟩
      rw [out] at h
      obtain ⟨b,yes,_⟩ := h
      exact ⟨b,yes⟩

theorem rewritten_mass (run : Rule) (ps outs : List Balances)
    (hit : rewritten run ps=some outs) (count : ∀ q∈ps,∀ out,run q=some out→ out.length≤q.length) :
    Articulation.mass outs≤Articulation.mass ps := by
  by_cases all : (reports run ps).all Option.isSome=true
  · have eq : (reports run ps).map (fun x=>x.getD [])=outs := by simpa [rewritten,all] using hit
    rw [←eq,Articulation.mass,Articulation.mass,reports,List.map_map,List.map_map]
    apply List.sum_le_sum
    intro q qm
    change ((run q).getD []).length≤q.length
    cases h : run q with
    | none => simp
    | some out => exact count q qm out h
  · simp [rewritten,all] at hit

theorem rewrite_some (run : Rule) (ports : Names) (rs out : Balances) (hit : rewrite run ports rs=some out) :
    ∃ outs,rewritten run (BoundaryDiscover.split ports rs)=some outs ∧ out=outs.flatten := by
  cases h : rewritten run (BoundaryDiscover.split ports rs) with
  | none => simp [rewrite,h] at hit
  | some outs => exact ⟨outs,rfl,by simpa [rewrite,h] using hit.symm⟩

theorem rewrite_count (run : Rule) (ports : Names) (rs out : Balances)
    (count : ∀ q z,run q=some z→z.length≤q.length) (hit : rewrite run ports rs=some out) :
    out.length≤rs.length := by
  obtain ⟨outs,report,eq⟩ := rewrite_some run ports rs out hit
  subst out
  rw [List.length_flatten]
  exact (rewritten_mass run _ outs report (fun q _ z h=>count q z h)).trans (BoundaryDiscover.split_mass ports rs)

theorem rewrite_row (run : Rule) (ports : Names) (rs out : Balances) (hit : rewrite run ports rs=some out)
    {r : Vertices} (rm : r∈out) :
    ∃ p∈BoundaryDiscover.split ports rs,∃ o,run p=some o ∧ r∈o := by
  obtain ⟨outs,report,eq⟩ := rewrite_some run ports rs out hit
  rw [eq] at rm
  obtain ⟨o,om,ro⟩ := List.mem_flatten.mp rm
  obtain ⟨q,qm,h⟩ := (rewritten_some run _ outs report).2 o om
  exact ⟨q,qm,o,h,ro⟩

private abbrev B := encBool
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev O := encOption RS
private abbrev Os := encList O

theorem rewrite_reports_poly {A : Type} (E : A ↪ List Bool) (run : A→Rule)
    (native : ComputableInPolyTime (fun p : A×Balances=>run p.1 p.2) (encPair E RS) O) :
    ComputableInPolyTime (fun p : A×List Balances=>rewritten (run p.1) p.2) (encPair E P) (encOption P) := by
  let reports' := mapWithInput (f:=fun (p : A×List Balances) r=>run p.1 r) (snd E P)
    (native.comp ((fst (encPair E P) RS).fst'.prod (snd (encPair E P) RS)))
  let all := allWithInput (test:=fun (_ : List (Option Balances)) a=>a.isSome)
    (id' (encIn:=Os)) (optionIsSome (snd Os O))
  let gather := map (optionGetDWithInput (id' (encIn:=O)) (const (encOut:=RS) []))
  exact (all.ite ((optionSome P).comp gather) (const none)).comp reports'

#print axioms rewritten_relation
#print axioms rewrite_exact
#print axioms rewrite_count
#print axioms rewrite_row
#print axioms rewrite_reports_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryRewrite
