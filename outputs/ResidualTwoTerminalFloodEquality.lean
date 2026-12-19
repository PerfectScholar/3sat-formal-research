import ResidualTwoTerminalFactors

/-! Discover a two-terminal equality by combining at most two closed floods. -/
namespace CanonicalResidual.TwoTerminal

open Cslib.Logic.PL

def portRegions (k : Nat) (f : CNF Nat) (border : Ends) : List Names :=
  f.distinctVars.map (flood k f border)

theorem portRegions_length (k : Nat) (f : CNF Nat) (border : Ends) :
    (portRegions k f border).length = f.numVars := by simp [portRegions,CNF.length_distinctVars]

def rejectsPhase (k : Nat) (f : CNF Nat) (border : Ends) (inside : Names) (p : Bool × Bool) : Bool :=
  Probe.scan k (specification f border inside p.1 p.2)

def phaseOffer (k : Nat) (f : CNF Nat) (border : Ends) (inside : Names) (p : Bool × Bool) : Bool :=
  valid k f (border,inside) && !rejectsPhase k f border inside (false,false) &&
    !rejectsPhase k f border inside (true,true) && rejectsPhase k f border inside p

theorem phaseOffer_iff {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names} {p : Bool × Bool} :
    phaseOffer k f border inside p = true ↔
      Allowed f k border inside ∧ PhasePossible f border inside false false ∧
      PhasePossible f border inside true true ∧ ¬ PhasePossible f border inside p.1 p.2 := by
  have test (ok : Allowed f k border inside) (a b : Bool) :
      rejectsPhase k f border inside (a,b) = false ↔ PhasePossible f border inside a b :=
    (phasePossible_iff_scan_fails ok a b).symm
  simp only [phaseOffer,Bool.and_eq_true,Bool.not_eq_true',valid_iff,and_assoc]
  constructor
  · rintro ⟨ok,zero,one,no⟩
    exact ⟨ok,(test ok _ _).mp zero,(test ok _ _).mp one,fun yes => by
      rw [(test ok _ _).mpr yes] at no
      contradiction⟩
  · rintro ⟨ok,zero,one,no⟩
    refine ⟨ok,(test ok _ _).mpr zero,(test ok _ _).mpr one,?_⟩
    cases h : rejectsPhase k f border inside p with
    | false => exact (no ((test ok p.1 p.2).mp (by simpa only [Prod.eta] using h))).elim
    | true => rfl

def firstOffering (k : Nat) (f : CNF Nat) (border : Ends) (p : Bool × Bool) : Option Names :=
  (portRegions k f border).find? fun ns => phaseOffer k f border ns p

theorem firstOffering_pass {k : Nat} {f : CNF Nat} {border : Ends} {p : Bool × Bool} {inside : Names}
    (found : firstOffering k f border p = some inside) : phaseOffer k f border inside p = true :=
  List.find?_some (p := fun ns => phaseOffer k f border ns p) found

theorem firstOffering_exists {k : Nat} {f : CNF Nat} {border : Ends} {p : Bool × Bool} {inside : Names}
    (listed : inside ∈ portRegions k f border) (h : phaseOffer k f border inside p = true) :
    ∃ witness, firstOffering k f border p = some witness := by
  cases found : firstOffering k f border p with
  | none =>
    have absent := (List.find?_eq_none.mp found) inside listed
    simp [h] at absent
  | some witness => exact ⟨witness,rfl⟩

def joinOffers : Option Names → Option Names → Option Names
  | some first, some second => some (first ++ second)
  | _, _ => none

def recoverForPorts (k : Nat) (f : CNF Nat) (border : Ends) : Option Names :=
  joinOffers (firstOffering k f border (false,true)) (firstOffering k f border (true,false))

theorem recoverForPorts_spec {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (found : recoverForPorts k f border = some inside) :
    Allowed f (k+k) border inside ∧ ExactEquality f (border,inside) := by
  cases h₀ : firstOffering k f border (false,true) with
  | none => simp [recoverForPorts,h₀,joinOffers] at found
  | some u =>
    cases h₁ : firstOffering k f border (true,false) with
    | none => simp [recoverForPorts,h₀,h₁,joinOffers] at found
    | some v =>
      have shape : u ++ v = inside := by simpa [recoverForPorts,h₀,h₁,joinOffers] using found
      subst inside
      obtain ⟨uOK,uZero,uOne,uNo⟩ := phaseOffer_iff.mp (firstOffering_pass h₀)
      obtain ⟨vOK,vZero,vOne,vNo⟩ := phaseOffer_iff.mp (firstOffering_pass h₁)
      refine ⟨allowed_append uOK vOK,fun a b => ?_⟩
      change PhasePossible f border (u ++ v) a b ↔ a = b
      rw [phasePossible_append uOK.2.2.2.2.2.2]
      cases a <;> cases b <;> simp [uZero,vZero,uOne,vOne,uNo,vNo]

theorem recoverForPorts_complete {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (relation : ExactEquality f (border,inside)) :
    ∃ found, recoverForPorts k f border = some found := by
  have necessary (a b : Bool) (apart : a ≠ b) : ∃ chosen, firstOffering k f border (a,b) = some chosen := by
    have impossible : ¬ PhasePossible f border inside a b := fun yes => apart ((relation a b).mp yes)
    obtain ⟨seed,start,no⟩ : ∃ seed ∈ inside, ¬ PhasePossible f border (flood k f border seed) a b := by
      by_contra missing
      apply impossible
      apply (phasePossible_floods ok a b).mpr
      intro seed h
      by_contra no
      exact missing ⟨seed,h,no⟩
    have sub := flood_least (k := k) ok.2.2.2.2.2.2 start
    apply firstOffering_exists (List.mem_map_of_mem (ok.2.2.2.2.1 start))
    exact phaseOffer_iff.mpr ⟨flood_allowed ok start,
      phasePossible_subset sub ((relation false false).mpr rfl),
      phasePossible_subset sub ((relation true true).mpr rfl),no⟩
  obtain ⟨u,first⟩ := necessary false true (by decide)
  obtain ⟨v,second⟩ := necessary true false (by decide)
  exact ⟨u ++ v,by simp [recoverForPorts,first,second,joinOffers]⟩

def recoverByFlood (k : Nat) (f : CNF Nat) : List Region :=
  (endpointPairs f.distinctVars).flatMap fun b =>
    match recoverForPorts k f b with
    | none => []
    | some ns => [(b,ns)]

theorem mem_recoverByFlood {k : Nat} {f : CNF Nat} {q : Region} :
    q ∈ recoverByFlood k f ↔ q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars ∧
      recoverForPorts k f q.1 = some q.2 := by
  obtain ⟨⟨x,y⟩,inside⟩ := q
  have ports : ((x,y) : Ends) ∈ endpointPairs f.distinctVars ↔ x ∈ f.distinctVars ∧ y ∈ f.distinctVars := by
    simp [endpointPairs,List.mem_flatMap,List.mem_map]
  constructor
  · intro h
    obtain ⟨b,live,out⟩ := List.mem_flatMap.mp h
    cases found : recoverForPorts k f b with
    | none => simp [found] at out
    | some ns =>
      have same : (x,y) = b ∧ inside = ns := by simpa [found] using out
      obtain ⟨rfl,rfl⟩ := same
      exact ⟨(ports.mp live).1,(ports.mp live).2,found⟩
  · rintro ⟨xLive,yLive,found⟩
    exact List.mem_flatMap.mpr ⟨(x,y),ports.mpr ⟨xLive,yLive⟩,by simp [found]⟩

theorem flood_recovery_sound {k : Nat} {f : CNF Nat} {q : Region} (found : q ∈ recoverByFlood k f) :
    q ∈ recover (k+k) f := by
  obtain ⟨left,right,result⟩ := mem_recoverByFlood.mp found
  obtain ⟨ok,relation⟩ := recoverForPorts_spec result
  exact mem_recover.mpr ⟨left,right,ok,relation⟩

theorem flood_recovery_complete {k : Nat} {f : CNF Nat} {q : Region} (found : q ∈ recover k f) :
    ∃ inside, (q.1,inside) ∈ recoverByFlood k f := by
  obtain ⟨left,right,ok,relation⟩ := mem_recover.mp found
  obtain ⟨inside,out⟩ := recoverForPorts_complete ok relation
  exact ⟨inside,mem_recoverByFlood.mpr ⟨left,right,out⟩⟩

theorem flood_recovery_empty_of_no_layout {k : Nat} {f : CNF Nat}
    (empty : ∀ border inside, ¬ Allowed f k border inside) : recoverByFlood k f = [] := by
  by_contra nonempty
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨_,_,found⟩ := mem_recoverByFlood.mp hq
  cases h : firstOffering k f q.1 (false,true) with
  | none => simp [recoverForPorts,h,joinOffers] at found
  | some ns => exact empty q.1 ns (phaseOffer_iff.mp (firstOffering_pass h)).1

def shrinkByFlood (k : Nat) (f : CNF Nat) : CNF Nat :=
  match (recoverByFlood k f).head? with
  | none => f
  | some q => reduceAt (k+k) f q.1 q.2

theorem shrinkByFlood_sat (k : Nat) (f : CNF Nat) : (shrinkByFlood k f).Satisfiable ↔ f.Satisfiable := by
  cases h : (recoverByFlood k f).head? with
  | none => simp [shrinkByFlood,h]
  | some q =>
    have found := flood_recovery_sound (List.mem_of_head? h)
    simpa only [shrinkByFlood,h] using reduceAt_sat (mem_recover.mp found).2.2.1

theorem shrinkByFlood_decreases {k : Nat} {f : CNF Nat} {q : Region} (seen : q ∈ recover k f) :
    (shrinkByFlood k f).numVars < f.numVars := by
  obtain ⟨inside,listed⟩ := flood_recovery_complete seen
  cases h : (recoverByFlood k f).head? with
  | none => simp [List.head?_eq_none_iff.mp h] at listed
  | some r =>
    have found := flood_recovery_sound (List.mem_of_head? h)
    obtain ⟨left,right,ok,_⟩ := mem_recover.mp found
    simpa only [shrinkByFlood,h] using reduce_decreases ok left right

private def splitEquality : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)],
   [(0,false),(1,true),(3,true)],[(0,false),(1,true),(3,false)]]

theorem single_flood_can_miss_equality :
    ((portRegions 1 splitEquality (0,1)).any
      (fun inside => equalityRegion 1 splitEquality ((0,1),inside))) = false ∧
    recoverForPorts 1 splitEquality (0,1) = some [2,3] := by decide

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.flood_recovery_sound
#print axioms CanonicalResidual.TwoTerminal.flood_recovery_complete
#print axioms CanonicalResidual.TwoTerminal.shrinkByFlood_decreases
