import ResidualGuardedParityDelayedSyndromeCNFTableRoute
import ResidualGuardedParityDelayedSyndromeMissingPoint

/-! The first period quotient of a clause-copy encoding keeps exactly copy consistency. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open Cslib.Logic.PL Cslib.Complexity
open Periods (linear)

theorem link_in_encoding {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx)
    {l : Literal Nat} (hl : l ∈ p.1) : link p.2 l.1 ∈ (encode f).1 :=
  List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hl⟩

theorem base_link_value {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx)
    {l : Literal Nat} (hl : l ∈ p.1) (a : Assignment) :
    value (baseFactor f).1 (link p.2 l.1) a = a (master l.1) := by
  have main : master l.1 ∈ (baseFactor f).1 := List.mem_map_of_mem
    (List.mem_flatMap.mpr ⟨p.1,List.fst_mem_of_mem_zipIdx hp,List.mem_map_of_mem hl⟩)
  have off : copy p.2 l.1 ∉ (baseFactor f).1 := by
    intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    change 2*v = 2*Nat.pair p.2 l.1+1 at eq
    omega
  simp [value,restrict,link,main,off]

theorem clause_link_value (p : Clause Nat × Nat) (i v : Nat) (a : Assignment) :
    value (clauseFactor p).1 (link i v) a = if copy i v ∈ (clauseFactor p).1 then a (copy i v) else 0 := by
  have off : master v ∉ (clauseFactor p).1 := by
    intro h
    obtain ⟨l,_,eq⟩ := List.mem_map.mp h
    change 2*Nat.pair p.2 l.1+1 = 2*v at eq
    omega
  by_cases used : copy i v ∈ (clauseFactor p).1 <;> simp [value,restrict,link,off,used]

theorem encoded_clause_separates {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) :
    SeparatesScope (encode f).1 (clauseFactor p) := by
  intro a b equal v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (link_in_encoding hp hl)
  have row : (link p.2 l.1,j) ∈ (encode f).1.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj,e])
  have seen := equal _ row
  have included : copy p.2 l.1 ∈ (clauseFactor p).1 := List.mem_map_of_mem hl
  simpa only [clause_link_value,ite_eq_left included] using seen

theorem clause_rigid_of_separates (G : Equations) (p : Clause Nat × Nat)
    (inhabited : p.1 ≠ []) {b : Bool} (signed : ∀ l ∈ p.1, l.2 = b)
    (separates : SeparatesScope G (clauseFactor p)) : Rigid G (clauseFactor p) := by
  apply rigid_of_missing_point G (clauseFactor p) (fun _ => !b) separates
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil p.1 inhabited
    exact ⟨fun _ => b,(clauseFactor_exact ..).mpr ⟨l,hl,(signed l hl).symm⟩⟩
  · intro a
    rw [clauseFactor_exact]
    have polarity (x : Bool) : x = b ↔ x ≠ !b := by cases x <;> cases b <;> decide
    constructor
    · rintro ⟨l,hl,value⟩
      exact ⟨_,List.mem_map_of_mem hl,(polarity _).mp (value.trans (signed l hl))⟩
    · rintro ⟨w,hw,other⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
      exact ⟨l,hl,((polarity _).mpr other).trans (signed l hl).symm⟩

theorem encoded_clause_rigid {f : CNF Nat} (shape : ConsequenceClosure.UniformTernary f)
    {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) : Rigid (encode f).1 (clauseFactor p) := by
  obtain ⟨wide,_,b,signed⟩ := shape _ (List.fst_mem_of_mem_zipIdx hp)
  exact clause_rigid_of_separates _ p (by intro nil; rw [nil] at wide; cases wide)
    signed (encoded_clause_separates hp)

def CopyConsistent (f : CNF Nat) (a : Assignment) : Prop :=
  ∃ source : Assignment, ∀ p ∈ f.zipIdx, ∀ l ∈ p.1, a (copy p.2 l.1) = source l.1

theorem copyConsistent_of_guard {f : CNF Nat} {a : Assignment} (model : (encode f).1.Holds a) :
    CopyConsistent f a :=
  ⟨a ∘ master,fun _ hp _ hl => ((link_exact ..).mp (model _ (link_in_encoding hp hl))).symm⟩

private theorem shiftSum_only_base (f : CNF Nat) (s : Periods.Signatures) (j : Nat)
    (zero : ∀ p ∈ (f.zipIdx.map clauseFactor).zipIdx 1, s p.2 j = 0) :
    Periods.shiftSum (encode f).2 0 j s = s 0 j := by
  change s 0 j + (((f.zipIdx.map clauseFactor).zipIdx 1).map fun p => s p.2 j).sum = _
  rw [List.map_congr_left zero]
  simp

theorem encoded_semantic_recovers (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (a : Assignment) (s : Periods.Signatures)
    (shifted : Periods.shiftedGuard (encode f).1 (encode f).2 a s)
    (moves : ∀ p ∈ (encode f).2.zipIdx, Moves (encode f).1 p.1 (s p.2)) :
    CopyConsistent f a := by
  let pack := encode f
  have tailZero (p : Factor × Nat) (hp : p ∈ (f.zipIdx.map clauseFactor).zipIdx 1)
      (q : Eqn × Nat) (hq : q ∈ pack.1.zipIdx) : s p.2 q.2 = 0 := by
    obtain ⟨g,j⟩ := p
    obtain ⟨part,inSource,equal⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hp)
    change clauseFactor part = g at equal
    subst g
    exact encoded_clause_rigid shape inSource (s j) (moves _ (List.mem_cons_of_mem _ hp)) q hq
  have zeroLocal : Local (baseFactor f) (fun _ => 0) :=
    ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
  obtain ⟨b,_,base⟩ := moves (baseFactor f,0) List.mem_cons_self _ zeroLocal
  refine ⟨fun v => a (master v) + b (master v),fun p hp l hl => ?_⟩
  obtain ⟨j,hj,which⟩ := List.mem_iff_getElem.mp (link_in_encoding hp hl)
  have row : (link p.2 l.1,j) ∈ pack.1.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj,which])
  have only := shiftSum_only_base f s j (fun q hq => tailZero q hq _ row)
  have baseShift : b (master l.1) = s 0 j := by
    simpa only [base_link_value hp hl,zero_add] using base _ row
  have together := shifted _ row
  simp only [linear,link,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at together
  rw [only,← baseShift] at together
  have recover (x y z : Bool) : x + y + z = false → y = x + z := by
    cases x <;> cases y <;> cases z <;> decide
  exact recover _ _ _ together

theorem encoded_saturate_copyConsistent (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (a : Assignment) : (Periods.saturate (encode f).1 (encode f).2).Holds a ↔ CopyConsistent f a := by
  let pack := encode f
  rw [Periods.saturate_models]
  constructor
  · rintro ⟨s,_,shifted,moves⟩
    exact encoded_semantic_recovers f shape a s shifted (fun p hp => localShift_moves (moves p hp))
  · rintro ⟨source,consistent⟩
    let delta : Assignment := fun v => a v + source (v/2)
    let signal : Periods.Signatures := fun i j =>
      if i=0 then value (baseFactor f).1 (pack.1[j]?.getD ⟨[],false⟩) delta else 0
    let move : Periods.Shifts := fun i _ => if i=0 then delta else fun _ => 0
    have baseSignal (q : Eqn × Nat) (hq : q ∈ pack.1.zipIdx) :
        signal 0 q.2 = value (baseFactor f).1 q.1 delta := by
      simp [signal,List.mem_zipIdx_iff_getElem?.mp hq]
    have tailZero (p : Factor × Nat) (hp : p ∈ (f.zipIdx.map clauseFactor).zipIdx 1) :
        p.2 ≠ 0 := by
      have positive := List.le_snd_of_mem_zipIdx hp
      omega
    refine ⟨signal,move,?_,?_⟩
    · intro q hq
      have sum := shiftSum_only_base f signal q.2
        (fun p hp => ite_eq_right (tailZero p hp))
      rw [sum,baseSignal q hq]
      obtain ⟨p,hp,l,hl,eq⟩ := encoded_link f (List.fst_mem_of_mem_zipIdx hq)
      rw [eq,base_link_value hp hl]
      simp only [linear,link,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [consistent p hp l hl]
      have idx : master l.1 / 2 = l.1 := by change (2*l.1)/2=l.1; omega
      simp only [delta,idx]
      cases a (master l.1) <;> cases source l.1 <;> decide
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | tail
      · intro F hF
        obtain rfl := List.mem_singleton.mp hF
        refine ⟨by simp [Periods.homogeneous],fun q hq => ?_⟩
        simp only [baseSignal q hq,move,ite_true]
      · have outside := tailZero p tail
        intro F _
        constructor
        · simp [Periods.homogeneous,move,outside,linear]
        · intro q _
          simp [move,signal,outside,value]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encoded_saturate_copyConsistent
