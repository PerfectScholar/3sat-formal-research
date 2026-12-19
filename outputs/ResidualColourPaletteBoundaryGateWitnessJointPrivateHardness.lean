import ResidualColourPaletteBoundaryGateWitnessJointPrivateNative
import ResidualPairEraseSemanticHardnessNative

/-! Even with one designated private row for each blocker, fixed pins,
empty binary background, and a satisfiable original formula, the exact
joint question can encode the entire guarded source. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Hardness

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build precedes path)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open PairEraseSemantic (guarded pack wire home guarded_at_zero guarded_sat_when_on)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool

def hardPivot : Pivot := ((2,false),(0,true),(1,true))

def left : Clause Nat := [(0,true),(2,true)]
def right : Clause Nat := [(1,true),(2,true)]
def hardPair : RowPair := (left,right)

def hardRows (f : CNF Nat) : CNF Nat := left :: right :: guarded f
def hardProblem (f : CNF Nat) : Problem := ([],hardRows f,hardPivot)
def original (f : CNF Nat) : CNF Nat := [(2,false),(0,false),(1,false)] :: hardRows f

private theorem guarded_support {f : CNF Nat} {r : Clause Nat} (hr : r ∈ guarded f)
    {t : Lit} (ht : t ∈ r) : t = (2,true) ∨ 3 ≤ t.1 := by
  obtain ⟨⟨source,i⟩,_,used⟩ := List.mem_flatMap.mp hr
  simp only [pack,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact .inl rfl
    · right; simp [PairEraseSemantic.lift,home]
    · right; simp [wire]
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · right; simp [wire]
    · right; simp [PairEraseSemantic.lift,home]
    · right; simp [PairEraseSemantic.lift,home]

private theorem guarded_noU {f : CNF Nat} {r : Clause Nat} (hr : r ∈ guarded f) :
    (0,true) ∉ r := by
  intro h
  rcases guarded_support hr h with eq | high
  · contradiction
  · simp at high

private theorem guarded_noV {f : CNF Nat} {r : Clause Nat} (hr : r ∈ guarded f) :
    (1,true) ∉ r := by
  intro h
  rcases guarded_support hr h with eq | high
  · contradiction
  · simp at high

private theorem guarded_noX {f : CNF Nat} {r : Clause Nat} (hr : r ∈ guarded f) :
    (2,false) ∉ r := by
  intro h
  rcases guarded_support hr h with eq | high
  · contradiction
  · simp at high

private theorem no_low_name {f : CNF Nat} {v : Nat} (low : v < 2) : v ∉ (guarded f).vars := by
  intro occurs
  obtain ⟨r,hr,sign,used⟩ := CNF.mem_vars.mp occurs
  rcases guarded_support hr used with eq | high
  · have same := congrArg Prod.fst eq
    omega
  · omega

theorem hard_outside (f : CNF Nat) :
    outside (original f) hardPivot.1 = hardRows f := by
  simp [outside,original,hardRows,hardPivot,left,right]
  exact fun _ hr => guarded_noX hr

theorem hard_replacement_incidence (f : CNF Nat) :
    hits (original f) ((0,false),hardPivot.1) = true ∧
    hits (original f) ((1,false),hardPivot.1) = true := by
  have onlyPivot {r : Clause Nat} (hr : r ∈ original f) (x : hardPivot.1 ∈ r) :
      r = [(2,false),(0,false),(1,false)] := by
    rcases List.mem_cons.mp hr with rfl | tail
    · rfl
    · have inOutside : r ∈ outside (original f) hardPivot.1 := by rwa [hard_outside]
      exact ((outside_exact.mp inOutside).2 x).elim
  constructor <;> apply hits_exact.mpr <;> intro r hr hx <;> rw [onlyPivot hr hx] <;> decide

theorem hard_blocker_sets (t : Lit) :
    (blocked (build []) ((0,false),hardPivot.1) t = true ↔ t = (0,true)) ∧
    (blocked (build []) ((1,false),hardPivot.1) t = true ↔ t = (1,true)) := by
  rw [show build ([] : CNF Nat) = (false,[]) by rfl]
  obtain ⟨v,b⟩ := t
  cases b <;> simp [blocked,conflict,hardPivot,precedes,path,
    PinSummary.ExteriorScope.GuardImplicationTable.read,Std.Sat.Literal.negate,Prod.mk.injEq]
  omega

theorem original_sat (f : CNF Nat) : (original f).Satisfiable := by
  refine ⟨fun n => n == 2,?_⟩
  simp [original,hardRows,left,right,CNF.eval_cons,Clause.eval_cons,Literal.eval,guarded_sat_when_on]

theorem hard_width (f : CNF Nat) : ∀ r ∈ hardRows f,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | later
  · decide
  · rcases List.mem_cons.mp later with rfl | tail
    · decide
    · obtain ⟨⟨src,i⟩,_,fromPack⟩ := List.mem_flatMap.mp tail
      simp only [pack,List.mem_cons,List.mem_nil_iff,or_false] at fromPack
      rcases fromPack with rfl | rfl <;> exact le_rfl

theorem hard_pairs (f : CNF Nat) : pairs (hardProblem f) = [hardPair] := by
  have noneLeft : (guarded f).filter (fun r => privateCandidate r (0,true) (1,true)) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ hr yes => guarded_noU hr (privateCandidate_exact.mp yes).1)
  have noneRight : (guarded f).filter (fun r => privateCandidate r (1,true) (0,true)) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ hr yes => guarded_noV hr (privateCandidate_exact.mp yes).1)
  have leftOnly : leftChoices (hardProblem f) = [left] := by
    change (left::right::guarded f).filter (fun r => privateCandidate r (0,true) (1,true)) = [left]
    rw [List.filter_cons_of_pos (by decide),List.filter_cons_of_neg (by decide),noneLeft]
  have rightOnly : rightChoices (hardProblem f) = [right] := by
    change (left::right::guarded f).filter (fun r => privateCandidate r (1,true) (0,true)) = [right]
    rw [List.filter_cons_of_neg (by decide),List.filter_cons_of_pos (by decide),noneRight]
  simp [pairs,leftOnly,rightOnly,hardPair]

private theorem empty_compatible {u v : Lit} (apart : u.1 ≠ v.1) :
    conflict (build [],u,v) = false := by
  have base : Binary ([] : CNF Nat) := by simp [Binary]
  apply (pair_compatible base u v).mpr
  refine ⟨fun n => if n = u.1 then u.2 else v.2,rfl,fun l hl => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl
  · simp
  · simp [Ne.symm apart]

private theorem hard_available {f : CNF Nat} {t : Lit} (high : 3 ≤ t.1) :
    permitted ((build [],hardRows f,hardPivot),hardPair) t = true := by
  apply permitted_exact.mpr
  refine ⟨?_,?_,empty_compatible ?_,empty_compatible ?_,empty_compatible ?_⟩
  · intro found
    change t ∈ left at found
    simp only [left,List.mem_cons,List.mem_nil_iff,or_false] at found
    rcases found with rfl | rfl <;> simp at high
  · intro found
    change t ∈ right at found
    simp only [right,List.mem_cons,List.mem_nil_iff,or_false] at found
    rcases found with rfl | rfl <;> simp at high
  · change 2 ≠ t.1
    omega
  · change 0 ≠ t.1
    omega
  · change 1 ≠ t.1
    omega

theorem hard_relaxation_passes (f : CNF Nat) :
    mayNeedBoth (build [],hardRows f,hardPivot) = true := by
  have both : conflict (build [],(0,true),(1,true)) = false := empty_compatible (by decide)
  change (!conflict (build [],(0,true),(1,true)) &&
    (((0,true) == (1,true)) || hasPrivatePair (build [],hardRows f,hardPivot))) = true
  simp only [both,Bool.not_false,Bool.true_and]
  apply Bool.or_eq_true_iff.mpr
  right
  apply hasPrivatePair_exact.mpr
  refine ⟨left,List.mem_cons_self,right,List.mem_cons_of_mem _ List.mem_cons_self,by decide,by decide,?_⟩
  intro row found
  rcases List.mem_cons.mp found with rfl | more
  · simp [service,left]
  · rcases List.mem_cons.mp more with rfl | guardedRow
    · simp [service,right]
    · obtain ⟨⟨source,i⟩,_,used⟩ := List.mem_flatMap.mp guardedRow
      simp only [pack,List.mem_cons,List.mem_nil_iff,or_false] at used
      obtain ⟨t,ht,high⟩ : ∃ t ∈ row,3 ≤ t.1 := by
        rcases used with rfl | rfl
        · exact ⟨(wire i,true),by simp,by simp [wire]⟩
        · exact ⟨(wire i,false),by simp,by simp [wire]⟩
      apply Bool.or_eq_true_iff.mpr
      exact .inr (List.any_eq_true.mpr ⟨t,ht,hard_available high⟩)

theorem hard_fixed_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Fixed (hardProblem f) hardPair ↔ f.Satisfiable := by
  constructor
  · rintro ⟨ps,cover,⟨a,_,pins⟩,_,_⟩
    have off : a 2 = false := pins _ List.mem_cons_self
    have guardedSat : (guarded f).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨l,atR,used⟩ := covers_exact.mp cover r
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,atR,pins _ (List.mem_cons_of_mem _ used)⟩
    exact ⟨a ∘ home,(guarded_at_zero shape _).mp ⟨a,off,rfl,guardedSat⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,off,_,typed⟩ := (guarded_at_zero shape a).mpr good
    let c := Function.update (Function.update b 0 true) 1 true
    have offC : c 2 = false := by simpa [c] using off
    have onU : c 0 = true := by simp [c]
    have onV : c 1 = true := by simp [c]
    have typedC : (guarded f).eval c = true := by
      have same : (guarded f).eval c = (guarded f).eval b := by
        apply CNF.eval_congr
        intro k used
        have n0 : k ≠ 0 := fun h => no_low_name (by decide : 0 < 2) (h ▸ used)
        have n1 : k ≠ 1 := fun h => no_low_name (by decide : 1 < 2) (h ▸ used)
        simp [c,n0,n1]
      rwa [same]
    have full : (hardRows f).eval c = true := by
      simp [hardRows,left,right,CNF.eval_cons,Clause.eval_cons,Literal.eval,onU,onV,typedC]
    let ps := (hardRows f).flatten.filter fun t => c t.1 == t.2
    have on {t : Lit} (ht : t ∈ ps) : c t.1 = t.2 := beq_iff_eq.mp (List.mem_filter.mp ht).2
    refine ⟨ps,covers_exact.mpr ?_,⟨c,rfl,?_⟩,⟨by show (0,true) ∈ left; decide,?_⟩,
      ⟨by show (1,true) ∈ right; decide,?_⟩⟩
    · intro r hr
      obtain ⟨t,there,fit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ hr)
      exact ⟨t,there,List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨r,hr,there⟩,beq_iff_eq.mpr fit⟩⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | kept
      · exact offC
      · exact on kept
    · intro l hl kept
      change l ∈ left at hl
      simp only [left,List.mem_cons,List.mem_nil_iff,or_false] at hl
      rcases hl with rfl | rfl
      · rfl
      · exact (Bool.false_ne_true (offC.symm.trans (on kept))).elim
    · intro l hl kept
      change l ∈ right at hl
      simp only [right,List.mem_cons,List.mem_nil_iff,or_false] at hl
      rcases hl with rfl | rfl
      · rfl
      · exact (Bool.false_ne_true (offC.symm.trans (on kept))).elim

theorem hard_joint_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ExistsJoint (hardProblem f) ↔ f.Satisfiable := by
  rw [joint_iff_pairs,hard_pairs]
  simp only [List.mem_singleton,exists_eq_left,hard_fixed_exact shape]

private theorem guarded_poly : ComputableInPolyTime guarded C C := by
  have outside := PairProjection.outsideRows_poly.comp (PairEraseSemantic.raw_poly.prod
    (const PairEraseSemantic.pair))
  exact outside.of_enc_eq (fun f => congrArg C (PairEraseSemantic.outsideRows_raw f).symm)

theorem hardProblem_poly : ComputableInPolyTime hardProblem C ProblemCode := by
  let rows := cons' (const left) (cons' (const right) guarded_poly)
  exact (const ([] : CNF Nat)).prod (rows.prod (const hardPivot))

def normalizedSource (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then f else PairEraseSemantic.emptyCube

def reduction (f : CNF Nat) : Problem × RowPair := (hardProblem (normalizedSource f),hardPair)

theorem normalized_shape (f : CNF Nat) : (normalizedSource f).IsExactThreeDistinct := by
  unfold normalizedSource
  split
  · rename_i h
    exact (EUThreeSAT.syntaxCheck_iff f).mp h
  · exact PairEraseSemantic.emptyCube_width

theorem reduction_poly : ComputableInPolyTime reduction C EntryCode := by
  let normal := EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const PairEraseSemantic.emptyCube)
  exact (hardProblem_poly.comp normal).prod (const hardPair)

theorem reduction_valid (f : CNF Nat) : valid (reduction f) = true := by
  apply valid_exact.mpr
  refine ⟨by simp [reduction,hardProblem,Binary],hard_width _,?_⟩
  simp [reduction,hard_pairs]

theorem normalized_exact (f : CNF Nat) : (normalizedSource f).Satisfiable ↔ f ∈ EUThreeSAT := by
  change (normalizedSource f).Satisfiable ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases h : EUThreeSAT.syntaxCheck f
  · have wrong : ¬ f.IsExactThreeDistinct := fun ok =>
      Bool.false_ne_true (h.symm.trans ((EUThreeSAT.syntaxCheck_iff f).mpr ok))
    simp [normalizedSource,h,wrong,PairEraseSemantic.emptyCube_unsat]
  · have well := (EUThreeSAT.syntaxCheck_iff f).mp h
    simp [normalizedSource,h,well]

theorem language_np_complete : NPComplete EntryCode Language := by
  have lower : PolyTimeReducible C EntryCode EUThreeSAT Language := by
    refine ⟨reduction,reduction_poly,fun f => ?_⟩
    change _ ↔ valid (reduction f) = true ∧ Fixed (hardProblem (normalizedSource f)) hardPair
    simp [reduction_valid,hard_fixed_exact (normalized_shape f),normalized_exact]
  exact ⟨language_upper.mem_NP ThreeSAT_npComplete.1,EUThreeSAT_npHard.trans lower⟩

theorem P_eq_NP_of_joint_decider (ask : Problem → Bool)
    (native : ComputableInPolyTime ask ProblemCode B)
    (correct : ∀ f, f.IsExactThreeDistinct → (ask (hardProblem f) = true ↔ ExistsJoint (hardProblem f)))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => ask (reduction f).1,
      native.comp ((fst ProblemCode PairCode).comp reduction_poly),fun f => ?_⟩
    have well := normalized_shape f
    exact ((correct _ well).trans ((hard_joint_exact well).trans (normalized_exact f))).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Hardness
