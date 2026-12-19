import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateMinorityCost

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def cliqueProjectionNAE (p : CliqueProjection) : CNF Nat :=
  [p.1.map (fun v=>(v,true)),p.1.map (fun v=>(v,false))]

def cliqueProjectionBankNAE (ps : CliqueProjectionBank) : CNF Nat :=
  ps.flatMap cliqueProjectionNAE

def cliqueProjectionBankFloorScore (ps : CliqueProjectionBank) : Int :=
  (ps.map cliqueProjectionFloorScore).sum

def CliqueSmallGapBank (ps : CliqueProjectionBank) : Prop :=
  ∀ p∈ps,0<p.2.2 ∧ (p.1.length=p.2.1+2∨p.1.length=p.2.1+3)

theorem clique_projection_nae_exact (p : CliqueProjection) (a : Nat→Bool) :
    (cliqueProjectionNAE p).eval a=true↔cliqueProjectionMixed p a := by
  simp only [cliqueProjectionNAE,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true_iff,
    Clause.eval_eq_true_iff,List.mem_map]
  constructor
  · rintro ⟨⟨l,⟨v,hv,rfl⟩,yes⟩,⟨l',⟨w,hw,rfl⟩,no⟩⟩
    have on : a v=true := by simpa [Literal.eval] using yes
    have off : a w=false := by simpa [Literal.eval] using no
    exact ⟨List.countP_pos_iff.mpr ⟨v,hv,on⟩,List.countP_lt_length_iff.mpr ⟨w,hw,by simp [off]⟩⟩
  · rintro ⟨on,off⟩
    obtain ⟨v,hv,yes⟩ := List.countP_pos_iff.mp on
    obtain ⟨w,hw,no⟩ := List.countP_lt_length_iff.mp off
    exact ⟨⟨(v,true),⟨v,hv,rfl⟩,by simp [yes]⟩,
      ⟨(w,false),⟨w,hw,rfl⟩,by simp [no]⟩⟩

theorem clique_small_gap_floor (p : CliqueProjection) (a : Nat→Bool) (positive : 0<p.2.2)
    (gap : p.1.length=p.2.1+2∨p.1.length=p.2.1+3) :
    cliqueProjectionFloorScore p≤cliqueProjectedScore p a ∧
      (cliqueProjectedScore p a=cliqueProjectionFloorScore p↔cliqueProjectionMixed p a) := by
  have penalty : 0<((p.1.length-p.2.1:Nat):Int)^2-((cliqueProjectedSize p%2:Nat):Int) := by
    rcases gap with h|h
    · have eq : p.1.length-p.2.1=2 := by omega
      rw [eq]
      have bound : (cliqueProjectedSize p%2:Nat)≤1 := by omega
      norm_num
      omega
    · have eq : p.1.length-p.2.1=3 := by omega
      rw [eq]
      have bound : (cliqueProjectedSize p%2:Nat)≤1 := by omega
      norm_num
      omega
  have paid := mul_pos positive penalty
  rw [clique_projected_gap_two_three p gap a]
  by_cases mixed : cliqueProjectionMixed p a
  · rw [ite_eq_left mixed,add_zero]
    simpa using mixed
  · rw [ite_eq_right mixed]
    constructor
    · omega
    · constructor
      · intro eq
        omega
      · intro yes
        exact (mixed yes).elim

theorem clique_small_gap_bank_floor_exact (ps : CliqueProjectionBank) (ok : CliqueSmallGapBank ps) (a : Nat→Bool) :
    cliqueProjectionBankFloorScore ps≤cliqueProjectionBankScore ps a ∧
    (cliqueProjectionBankScore ps a≤cliqueProjectionBankFloorScore ps↔(cliqueProjectionBankNAE ps).eval a=true) := by
  induction ps with
  | nil => simp [cliqueProjectionBankFloorScore,cliqueProjectionBankScore,cliqueProjectionBankNAE]
  | cons p ps ih =>
    have head := ok p (by simp)
    have h := clique_small_gap_floor p a head.1 head.2
    have tail := ih (fun q hq=>ok q (by simp [hq]))
    have front : cliqueProjectedScore p a≤cliqueProjectionFloorScore p↔(cliqueProjectionNAE p).eval a=true := by
      rw [clique_projection_nae_exact]
      exact ⟨fun le=>h.2.mp (le_antisymm le h.1),fun yes=>(h.2.mpr yes).le⟩
    simp only [cliqueProjectionBankFloorScore,cliqueProjectionBankScore,cliqueProjectionBankNAE, List.map_cons,
      List.sum_cons,List.flatMap_cons,CNF.eval_append,Bool.and_eq_true_iff] at *
    constructor
    · omega
    · constructor
      · intro low
        exact ⟨front.mp (by omega),tail.2.mp (by omega)⟩
      · rintro ⟨first,rest⟩
        have x := front.mpr first
        have y := tail.2.mpr rest
        omega

theorem clique_small_gap_bank_floor_sat (bs : CliqueBank) (valid : cliqueBankValid bs=true) (t : Int)
    (ok : CliqueSmallGapBank (cliqueProjectBank bs))
    (floor : 2*t=cliqueProjectionBankFloorScore (cliqueProjectBank bs)) :
    Feasible (t,cliqueBankRows bs)↔(cliqueProjectionBankNAE (cliqueProjectBank bs)).Satisfiable := by
  rw [clique_bank_project_exact bs valid t,floor]
  exact exists_congr (fun a=>(clique_small_gap_bank_floor_exact _ ok a).2)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev P := encCliqueProjection
private abbrev Ps := encCliqueProjectionBank
private abbrev U := encUnary
private abbrev I := encIntBin

def cliqueSmallGapCheck (p : CliqueProjection) : Bool :=
  decide (0<p.2.2) && (p.1.length==p.2.1+2 || p.1.length==p.2.1+3)

def cliqueSmallGapBankCheck (ps : CliqueProjectionBank) : Bool := ps.all cliqueSmallGapCheck

theorem clique_small_gap_bank_check_exact (ps : CliqueProjectionBank) :
    cliqueSmallGapBankCheck ps=true↔CliqueSmallGapBank ps := by
  simp [cliqueSmallGapBankCheck,CliqueSmallGapBank,cliqueSmallGapCheck,List.all_eq_true,Bool.or_eq_true]

theorem clique_small_gap_check_poly : ComputableInPolyTime cliqueSmallGapCheck P B := by
  let p := snd (encList N) (encPair U I)
  let size := (length_list N).comp (fst (encList N) (encPair U I))
  let positive := intBin_lt' (const 0) p.snd'
  exact bool_and' positive (bool_or' (beq size (unary_add' p.fst' (const 2)))
    (beq size (unary_add' p.fst' (const 3))))

theorem clique_small_gap_bank_check_poly : ComputableInPolyTime cliqueSmallGapBankCheck Ps B :=
  allWithInput (test:=fun (_ : CliqueProjectionBank) p=>cliqueSmallGapCheck p)
    (id' (encIn:=Ps)) (clique_small_gap_check_poly.comp (snd Ps P))

theorem clique_projection_nae_poly : ComputableInPolyTime cliqueProjectionNAE P C := by
  let scope := fst (encList N) (encPair encUnary encIntBin)
  let yes := mapWithInput (f:=fun (_ : CliqueProjection) v=>(v,true)) scope
    ((snd P N).prod (const (encOut:=B) true))
  let no := mapWithInput (f:=fun (_ : CliqueProjection) v=>(v,false)) scope
    ((snd P N).prod (const (encOut:=B) false))
  exact cons' yes (cons' no (const (encOut:=C) []))

attribute [local irreducible] cliqueProjectionNAE

theorem clique_projection_bank_nae_poly : ComputableInPolyTime cliqueProjectionBankNAE Ps C := by
  have item : ComputableInPolyTime (fun p : CliqueProjectionBank×CliqueProjection=>cliqueProjectionNAE p.2)
      (encPair Ps P) C := clique_projection_nae_poly.comp (snd Ps P)
  exact flatMapWithInput (f:=fun (_ : CliqueProjectionBank) p=>cliqueProjectionNAE p) (id' (encIn:=Ps)) item

#print axioms clique_projection_nae_exact
#print axioms clique_small_gap_floor
#print axioms clique_small_gap_bank_floor_exact
#print axioms clique_small_gap_bank_floor_sat
#print axioms clique_small_gap_bank_check_exact
#print axioms clique_small_gap_bank_check_poly
#print axioms clique_projection_bank_nae_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

