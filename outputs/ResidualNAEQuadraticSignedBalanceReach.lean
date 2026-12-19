import ResidualNAEQuadraticSignedBalanceGramNative
import ResidualNAEQuadraticCliqueCompilerReachNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Reach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight spinVal entryValue)
open CliqueBalance.Recover.Scaled (SumQuery SumFeasible decideSums decide_sums_exact decide_sums_covered decide_sums_poly)
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def magnitudes (v : Vector) : List Nat := v.map (fun p=>p.2.natAbs)

def selected (a : Nat→Bool) (p : Weight) : Bool := if 0≤p.2 then a p.1 else !a p.1

def picked (a : Nat→Bool) (v : Vector) : List Nat := magnitudes (v.filter (selected a))

theorem entry_selected (a : Nat→Bool) (p : Weight) :
    entryValue a p=if selected a p then (p.2.natAbs:Int) else -(p.2.natAbs:Int) := by
  by_cases h : 0≤p.2
  · cases b : a p.1 <;> simp [entryValue,spinVal,selected,h,b,Int.ofNat_natAbs_of_nonneg h]
  · have nonpos : p.2≤0 := by omega
    rw [←Int.natAbs_neg p.2,Int.ofNat_natAbs_of_nonneg (by omega : 0≤ -p.2)]
    cases b : a p.1 <;> simp [entryValue,spinVal,selected,h,b]

theorem read_picked (a : Nat→Bool) (v : Vector) :
    Gram.read a v=2*((picked a v).sum:Int)-((magnitudes v).sum:Int) := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    change entryValue a p+Gram.read a ps=_
    rw [entry_selected,ih]
    cases h : selected a p <;> simp [picked,magnitudes,h] <;> omega

theorem selected_sublist {v : Vector} (unique : (v.map Prod.fst).Nodup)
    {ys : List Nat} (sub : ys.Sublist (magnitudes v)) :
    ∃ a : Nat→Bool,picked a v=ys := by
  induction v generalizing ys with
  | nil =>
    have empty : ys=[] := List.sublist_nil.mp sub
    exact ⟨fun _=>false,empty.symm⟩
  | cons p ps ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp unique
    have unchanged (a : Nat→Bool) (b : Bool) :
        picked (Function.update a p.1 b) ps=picked a ps := by
      unfold picked
      congr 1
      apply List.filter_congr
      intro q qm
      have ne : q.1≠p.1 := fun eq=>off (eq ▸ List.mem_map_of_mem qm)
      simp only [selected,Function.update_of_ne ne]
    have set (a : Nat→Bool) (b : Bool) :
        selected (Function.update a p.1 (if 0≤p.2 then b else !b)) p=b := by
      by_cases h : 0≤p.2 <;> simp [selected,h]
    change ys.Sublist (p.2.natAbs::magnitudes ps) at sub
    rcases List.sublist_cons_iff.mp sub with missing | ⟨zs,rfl,rest⟩
    · obtain ⟨a,ha⟩ := ih tail missing
      let b := if 0≤p.2 then false else true
      refine ⟨Function.update a p.1 b,?_⟩
      have skip := set a false
      change selected (Function.update a p.1 b) p=false at skip
      simp only [picked,List.filter_cons,skip,Bool.false_eq_true,ite_false]
      exact (unchanged a b).trans ha
    · obtain ⟨a,ha⟩ := ih tail rest
      let b := if 0≤p.2 then true else false
      refine ⟨Function.update a p.1 b,?_⟩
      have keep := set a true
      change selected (Function.update a p.1 b) p=true at keep
      simp only [picked,List.filter_cons,keep,ite_true,magnitudes,List.map_cons,List.cons.injEq,true_and]
      exact (unchanged a b).trans ha

theorem vector_choices (v : Vector) (unique : (v.map Prod.fst).Nodup) (t : Int) :
    (∃ a : Nat→Bool,(Gram.read a v)^2≤t)↔SumFeasible (magnitudes v,t) := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨picked a v,List.filter_sublist.map _,?_⟩
    rw [read_picked] at fit
    exact_mod_cast fit
  · rintro ⟨ys,sub,fit⟩
    obtain ⟨a,ha⟩ := selected_sublist unique sub
    refine ⟨a,?_⟩
    rw [read_picked,ha]
    exact_mod_cast fit

theorem single_abs_bound (l : Vertex) (ns : List Nat) (nd : ns.Nodup) :
    (ns.map (fun v=>(Gram.signedCoefficient l v).natAbs)).sum≤1 := by
  induction ns with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    by_cases eq : l.1=v
    · have tail : (vs.map (fun w=>(Gram.signedCoefficient l w).natAbs)).sum=0 := by
        apply List.sum_eq_zero
        intro n nm
        obtain ⟨w,wm,rfl⟩ := List.mem_map.mp nm
        have ne : l.1≠w := fun e=>fresh (eq ▸ e ▸ wm)
        simp [Gram.signedCoefficient,ne]
      rw [List.map_cons,List.sum_cons,tail,add_zero]
      simp only [Gram.signedCoefficient,eq,ite_true]
      split <;> decide
    · simpa [Gram.signedCoefficient,eq] using ih nd'

theorem dense_abs_bound (r : Vertices) (ns : List Nat) (nd : ns.Nodup) :
    (ns.map (fun v=>(Gram.coefficient r v).natAbs)).sum≤r.length := by
  induction r with
  | nil => simp [Gram.coefficient,ModFour.positive,ModFour.negative]
  | cons l r ih =>
    have sumLe :
        (ns.map (fun v=>(Gram.coefficient (l::r) v).natAbs)).sum≤
          (ns.map (fun v=>(Gram.signedCoefficient l v).natAbs+(Gram.coefficient r v).natAbs)).sum := by
      exact List.sum_le_sum (fun v _=>by rw [Gram.coefficient_cons]; exact Int.natAbs_add_le _ _)
    rw [List.sum_map_add] at sumLe
    have head := single_abs_bound l ns nd
    simp only [List.length_cons]
    omega

theorem vector_nodup (r : Vertices) : ((Gram.vector r).map Prod.fst).Nodup := by
  unfold Gram.vector
  let v : Vector := (r.map Prod.fst).dedup.map (fun x=>(x,Gram.coefficient r x))
  have sub : (v.filter (fun p=>p.2!=0)).Sublist v := List.filter_sublist
  apply (sub.map Prod.fst).nodup
  simp only [v,List.map_map,Function.comp_def]
  change ((r.map Prod.fst).dedup.map id).Nodup
  rw [List.map_id]
  exact List.nodup_dedup _

theorem magnitude_bound (r : Vertices) : (magnitudes (Gram.vector r)).sum≤r.length := by
  unfold magnitudes Gram.vector
  apply (List.Sublist.sum_le_sum (List.filter_sublist.map (fun (p : Weight)=>p.2.natAbs)) (fun n _=>Nat.zero_le n)).trans
  simpa only [List.map_map,Function.comp_def] using
    dense_abs_bound r (r.map Prod.fst).dedup (List.nodup_dedup _)

def query (r : Vertices) : SumQuery := (magnitudes (Gram.vector r),Gram.rowFloor r)

def decideRow (r : Vertices) : Bool := (decideSums (query r) r.length).getD false

theorem query_exact (r : Vertices) : SumFeasible (query r)↔∃ a : Nat→Bool,|tally a r|≤1 := by
  rw [query,←vector_choices (Gram.vector r) (vector_nodup r)]
  apply exists_congr
  intro a
  rw [Gram.vector_exact,←Gram.row_square_exact]
  have lower := Gram.square_lower a r
  omega

theorem decide_row_exact (r : Vertices) : decideRow r=true↔∃ a : Nat→Bool,|tally a r|≤1 := by
  obtain ⟨ans,hit⟩ := decide_sums_covered (q:=query r) (cap:=r.length) (magnitude_bound r)
  unfold decideRow
  rw [hit]
  exact (decide_sums_exact hit).trans (query_exact r)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev Ls := encList L
private abbrev Ns := encList N
private abbrev I := encIntBin
private abbrev W := encPair N I
private abbrev Ws := encList W
private abbrev Q := encPair Ns I

theorem magnitudes_poly : ComputableInPolyTime magnitudes Ws Ns :=
  map (intBin_natAbs.comp (snd N I))

theorem query_poly : ComputableInPolyTime query Ls Q :=
  (magnitudes_poly.comp Gram.vector_poly).prod Gram.row_floor_poly

theorem decide_row_poly : ComputableInPolyTime decideRow Ls B := by
  let run := decide_sums_poly.comp (query_poly.prod (length_list L))
  exact optionGetDWithInput run (const false)

#print axioms vector_choices
#print axioms magnitude_bound
#print axioms query_exact
#print axioms decide_row_exact
#print axioms decide_row_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Reach
