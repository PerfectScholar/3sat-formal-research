import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSections

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board)
open FourBoundary.Affine.Joint (carrier localBoard)
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows mem_local touches)
open TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready)
open ConditionedComponents (condition)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000

private theorem at_most_one_owner (q : Board) {r : Row} (raw : r ∈ q.2)
    {g h : Names} (inG : g ∈ CoupledComponents.components q) (inH : h ∈ CoupledComponents.components q)
    (left : touches g r = true) (right : touches h r = true) : g = h := by
  obtain ⟨l,seen,inside⟩ := (TwoTerminal.touches_iff ..).mp left
  have joint : r ∈ localRows (carrier q) h := by
    obtain ⟨m,near,atH⟩ := (TwoTerminal.touches_iff ..).mp right
    exact mem_local.mpr ⟨List.mem_append_left _ raw,m,near,atH⟩
  have there := ResidualProduct.row_lives_in_group inH joint seen
  exact Blocks.overlap_equal (catalogue_ready (ResidualProduct.query (carrier q)))
    (discover_mem.mp inG) (discover_mem.mp inH) inside there

private theorem indicator_sum {α : Type} (xs : List α) (f : α → Bool) :
    (xs.map fun x => if f x then 1 else 0).sum = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih,Nat.add_comm]

private theorem owner_count {q : Board} {r : Row} (raw : r ∈ q.2) :
    ((CoupledComponents.components q).filter (fun h => touches h r)).length ≤ 1 := by
  let selected := (CoupledComponents.components q).filter (fun h => touches h r)
  by_cases empty : selected = []
  · change selected.length ≤ 1
    simp [empty]
  · obtain ⟨h,atH⟩ := List.exists_mem_of_ne_nil _ empty
    have unique : selected.Nodup := (ResidualProduct.groups_unique (carrier q)).filter _
    have sub : selected ⊆ [h] := by
      intro g atG
      obtain ⟨left,hitG⟩ := List.mem_filter.mp atG
      obtain ⟨right,hitH⟩ := List.mem_filter.mp atH
      exact List.mem_singleton.mpr (at_most_one_owner q raw left right hitG hitH)
    exact unique.length_le_of_subset sub

private theorem sum_row_copies {q : Board} (rs : Formula) (sub : rs ⊆ q.2) :
    ((CoupledComponents.components q).map fun h => (localRows rs h).length).sum ≤ rs.length := by
  induction rs with
  | nil =>
    simp [localRows]
  | cons r tail ih =>
    have eq (h : Names) :
        (localRows (r::tail) h).length = (if touches h r then 1 else 0) + (localRows tail h).length := by
      cases b : touches h r <;> simp [localRows,b,Nat.add_comm]
    simp_rw [eq,List.sum_map_add]
    rw [indicator_sum]
    have head := owner_count (sub List.mem_cons_self)
    have rest := ih (fun _ hr => sub (List.mem_cons_of_mem _ hr))
    simp only [List.length_cons]
    omega

theorem child_row_mass (s : Board) (p : Lit) :
    ((boards (compile s p)).map (fun b => b.2.length)).sum ≤ (condition s p).2.length := by
  let q := ReducedComponents.board (condition s p)
  by_cases den : ConditionedComponents.refuted (condition s p) = true
  · simp [compile,den,boards]
  · simp only [compile,ite_eq_right den,boards,Option.getD_some,List.map_map,Function.comp_def,ResidualProduct.lift]
    have bound : (((CoupledComponents.bundle q).filter (fun b => !b.2.isEmpty)).map (fun b => b.2.length)).sum ≤
        ((CoupledComponents.bundle q).map (fun b => b.2.length)).sum :=
      (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have all : ((CoupledComponents.bundle q).map (fun b => b.2.length)).sum ≤ q.2.length := by
      simpa only [CoupledComponents.bundle,localBoard,List.map_map,Function.comp_def] using
        (sum_row_copies (q := q) q.2 (fun _ used => used))
    exact bound.trans all

private theorem one_row_removed {s : Board} {v : Nat} (live : v ∈ s.2.distinctVars) (b : Bool) :
    (condition s (v,b)).2.length ≤ s.2.length-1 := by
  obtain ⟨r,hr,sign,inR⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  have cuts : r ∈ s.2.filter (touches [v]) :=
    List.mem_filter.mpr ⟨hr,(TwoTerminal.touches_iff ..).mpr ⟨(v,sign),inR,List.mem_cons_self⟩⟩
  have pos := List.length_pos_of_mem cuts
  have sum := List.length_eq_countP_add_countP (touches [v]) (l := s.2)
  simp only [List.countP_eq_length_filter] at sum
  have eq : (fun r : Row => decide (¬ touches [v] r = true)) = fun r => !touches [v] r := by
    funext r
    cases touches [v] r <;> rfl
  rw [eq] at sum
  change (s.2.filter (fun r => !touches [v] r)).length ≤ _
  omega

private theorem section_mass (side : Section) :
    mass (sectionCode side) = 1 + ((boards side).map (fun b => weight b + 1)).sum := by
  have sum (xs : List Board) : mass (xs.flatMap (fun b => [ask b,op false])) =
      (xs.map (fun b => weight b + 1)).sum := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,mass_append,ih]
      simp [mass,ask,op,tokenWeight]
  cases side with
  | none => rfl
  | some bs =>
    change mass ([value (some true)] ++ bs.flatMap (fun b => [ask b,op false])) = _
    rw [mass_append,sum]
    rfl

theorem mass_of_halves {s : Board} {v : Nat} (live : v ∈ s.2.distinctVars)
    (half : ∀ b ∈ cutBoards (cutFor s v),2*b.2.length ≤ s.2.length) :
    mass (cutCode (cutFor s v)) ≤ weight s := by
  let m := s.2.length
  have pos : 0 < m := by
    obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
    exact List.length_pos_of_mem hr
  let scale := 8*(m/2)+1
  have one (value : Bool) (fitted : ∀ b ∈ boards (compile s (v,value)),2*b.2.length ≤ m) :
      mass (sectionCode (compile s (v,value))) ≤ 1 + scale*(m-1) := by
    rw [section_mass]
    apply Nat.add_le_add_left
    calc
      _ ≤ ((boards (compile s (v,value))).map (fun b => scale*b.2.length)).sum := by
        apply List.sum_le_sum
        intro b hb
        have nonempty := (compile_members hb).choose_spec.2.2
        have positive := List.length_pos_iff.mpr nonempty
        have atLeast : 1 ≤ b.2.length*b.2.length := Nat.mul_le_mul positive positive
        have smaller := fitted b hb
        have twice : b.2.length ≤ m/2 := by omega
        have budget := Nat.mul_le_mul_left (8*b.2.length) twice
        have plus := Nat.add_le_add budget positive
        calc
          weight b + 1 = (8*b.2.length)*b.2.length + 1 := by rw [weight,max_eq_right atLeast,Nat.mul_assoc]
          _ ≤ (8*b.2.length)*(m/2)+b.2.length := plus
          _ = scale*b.2.length := by unfold scale; ring
      _ = scale * ((boards (compile s (v,value))).map (fun b => b.2.length)).sum := List.sum_map_mul_left ..
      _ ≤ _ := Nat.mul_le_mul_left _ ((child_row_mass s _).trans (one_row_removed live value))
  have l := one false (fun b hb => half b (List.mem_append_left _ hb))
  have r := one true (fun b hb => half b (List.mem_append_right _ hb))
  have scaleBound : 2*scale ≤ 8*m+2 := by
    have h : 2*(m/2) ≤ m := by omega
    unfold scale
    omega
  have total := Nat.mul_le_mul_right (m-1) scaleBound
  have slack : (8*m+2)*(m-1)+3 ≤ 8*(m*m) := by
    have eq : (m-1).succ = m := by omega
    calc
      _ ≤ (8*m+2)*(m-1) + (6*m+2) := by omega
      _ = 8*m*(m-1)+8*m := by ring_nf; omega
      _ = 8*(m*m) := by rw [← Nat.mul_succ,eq,Nat.mul_assoc]
  unfold cutCode
  rw [mass_append,mass_append]
  change mass (sectionCode (compile s (v,false))) + mass (sectionCode (compile s (v,true))) + 1 ≤ 8*max 1 (m*m)
  have bound : mass (sectionCode (compile s (v,false))) + mass (sectionCode (compile s (v,true))) + 1 ≤
      (2*scale)*(m-1)+3 := by
    rw [Nat.mul_assoc] 
    omega
  exact (bound.trans ((Nat.add_le_add_right total 3).trans slack)).trans
    (Nat.mul_le_mul_left _ (le_max_right _ _))

theorem choose_spec {s : Board} {v : Nat} (known : choose s = some v) :
    v ∈ s.2.distinctVars ∧
    (∀ b ∈ cutBoards (cutFor s v),2*b.2.length ≤ s.2.length) ∧ mass (cutCode (cutFor s v)) ≤ weight s := by
  obtain ⟨used,half⟩ := choose_half known
  exact ⟨used,half,mass_of_halves used half⟩

#print axioms child_row_mass
#print axioms mass_of_halves
#print axioms choose_spec

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
