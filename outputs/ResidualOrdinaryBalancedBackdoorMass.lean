import ResidualOrdinaryBalancedBackdoor

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Cut Token value ask op sectionCode cutCode boards cutBoards)
open PhaseJoin.Cofactor
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem)

set_option maxRecDepth 23000
set_option maxHeartbeats 9500000

theorem part_names_contained {f : Formula} {h : Names} (listed : h ∈ ResidualProduct.groups f) :
    (localRows f h).distinctVars ⊆ h := by
  intro v used
  obtain ⟨r,hr,sign,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  exact ResidualProduct.row_lives_in_group listed hr hl

private theorem groups_count (f : Formula) :
    ((ResidualProduct.groups f).map List.length).sum ≤ f.distinctVars.length := by
  rw [← List.length_flatten]
  have unique : (ResidualProduct.groups f).flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun _ h => Blocks.block_unique (discover_mem.mp h),?_⟩
    apply List.Pairwise.imp_of_mem _ (ResidualProduct.groups_unique f)
    intro h g hh hg neq
    exact List.disjoint_left.mpr (fun _ left right => neq (same_group hh hg left right))
  exact unique.length_le_of_subset (fun v used => by
    obtain ⟨h,listed,inside⟩ := List.mem_flatten.mp used
    exact ResidualProduct.group_live listed inside)

theorem part_mass (f : Formula) : ((parts f).map size).sum ≤ f.distinctVars.length := by
  unfold parts
  rw [List.map_map]
  exact (List.sum_le_sum (fun h listed => (CNF.nodup_distinctVars _).length_le_of_subset
    (part_names_contained listed))).trans (groups_count f)

theorem side_mass (f : Formula) : ((boards (separate f)).map size).sum ≤ f.distinctVars.length := by
  by_cases hc : ResidualProduct.noEmpty f = true
  · simpa [separate,hc,boards] using part_mass f
  · simp [separate,hc,boards]

theorem part_positive {f : Formula} {b : Packet} (used : b ∈ boards (separate f)) : 0 < size b := by
  obtain ⟨h,listed,rfl⟩ := section_member used
  obtain ⟨v,live,same⟩ := Blocks.block_cases (discover_mem.mp listed)
  have src : v ∈ f.distinctVars := (Blocks.mem_active.mp live).1
  have inH : v ∈ h := same ▸ (TwoTerminal.SignedIncidence.Components.seed_hit live)
  obtain ⟨r,hr,sign,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp src)
  have localR : r ∈ localRows f h := mem_local.mpr ⟨hr,(v,sign),hl,inH⟩
  exact List.length_pos_of_mem (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,localR,sign,hl⟩))

theorem part_small {f : Formula} {b : Packet} (used : b ∈ boards (separate f)) :
    size b ≤ f.distinctVars.length := by
  obtain ⟨h,listed,rfl⟩ := section_member used
  exact (CNF.nodup_distinctVars _).length_le_of_subset
    (fun _ seen => ResidualProduct.group_live listed (part_names_contained listed seen))

theorem chosen_smaller {p b : Packet} {v : Nat} (pick : choose p = some v) (used : b ∈ cutBoards (cut p v)) :
    size b < size p := by
  obtain ⟨live,half⟩ := choose_exact pick
  have positive : 0 < size p := List.length_pos_of_mem live
  have bound := half b used
  omega

def tokenWeight : Token → Nat
  | .inl b => budget b
  | .inr _ => 1

def mass (xs : List Token) : Nat := (xs.map tokenWeight).sum

theorem mass_append (xs ys : List Token) : mass (xs ++ ys) = mass xs + mass ys := by
  simp only [mass,List.map_append,List.sum_append]

theorem length_le_mass (xs : List Token) : xs.length ≤ mass xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have pos : 1 ≤ tokenWeight t := by
      cases t
      · simp [tokenWeight,budget]
        omega
      · exact le_rfl
    change ts.length+1 ≤ tokenWeight t + mass ts
    omega

private theorem section_mass (side : Section) :
    mass (sectionCode side) = 1 + ((boards side).map (fun b => budget b + 1)).sum := by
  have sum (xs : List Packet) : mass (xs.flatMap (fun b => [ask b,op false])) =
      (xs.map (fun b => budget b + 1)).sum := by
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

private theorem section_bound {f : Formula} {cap : Nat}
    (fit : ∀ b ∈ boards (separate f),size b ≤ cap) :
    mass (sectionCode (separate f)) ≤ 1 + (8*cap+1)*f.distinctVars.length := by
  rw [section_mass]
  apply Nat.add_le_add_left
  calc
    _ ≤ ((boards (separate f)).map (fun b => (8*cap+1)*size b)).sum := by
      apply List.sum_le_sum
      intro b used
      have positive : 1 ≤ size b := part_positive used
      have atLeast : 1 ≤ size b*size b := Nat.mul_le_mul positive positive
      have product := Nat.mul_le_mul_left (8*size b) (fit b used)
      calc
        budget b+1 = (8*size b)*size b+1 := by rw [budget,max_eq_right atLeast,Nat.mul_assoc]
        _ ≤ (8*size b)*cap+size b := Nat.add_le_add product positive
        _ = (8*cap+1)*size b := by ring
    _ = (8*cap+1)*((boards (separate f)).map size).sum := List.sum_map_mul_left ..
    _ ≤ _ := Nat.mul_le_mul_left _ (side_mass f)

def rootBudget (f : Formula) : Nat := 12 * max 1 (f.distinctVars.length*f.distinctVars.length)

theorem root_mass (f : Formula) : mass (sectionCode (separate f)) ≤ rootBudget f := by
  have bound := section_bound (f := f) (cap := f.distinctVars.length) (fun _ h => part_small h)
  let n := f.distinctVars.length
  change _ ≤ 12 * max 1 (n*n)
  change _ ≤ 1 + (8*n+1)*n at bound
  apply bound.trans
  by_cases z : n = 0
  · simp [z]
  · have pos : 1 ≤ n := by omega
    have large : 1 ≤ n*n := Nat.mul_le_mul pos pos
    have atLeast := Nat.mul_le_mul_left n pos
    rw [max_eq_right large]
    nlinarith

theorem cuts_mass {p : Packet} {v : Nat} (pick : choose p = some v) :
    mass (cutCode (cut p v)) ≤ budget p := by
  obtain ⟨used,half⟩ := choose_exact pick
  let n := size p
  have positive : 0 < n := List.length_pos_of_mem used
  have shrink (b : Bool) : (p.2.restrict v b).distinctVars.length ≤ n-1 := by
    have strict := CNF.numVars_restrict_lt (b := b) (CNF.mem_distinctVars.mp used)
    change (p.2.restrict v b).distinctVars.length ≤ p.2.distinctVars.length - 1
    rw [CNF.length_distinctVars,CNF.length_distinctVars]
    omega
  let scale := 8*(n/2)+1
  have one (bit : Bool) (fits : ∀ b ∈ boards (restrictSection p v bit),2*size b ≤ n) :
      mass (sectionCode (restrictSection p v bit)) ≤ 1 + scale*(n-1) := by
    have h := section_bound (f := p.2.restrict v bit) (cap := n/2)
      (fun b hb => by have le := fits b hb; omega)
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (shrink bit)) _)
  have l := one false (fun b hb => half b (List.mem_append_left _ hb))
  have r := one true (fun b hb => half b (List.mem_append_right _ hb))
  have scaleBound : 2*scale ≤ 8*n+2 := by
    have h : 2*(n/2) ≤ n := by omega
    unfold scale
    omega
  have total := Nat.mul_le_mul_right (n-1) scaleBound
  have slack : (8*n+2)*(n-1)+3 ≤ 8*(n*n) := by
    have eq : (n-1).succ = n := by omega
    calc
      _ ≤ (8*n+2)*(n-1) + (6*n+2) := by omega
      _ = 8*n*(n-1)+8*n := by ring_nf; omega
      _ = 8*(n*n) := by rw [← Nat.mul_succ,eq,Nat.mul_assoc]
  unfold cutCode
  rw [mass_append,mass_append]
  change mass (sectionCode (restrictSection p v false)) + mass (sectionCode (restrictSection p v true)) + 1 ≤ 8*max 1 (n*n)
  have bound : mass (sectionCode (restrictSection p v false)) + mass (sectionCode (restrictSection p v true)) + 1 ≤
      (2*scale)*(n-1)+3 := by
    rw [Nat.mul_assoc]
    omega
  exact (bound.trans ((Nat.add_le_add_right total 3).trans slack)).trans
    (Nat.mul_le_mul_left _ (le_max_right _ _))

#print axioms part_mass
#print axioms part_positive
#print axioms root_mass
#print axioms cuts_mass

end CanonicalResidual.OrdinaryBalancedBackdoor
