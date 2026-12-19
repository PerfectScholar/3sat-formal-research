import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepair

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1900000

def demandRows (m : Model) : Demands :=
  (m.1.map fun d => (d.1,d.2.natAbs)) ++
    m.2.flatMap fun b => [(b.1.1,2*b.2.natAbs),(b.1.2,2*b.2.natAbs)]

def repairInside (inside : Nat → Bool) (s : Nat → Int) (value : Int) (v : Nat) : Int :=
  if inside v then value else s v

def demandInside (m : Model) (inside : Nat → Bool) : Demands :=
  (demandRows m).filter (fun d => inside d.1)

def collapseName (inside : Nat → Bool) (root : Nat) (v : Nat) : Nat :=
  if inside v then root else v

def collapse (m : Model) (inside : Nat → Bool) (root : Nat) : Model :=
  (m.1.map (fun d => (collapseName inside root d.1,d.2)),
   m.2.map (fun b => ((collapseName inside root b.1.1,collapseName inside root b.1.2),b.2)))

def WireInside (ws : Wires) (inside : Nat → Bool) : Prop :=
  ∀ w ∈ ws, inside w.1.1 = true ∧ inside w.1.2 = true

private theorem sq_read_change (c a b : Int) (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    c*b^2 ≤ c*a^2 + (if a != b then (c.natAbs : Int) else 0) := by
  have up : c ≤ (c.natAbs : Int) := Int.le_natAbs
  have down : -c ≤ (c.natAbs : Int) := by simpa using (Int.le_natAbs (a := -c))
  simp only [Int.natCast_natAbs] at up down
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num <;> omega

private theorem mul_read_change (c fixed a b : Int) (hf : fixed = -1 ∨ fixed = 0 ∨ fixed = 1)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    c*b*fixed ≤ c*a*fixed + (if a != b then (2*c.natAbs : Int) else 0) := by
  have up : c ≤ (c.natAbs : Int) := Int.le_natAbs
  have down : -c ≤ (c.natAbs : Int) := by simpa using (Int.le_natAbs (a := -c))
  simp only [Int.natCast_natAbs] at up down
  rcases hf with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    norm_num <;> omega

private theorem bond_read_change {s t : Nat → Int} (hs : Ternary s) (ht : Ternary t) (b : Coupling) :
    bond t b ≤ bond s b+
      (if s b.1.1 != t b.1.1 then (2*b.2.natAbs : Int) else 0)+
      (if s b.1.2 != t b.1.2 then (2*b.2.natAbs : Int) else 0) := by
  have left := mul_read_change b.2 (s b.1.2) (s b.1.1) (t b.1.1) (hs _) (hs _) (ht _)
  have right := mul_read_change b.2 (t b.1.1) (s b.1.2) (t b.1.2) (ht _) (hs _) (ht _)
  rw [mul_right_comm b.2 (t b.1.2),mul_right_comm b.2 (s b.1.2)] at right
  unfold bond
  omega

theorem energy_change_bound (m : Model) {s t : Nat → Int} (hs : Ternary s) (ht : Ternary t) :
    energy m t ≤ energy m s+(mass (demandRows m) (fun v => s v != t v) : Int) := by
  have one (ds : Charges) :
      (ds.map (unary t)).sum ≤ (ds.map (unary s)).sum+
        ((ds.map fun d => if s d.1 != t d.1 then (d.2.natAbs : Int) else 0)).sum := by
    rw [← List.sum_map_add]
    exact List.sum_le_sum (fun d _ => sq_read_change d.2 (s d.1) (t d.1) (hs _) (ht _))
  have both (bs : List Coupling) :
      (bs.map (bond t)).sum ≤ (bs.map (bond s)).sum+
        ((bs.map fun b => (if s b.1.1 != t b.1.1 then (2*b.2.natAbs : Int) else 0)+
          (if s b.1.2 != t b.1.2 then (2*b.2.natAbs : Int) else 0))).sum := by
    rw [← List.sum_map_add]
    refine List.sum_le_sum (fun b _ => ?_)
    have h := bond_read_change hs ht b
    omega
  have same (bs : List Coupling) :
      (mass (bs.flatMap fun b => [(b.1.1,2*b.2.natAbs),(b.1.2,2*b.2.natAbs)]) (fun v => s v != t v) : Int) =
        ((bs.map fun b => (if s b.1.1 != t b.1.1 then (2*b.2.natAbs : Int) else 0)+
          (if s b.1.2 != t b.1.2 then (2*b.2.natAbs : Int) else 0))).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [mass,List.flatMap_cons,List.map_append,List.sum_append,Nat.cast_add,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_ite,Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_zero] at ih ⊢
      rw [ih]
  have impact : (mass (demandRows m) (fun v => s v != t v) : Int) =
      ((m.1.map fun d => if s d.1 != t d.1 then (d.2.natAbs : Int) else 0)).sum+
        ((m.2.map fun b => (if s b.1.1 != t b.1.1 then (2*b.2.natAbs : Int) else 0)+
          (if s b.1.2 != t b.1.2 then (2*b.2.natAbs : Int) else 0))).sum := by
    have rest := same m.2
    simp only [demandRows,mass,List.map_append,List.sum_append,Nat.cast_add] at *
    rw [rest,List.map_map,Nat.cast_list_sum,List.map_map]
    congr 2
    apply List.map_congr_left
    intro d _
    simp [Function.comp_def]
  rw [impact,energy,energy]
  have a := one m.1
  have b := both m.2
  omega

theorem repair_inside_ternary {s : Nat → Int} {value : Int} (hs : Ternary s)
    (good : value = -1 ∨ value = 0 ∨ value = 1) (inside : Nat → Bool) :
    Ternary (repairInside inside s value) := by
  intro v
  unfold repairInside
  split
  · exact good
  · exact hs v

private theorem demand_inside_exact (ds : Demands) (inside : Nat → Bool) (s : Nat → Int) (value : Int) :
    mass ds (fun v => s v != repairInside inside s value v) =
      changes (ds.filter (fun d => inside d.1)) s value := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold changes mass at *
    simp [repairInside] at ih
    cases h : inside d.1 <;> simp [h,repairInside,ih]

theorem collapse_cost (m : Model) (inside : Nat → Bool) (root : Nat) (s : Nat → Int) :
    energy (collapse m inside root) s = energy m (repairInside inside s (s root)) := by
  have read (v : Nat) : s (collapseName inside root v) = repairInside inside s (s root) v := by
    unfold collapseName repairInside
    split <;> rfl
  simp [energy,collapse,List.map_map,Function.comp_def,unary,bond,read]
  rfl

theorem cut_pays_collapse_strict {m : Model} {ws : Wires} {inside : Nat → Bool} {root : Nat} (rootIn : inside root = true)
    (contained : WireInside ws inside) (paid : CutPays (demandInside m inside) ws) (threshold : Int) :
    (∃ s, Ternary s ∧ energy m s+penalty ws s < threshold) ↔
      ∃ s, Ternary s ∧ energy (collapse m inside root) s < threshold := by
  constructor
  · rintro ⟨s,hs,low⟩
    let v := repairValue (demandInside m inside) s
    let rounded := repairInside inside s v
    have tern : Ternary rounded := repair_inside_ternary hs (repair_value_ternary (demandInside m inside) s) inside
    have rootValue : rounded root = v := by simp [rounded,repairInside,rootIn]
    have stable : repairInside inside rounded (rounded root) = rounded := by
      funext x
      unfold repairInside
      split
      · rename_i h
        simp [rootValue,rounded,repairInside,h]
      · rfl
    have cost := energy_change_bound m hs tern
    rw [demand_inside_exact] at cost
    have balance := cut_pays_rounding paid hs
    refine ⟨rounded,tern,?_⟩
    rw [collapse_cost,stable]
    exact lt_of_le_of_lt (cost.trans (Int.add_le_add_left balance _)) low
  · rintro ⟨s,hs,low⟩
    let t := repairInside inside s (s root)
    have tern := repair_inside_ternary hs (hs root) inside
    have zero : penalty ws t = 0 := by
      unfold penalty
      apply List.sum_eq_zero
      intro q hq
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha,hb⟩ := contained w hw
      simp [t,repairInside,ha,hb]
    refine ⟨t,tern,?_⟩
    rw [zero,add_zero]
    exact (collapse_cost m inside root s) ▸ low

#print axioms energy_change_bound
#print axioms collapse_cost
#print axioms cut_pays_collapse_strict

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
