import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitOneSidedObjectiveNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitPackets

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective

open scoped BigOperators

set_option maxHeartbeats 2600000

def updateSpin (s : Nat → Int) (u : Nat) (x : Int) : Nat → Int := fun v => if v = u then x else s v

def localDiag (m : Model) (u : Nat) : Int :=
  (m.1.map fun d => if d.1 = u then d.2 else 0).sum+
  (m.2.map fun w => if w.1.1 = u ∧ w.1.2 = u then w.2 else 0).sum

def neighborRow (u : Nat) (w : Coupling) : Charges :=
  if w.1.1 = u then
    if w.1.2 = u then [] else [(w.1.2,w.2)]
  else if w.1.2 = u then [(w.1.1,w.2)] else []

def incidentRows (m : Model) (u : Nat) : Charges := m.2.flatMap (neighborRow u)

def signedWeight (ds : Charges) (v : Nat) : Int :=
  ((ds.filter fun d => d.1 == v).map Prod.snd).sum

def fieldRows (ds : Charges) (s : Nat → Int) : Int := (ds.map fun d => d.2*s d.1).sum

def incidentNames (m : Model) (u : Nat) : List Nat := ((incidentRows m u).map Prod.fst).dedup

def outsideNames (m : Model) (u v : Nat) : List Nat := (incidentNames m u).filter (fun w => w != v)

def coeff (m : Model) (u w : Nat) : Int := signedWeight (incidentRows m u) w

def outsideField (m : Model) (u v : Nat) (s : Nat → Int) : Int :=
  spinField (outsideNames m u v).toFinset (coeff m u) s

theorem neighbor_row_away {u : Nat} {w : Coupling} {d : Nat × Int} (h : d ∈ neighborRow u w) : d.1 ≠ u := by
  unfold neighborRow at h
  split at h
  · rename_i left
    split at h
    · simp at h
    · rename_i away
      rcases List.mem_singleton.mp h with rfl
      exact away
  · rename_i away
    split at h
    · rcases List.mem_singleton.mp h with rfl
      exact away
    · simp at h

theorem incident_away {m : Model} {u : Nat} {d : Nat × Int} (h : d ∈ incidentRows m u) : d.1 ≠ u := by
  obtain ⟨_,_,used⟩ := List.mem_flatMap.mp h
  exact neighbor_row_away used

theorem outside_away {m : Model} {u v w : Nat} (h : w ∈ outsideNames m u v) : w ≠ u ∧ w ≠ v := by
  obtain ⟨used,away⟩ := List.mem_filter.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact ⟨incident_away hd,bne_iff_ne.mp away⟩

private theorem signed_cons (d : Nat × Int) (ds : Charges) (v : Nat) :
    signedWeight (d::ds) v = (if v = d.1 then d.2 else 0)+signedWeight ds v := by
  by_cases h : v = d.1
  · simp [signedWeight,h]
  · simp [signedWeight,h,Ne.symm h]

theorem grouped_field (ds : Charges) (keys : Finset Nat) (s : Nat → Int)
    (covers : ∀ d ∈ ds, d.1 ∈ keys) :
    (∑ v ∈ keys, signedWeight ds v*s v) = fieldRows ds s := by
  induction ds with
  | nil => simp [signedWeight,fieldRows]
  | cons d ds ih =>
    simp only [signed_cons,add_mul,Finset.sum_add_distrib,fieldRows,List.map_cons,List.sum_cons]
    rw [ih (fun e he => covers e (List.mem_cons_of_mem _ he))]
    congr 1
    rw [Finset.sum_eq_single_of_mem d.1 (covers d List.mem_cons_self)]
    · simp
    · intro i _ away
      simp [away]

private theorem outside_set (m : Model) (u v : Nat) :
    (outsideNames m u v).toFinset = ((incidentNames m u).toFinset).erase v := by
  ext x
  simp [outsideNames,Finset.mem_erase, and_comm]

theorem extracted_field (m : Model) (u v : Nat) (s : Nat → Int) :
    fieldRows (incidentRows m u) s = coeff m u v*s v+outsideField m u v s := by
  let keys := insert v ((incidentNames m u).toFinset)
  have covers : ∀ d ∈ incidentRows m u, d.1 ∈ keys := by
    intro d hd
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem hd)))
  have h := grouped_field (incidentRows m u) keys s covers
  have has : v ∈ keys := Finset.mem_insert_self .. 
  have add := Finset.sum_erase_add keys (fun x => coeff m u x*s x) has
  have rest : keys.erase v = (outsideNames m u v).toFinset := by
    rw [outside_set]
    simp [keys]
  rw [rest] at add
  change outsideField m u v s+coeff m u v*s v = _ at add
  change (∑ v ∈ keys, coeff m u v*s v) = fieldRows (incidentRows m u) s at h
  rw [← h,← add,add_comm]

theorem incident_field_all (m : Model) (u : Nat) (s : Nat → Int) :
    fieldRows (incidentRows m u) s = spinField (incidentNames m u).toFinset (coeff m u) s := by
  symm
  apply grouped_field
  intro d hd
  exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem hd))

private theorem unary_delta (ds : Charges) (u : Nat) (s : Nat → Int) (x : Int) :
    (ds.map (unary (updateSpin s u x))).sum-(ds.map (unary s)).sum =
      (ds.map fun d => if d.1 = u then d.2 else 0).sum*(x^2-(s u)^2) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    by_cases same : d.1 = u
    · simp [unary,updateSpin,same]
      linarith only [ih,show d.2*x^2-d.2*(s u)^2 = d.2*(x^2-(s u)^2) by ring]
    · simp [unary,updateSpin,same]
      linarith only [ih]

private theorem single_bond_delta (w : Coupling) (u : Nat) (s : Nat → Int) (x : Int) :
    bond (updateSpin s u x) w-bond s w =
      (if w.1.1 = u ∧ w.1.2 = u then w.2 else 0)*(x^2-(s u)^2)+
        (x-s u)*fieldRows (neighborRow u w) s := by
  by_cases a : w.1.1 = u <;> by_cases b : w.1.2 = u <;>
    simp [bond,updateSpin,neighborRow,fieldRows,a,b] <;> ring

private theorem field_rows_append (a b : Charges) (s : Nat → Int) :
    fieldRows (a++b) s = fieldRows a s+fieldRows b s := by
  simp [fieldRows,List.map_append,List.sum_append]

private theorem bonds_delta (ws : List Coupling) (u : Nat) (s : Nat → Int) (x : Int) :
    (ws.map (bond (updateSpin s u x))).sum-(ws.map (bond s)).sum =
      (ws.map fun w => if w.1.1 = u ∧ w.1.2 = u then w.2 else 0).sum*(x^2-(s u)^2)+
        (x-s u)*fieldRows (ws.flatMap (neighborRow u)) s := by
  induction ws with
  | nil => simp [fieldRows]
  | cons w ws ih =>
    have step := single_bond_delta w u s x
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,field_rows_append,mul_add,add_mul]
    linarith only [step,ih]

theorem energy_update_delta (m : Model) (u : Nat) (s : Nat → Int) (x : Int) :
    energy m (updateSpin s u x)-energy m s =
      localDiag m u*(x^2-(s u)^2)+(x-s u)*fieldRows (incidentRows m u) s := by
  have one := unary_delta m.1 u s x
  have two := bonds_delta m.2 u s x
  unfold energy localDiag incidentRows
  rw [add_mul]
  linarith only [one,two]

theorem extracted_local_delta (m : Model) (u v : Nat) (s : Nat → Int) (x : Int) :
    energy m (updateSpin s u x)-energy m s =
      localDiag m u*(x^2-(s u)^2)+(x-s u)*(coeff m u v*s v+outsideField m u v s) := by
  rw [energy_update_delta,extracted_field]

#print axioms grouped_field
#print axioms energy_update_delta
#print axioms extracted_local_delta

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective
