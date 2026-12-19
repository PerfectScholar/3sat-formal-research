import ResidualNAEQuadraticCliqueRecover
import ResidualNAEQuadraticCliqueCompilerMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled

set_option maxHeartbeats 4600000

def scaleRow (d : Nat) (r : Coupling) : Coupling := (r.1, 2*(d : Int)*r.2)

def scaleRows (d : Nat) (es : List Coupling) : List Coupling := es.map (scaleRow d)

def denominator (es : List Coupling) (a : Nat × Nat × Nat) : Nat :=
  weightAt es (edge a.1 a.2.1) * weightAt es (edge a.1 a.2.2) * weightAt es (edge a.2.1 a.2.2)

def score (es : List Coupling) (a : Nat × Nat × Nat) (v : Nat) : Nat :=
  if v == a.1 then weightAt es (edge a.1 a.2.1) * weightAt es (edge a.1 a.2.2)
  else weightAt es (edge a.1 v) * weightAt es (edge a.2.1 a.2.2)

abbrev Factors := Nat × List VertexWeight

def candidate (es : List Coupling) (names : List Nat) : Factors :=
  let anchors := anchorNames names
  (denominator es anchors,label names (score es anchors))

def accepted (es : List Coupling) (fs : Factors) : Bool :=
  decide (0 < fs.1) && validate (scaleRows fs.1 es) fs.2

def recoverOn (es : List Coupling) (names : List Nat) : Option Factors :=
  let fs := candidate es names
  if accepted es fs then some fs else none

def Fits (es : List Coupling) (names : List Nat) (fs : Factors) : Prop :=
  0 < fs.1 ∧ fs.2.map Prod.fst = names ∧ 3 ≤ fs.2.length ∧
    (∀ r ∈ fs.2, 0 < r.2) ∧ (scaleRows fs.1 es).Perm (weightedRows fs.2)

def Representable (es : List Coupling) (names : List Nat) : Prop :=
  ∃ d : Nat, ∃ w : Nat → Nat, 0 < d ∧ (∀ v ∈ names, 0 < w v) ∧
    (scaleRows d es).Perm (weightedRows (label names w))

@[simp] theorem scale_keys (d : Nat) (es : List Coupling) :
    (scaleRows d es).map Prod.fst = es.map Prod.fst := by
  simp [scaleRows,scaleRow,List.map_map,Function.comp_def]

private theorem label_keys (names : List Nat) (w : Nat → Nat) : (label names w).map Prod.fst = names := by
  simp [label,List.map_map,Function.comp_def]

theorem recover_exact {es : List Coupling} {names : List Nat} {fs : Factors}
    (canon : Fixed.Canonical es) (result : recoverOn es names = some fs) : Fits es names fs := by
  cases ok : accepted es (candidate es names) with
  | false => simp [recoverOn,ok] at result
  | true =>
    have shape : candidate es names = fs := Option.some.inj (by simpa [recoverOn,ok] using result)
    have read : accepted es fs = true := shape ▸ ok
    obtain ⟨pos,valid⟩ := Bool.and_eq_true_iff.mp read
    have facts : ((decide (3 ≤ fs.2.length) && fs.2.all (fun r => decide (0 < r.2))) &&
        ((scaleRows fs.1 es).length == (weightedRows fs.2).length)) &&
        (scaleRows fs.1 es).all (weightedRows fs.2).contains = true := valid
    obtain ⟨start,rows⟩ := Bool.and_eq_true_iff.mp facts
    obtain ⟨enough,card⟩ := Bool.and_eq_true_iff.mp start
    obtain ⟨size,positive⟩ := Bool.and_eq_true_iff.mp enough
    have distinct : (scaleRows fs.1 es).Nodup := List.Nodup.of_map Prod.fst (by simpa using canon.1)
    have covers : scaleRows fs.1 es ⊆ weightedRows fs.2 := fun r hr =>
      List.contains_iff_mem.mp (List.all_eq_true.mp rows r hr)
    have keys : fs.2.map Prod.fst = names := by rw [← shape]; exact label_keys _ _
    exact ⟨of_decide_eq_true pos,keys,of_decide_eq_true size,
      fun r hr => of_decide_eq_true (List.all_eq_true.mp positive r hr),
      (distinct.subperm covers).perm_of_length_le (beq_iff_eq.mp card).symm.le⟩

private theorem coefficient {es : List Coupling} {names : List Nat} {d : Nat} {w : Nat → Nat}
    (canon : Fixed.Canonical es) (shape : (scaleRows d es).Perm (weightedRows (label names w)))
    {u v : Nat} (hu : u ∈ names) (hv : v ∈ names) (different : u ≠ v) :
    d*weightAt es (edge u v) = w u*w v := by
  have found := product_present shape hu hv different
  obtain ⟨r,inside,eq⟩ := List.mem_map.mp found
  have key : r.1 = edge u v := congrArg Prod.fst eq
  have absolute := congrArg (fun row : Coupling => row.2.natAbs) eq
  change (2*(d : Int)*r.2).natAbs = (2*(w u : Int)*(w v : Int)).natAbs at absolute
  norm_num [Int.natAbs_mul] at absolute
  unfold weightAt
  rw [← key,find_key canon.1 inside]
  change d*r.2.natAbs = w u*w v
  exact Nat.eq_of_mul_eq_mul_left (n := 2) (by decide) (by simpa only [Nat.mul_assoc] using absolute)

private theorem pair_info {names : List Nat} (unique : names.Nodup) {p : Nat × Nat} (h : p ∈ pairs names) :
    p.1 ∈ names ∧ p.2 ∈ names ∧ p.1 ≠ p.2 := by
  induction names with
  | nil => simp [pairs,tails] at h
  | cons x xs ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp unique
    rw [pairs_cons,List.mem_append] at h
    rcases h with first | rest
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp first
      refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy,?_⟩
      intro eq
      change x = y at eq
      exact off (eq.symm ▸ hy)
    · obtain ⟨a,b,c⟩ := ih nd rest
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c⟩

private theorem row_read {es : List Coupling} (canon : Fixed.Canonical es) {r : Coupling} (inside : r ∈ es) :
    weightAt es r.1 = r.2.natAbs := by simp [weightAt,find_key canon.1 inside]

private theorem scale_candidate {es : List Coupling} {names : List Nat}
    (canon : Fixed.Canonical es) (unique : names.Nodup) (enough : 3 ≤ names.length)
    (possible : Representable es names) : Fits es names (candidate es names) := by
  obtain ⟨d,w,dp,wp,shape⟩ := possible
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ := names <;> simp at enough
  let ns := a::b::c::rest
  let z := score es (a,b,c)
  let D := denominator es (a,b,c)
  let P := w a*w b*w c
  have ha : a ∈ ns := by simp [ns]
  have hb : b ∈ ns := by simp [ns]
  have hc : c ∈ ns := by simp [ns]
  have first := List.nodup_cons.mp unique
  have second := List.nodup_cons.mp first.2
  have ab : a ≠ b := fun eq => first.1 (by simp [eq])
  have ac : a ≠ c := fun eq => first.1 (by simp [eq])
  have bc : b ≠ c := fun eq => second.1 (by simp [eq])
  have rAB := coefficient canon shape ha hb ab
  have rAC := coefficient canon shape ha hc ac
  have rBC := coefficient canon shape hb hc bc
  have prodPos : 0 < P := Nat.mul_pos (Nat.mul_pos (wp a ha) (wp b hb)) (wp c hc)
  have scale : d^3*D = P^2 := calc
    _ = (d*weightAt es (edge a b))*(d*weightAt es (edge a c))*(d*weightAt es (edge b c)) := by
      dsimp [D,denominator]
      ring
    _ = P^2 := by rw [rAB,rAC,rBC]; dsimp [P]; ring
  have scalePos : 0 < D := by
    by_contra! zero
    have hz : D = 0 := by omega
    have pos := Nat.pow_pos prodPos (n := 2)
    simp [hz] at scale
    exact (Nat.ne_of_gt pos) scale.symm
  have read (x : Nat) (live : x ∈ ns) : d^2*z x = P*w x := by
    by_cases same : x = a
    · subst x
      calc
        _ = (d*weightAt es (edge a b))*(d*weightAt es (edge a c)) := by
          simp [z,score]
          ring
        _ = _ := by rw [rAB,rAC]; dsimp [P]; ring
    · have miss : (x == a) = false := Bool.eq_false_of_not_eq_true (fun h => same (beq_iff_eq.mp h))
      calc
        _ = (d*weightAt es (edge a x))*(d*weightAt es (edge b c)) := by
          simp [z,score,miss]
          ring
        _ = _ := by rw [coefficient canon shape ha live (Ne.symm same),rBC]; dsimp [P]; ring
  have check (u v : Nat) (hu : u ∈ ns) (hv : v ∈ ns) (different : u ≠ v) :
      z u*z v = D*weightAt es (edge u v) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos dp (n := 4))
    calc
      _ = (d^2*z u)*(d^2*z v) := by ring
      _ = P^2*(w u*w v) := by rw [read u hu,read v hv]; ring
      _ = _ := by rw [← scale,← coefficient canon shape hu hv different]; ring
  change Fits es ns (D,label ns z)
  have len : 3 ≤ (label ns z).length := by simp [label,ns]
  refine ⟨scalePos,label_keys ..,len,?_,?_⟩
  · intro r seen
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp seen
    have prod := Nat.mul_pos prodPos (wp x hx)
    change 0 < z x
    by_contra! zero
    have hz : z x = 0 := by omega
    have formula := read x hx
    rw [hz,Nat.mul_zero] at formula
    exact (Nat.ne_of_gt prod) formula.symm
  · have nd : (scaleRows D es).Nodup := List.Nodup.of_map Prod.fst (by simpa using canon.1)
    have total : (weightedRows (label ns z)).length = (scaleRows D es).length := by
      have size := shape.length_eq
      simp only [scaleRows,weightedRows,label,pairs_map,List.length_map] at size ⊢
      exact size.symm
    apply (nd.subperm ?_).perm_of_length_le total.le
    intro rr inside
    obtain ⟨row,original,rfl⟩ := List.mem_map.mp inside
    have src : scaleRow d row ∈ weightedRows (label ns w) := shape.mem_iff.mp (List.mem_map_of_mem original)
    simp only [weightedRows,label,pairs_map,List.map_map] at src ⊢
    obtain ⟨p,inPairs,rowEq⟩ := List.mem_map.mp src
    obtain ⟨u,v⟩ := p
    obtain ⟨hu,hv,apart⟩ := pair_info unique inPairs
    have key : edge u v = row.1 := congrArg Prod.fst rowEq
    have coeff : (2 : Int)*(w u : Int)*(w v : Int) = 2*(d : Int)*row.2 := congrArg Prod.snd rowEq
    have rowPos : 0 < row.2 := by
      have prod : 0 < (2 : Int)*(w u : Int)*(w v : Int) := by
        exact mul_pos (mul_pos (by decide) (by exact_mod_cast wp u hu)) (by exact_mod_cast wp v hv)
      rw [coeff] at prod
      exact pos_of_mul_pos_right prod (by positivity)
    have factors := check u v hu hv apart
    rw [key,row_read canon original] at factors
    have exactWeight : (z u : Int)*(z v : Int) = (D : Int)*row.2 := by
      have cast : (z u : Int)*(z v : Int) = (D : Int)*(row.2.natAbs : Int) := by exact_mod_cast factors
      rwa [Int.natAbs_of_nonneg rowPos.le] at cast
    refine List.mem_map.mpr ⟨(u,v),inPairs,?_⟩
    change (edge u v,2*(z u : Int)*(z v : Int)) = (row.1,2*(D : Int)*row.2)
    exact Prod.ext key (by linear_combination 2*exactWeight)

theorem recover_complete {es : List Coupling} {names : List Nat} (canon : Fixed.Canonical es)
    (unique : names.Nodup) (enough : 3 ≤ names.length) (shape : Representable es names) :
    recoverOn es names = some (candidate es names) := by
  obtain ⟨positive,_,len,active,perm⟩ := scale_candidate canon unique enough shape
  have yes : accepted es (candidate es names) = true := by
    simp only [accepted,validate,Bool.and_eq_true_iff]
    exact ⟨decide_eq_true positive,⟨⟨⟨decide_eq_true len,
      List.all_eq_true.mpr (fun r hr => decide_eq_true (active r hr))⟩,beq_iff_eq.mpr perm.length_eq⟩,
      List.all_eq_true.mpr (fun r hr => List.contains_iff_mem.mpr (perm.mem_iff.mp hr))⟩⟩
  simp [recoverOn,yes]

#print axioms recover_exact
#print axioms recover_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled
