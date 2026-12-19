import ResidualNAEQuadraticCliqueFiveClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic

open Iteration (Feasible evalInteger evalInteger_exact live_hit)
open TripleBoundary (Ports State Profile relative read scale UniformParity eval_append eval_scale scaleRows)
open FourBoundary.Closure (Preserved)

set_option maxHeartbeats 6850000

abbrev Frame := Spoke × Spoke × Spoke

def frame (ss : List Spoke) : Frame := (ss.getD 0 (0,0),ss.getD 1 (0,0),ss.getD 2 (0,0))
def ports (q : Frame) : Ports := (q.1.1,q.2.1.1,q.2.2.1)

def distinct (p : Ports) : Prop := p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def valid (p : Ports) : Bool := (p.1 != p.2.1) && ((p.1 != p.2.2) && (p.2.1 != p.2.2))

theorem valid_iff (p : Ports) : valid p = true ↔ distinct p := by simp [valid,distinct]

def amplitude (q : Frame) (s : State) : Int :=
  q.1.2 + intSpin (!s.1) q.2.1.2 + intSpin (!s.2) q.2.2.2

def table (q : Frame) : Profile :=
  (-|amplitude q (false,false)|,-|amplitude q (false,true)|,
    -|amplitude q (true,false)|,-|amplitude q (true,true)|)

def localRows (v : Nat) (q : Frame) : List Coupling :=
  [((v,q.1.1),q.1.2),((v,q.2.1.1),q.2.1.2),((v,q.2.2.1),q.2.2.2)]

def raw (v : Nat) (q : Frame) (e : Energy) : Energy :=
  let m := table q
  let patch := TripleBoundary.emit (ports q) m
  (scale m * e.1 - patch.1,patch.2 ++ scaleRows (scale m) (kept v e.2))

private theorem take_frame {ss : List Spoke} (three : ss.length = 3) :
    ss = [(frame ss).1,(frame ss).2.1,(frame ss).2.2] := by
  obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ := ss <;> simp [frame] at three ⊢

private theorem spoke_source {v : Nat} {es : List Coupling} {z : Spoke} (hit : z ∈ spokes v es) :
    z.1 ≠ v ∧ z.1 ∈ liveNames es := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
  obtain ⟨used,marked⟩ := List.mem_filter.mp hr
  have sep : r.1.1 ≠ r.1.2 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp marked).1
  have endpoints : (r.1.1 == v) = true ∨ (r.1.2 == v) = true := by
    simpa only [Bool.or_eq_true] using (Bool.and_eq_true_iff.mp marked).2
  rcases endpoints with left | right
  · have hit := beq_iff_eq.mp left
    rw [other,ite_eq_left left]
    exact ⟨fun eq => sep (hit.trans eq.symm),live_hit.mpr ⟨r,used,.inr rfl⟩⟩
  · have hit := beq_iff_eq.mp right
    have off : (r.1.1 == v) = false := Bool.eq_false_of_not_eq_true (fun yes => sep ((beq_iff_eq.mp yes).trans hit.symm))
    rw [other,off]
    exact ⟨fun eq => sep (eq.trans hit.symm),live_hit.mpr ⟨r,used,.inl rfl⟩⟩

private theorem frame_sources {v : Nat} {es : List Coupling} {q : Frame}
    (shape : spokes v es = [q.1,q.2.1,q.2.2]) :
    (∀ x ∈ [(ports q).1,(ports q).2.1,(ports q).2.2], x ≠ v ∧ x ∈ liveNames es) := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact spoke_source (show q.1 ∈ spokes v es by simp [shape])
  · exact spoke_source (show q.2.1 ∈ spokes v es by simp [shape])
  · exact spoke_source (show q.2.2 ∈ spokes v es by simp [shape])

private theorem score_local (v : Nat) (q : Frame) (a : Nat → Bool) :
    evalInteger (localRows v q) a = intSpin (a v == a (ports q).1) (amplitude q (relative (ports q) a)) := by
  cases hv : a v <;> cases ha : a q.1.1 <;> cases hb : a q.2.1.1 <;> cases hc : a q.2.2.1 <;>
    simp [localRows,evalInteger,ports,relative,amplitude,intSpin,hv,ha,hb,hc] <;> ring

private theorem read_table (q : Frame) (s : State) : read (table q) s = -|amplitude q s| := by
  rcases s with ⟨_ | _,_ | _⟩ <;> rfl

private theorem local_lower (v : Nat) (q : Frame) (a : Nat → Bool) :
    read (table q) (relative (ports q) a) ≤ evalInteger (localRows v q) a := by
  rw [score_local,read_table]
  have lower : ∀ b : Bool, ∀ x : Int, -|x| ≤ intSpin b x := by
    intro b x
    have a := le_abs_self (-x)
    have c := le_abs_self x
    rw [abs_neg] at a
    cases b <;> simp only [intSpin,ite_true,ite_false,Bool.false_eq_true] <;> omega
  exact lower ..

private def pinModel (p : Ports) (s : State) (v : Nat) : Bool :=
  if v = p.2.1 then s.1 else if v = p.2.2 then s.2 else false

private theorem pin_surjective {p : Ports} (ok : distinct p) : Function.Surjective (relative p) := by
  obtain ⟨h₁,h₂,h₃⟩ := ok
  rintro ⟨s,t⟩
  exact ⟨pinModel p (s,t),by simp [pinModel,relative,h₁,h₂,Ne.symm h₃]⟩

private theorem other_score (v : Nat) (es : List Coupling) (a : Nat → Bool) :
    evalInteger (es.filter (touches v)) a = ((spokes v es).map fun r => intSpin (a v == a r.1) r.2).sum := by
  simp only [spokes,List.map_map,Function.comp_def,evalInteger]
  congr 1
  apply List.map_congr_left
  intro r hr
  have used := (List.mem_filter.mp hr).2
  have endpoints : (r.1.1 == v) = true ∨ (r.1.2 == v) = true := by
    simpa only [Bool.or_eq_true] using (Bool.and_eq_true_iff.mp used).2
  rcases endpoints with hx | hy
  · have hx' := beq_iff_eq.mp hx
    simp [other,hx']
  · have hy' := beq_iff_eq.mp hy
    have apart := bne_iff_ne.mp (Bool.and_eq_true_iff.mp used).1
    have hx : (r.1.1 == v) = false := Bool.eq_false_of_not_eq_true (fun h => apart ((beq_iff_eq.mp h).trans hy'.symm))
    have key : other v r = r.1.1 := by simp [other,hx]
    rw [key,hy']
    cases a r.1.1 <;> cases a v <;> rfl

private theorem sum_partition {α β : Type} [AddCommMonoid β] (xs : List α) (test : α → Bool) (f : α → β) :
    (xs.map f).sum = ((xs.filter test).map f).sum + ((xs.filter fun x => !test x).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : test x <;> simp [h,ih,add_left_comm,add_assoc]

private theorem source_score {v : Nat} {es : List Coupling} {q : Frame}
    (shape : spokes v es = [q.1,q.2.1,q.2.2]) (a : Nat → Bool) :
    evalInteger es a = evalInteger (localRows v q) a + evalInteger (kept v es) a := by
  have split := sum_partition es (touches v) (fun r => intSpin (a r.1.1 == a r.1.2) r.2)
  change evalInteger es a = evalInteger (es.filter (touches v)) a + evalInteger (kept v es) a at split
  rw [other_score,shape] at split
  exact split

private theorem keep_update (v : Nat) (es : List Coupling) (a : Nat → Bool) (b : Bool) :
    evalInteger (kept v es) (Function.update a v b) = evalInteger (kept v es) a := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r hr
  have off : touches v r = false := by
    have := (List.mem_filter.mp hr).2
    simpa using this
  by_cases loop : r.1.1 = r.1.2
  · simp [loop]
  · have left : r.1.1 ≠ v := fun h => by
      simp [touches,h] at off
      exact loop (h.trans off)
    have right : r.1.2 ≠ v := fun h => by
      simp [touches,h] at off
      exact loop (off.trans h.symm)
    simp [Function.update_of_ne,left,right]

private theorem attain {v : Nat} {es : List Coupling} {q : Frame}
    (shape : spokes v es = [q.1,q.2.1,q.2.2]) (a : Nat → Bool) :
    ∃ b, relative (ports q) b = relative (ports q) a ∧
      evalInteger (localRows v q) b = read (table q) (relative (ports q) a) ∧
      evalInteger (kept v es) b = evalInteger (kept v es) a := by
  let p := ports q
  have h₁ : p.1 ≠ v := (frame_sources shape _ (by simp [p])).1
  have h₂ : p.2.1 ≠ v := (frame_sources shape _ (by simp [p])).1
  have h₃ : p.2.2 ≠ v := (frame_sources shape _ (by simp [p])).1
  let x := amplitude q (relative p a)
  let b := if 0 ≤ x then !(a p.1) else a p.1
  let out := Function.update a v b
  have same : relative p out = relative p a := by simp [relative,out,Function.update_of_ne,h₁,h₂,h₃]
  refine ⟨out,same,?_,keep_update v es a b⟩
  rw [score_local,read_table]
  change intSpin (out v == out p.1) (amplitude q (relative p out)) = -|x|
  rw [same,show out v = b by simp [out],show out p.1 = a p.1 by simp [out,Function.update_of_ne,h₁]]
  change intSpin (b == a p.1) x = -|x|
  by_cases h : 0 ≤ x
  · simp [b,h,intSpin,abs_of_nonneg h]
  · simp [b,h,intSpin,abs_of_neg (lt_of_not_ge h)]

private theorem minima {v : Nat} {es : List Coupling} {q : Frame}
    (shape : spokes v es = [q.1,q.2.1,q.2.2]) (ok : distinct (ports q)) (s : State) :
    TripleBoundary.IsConditionalMinimum (ports q) s (localRows v q) (read (table q) s) := by
  obtain ⟨a,ha⟩ := pin_surjective ok s
  obtain ⟨b,seen,equal,_⟩ := attain shape a
  rw [ha] at seen equal
  refine ⟨⟨b,seen,equal⟩,?_⟩
  intro b hb
  simpa only [hb] using local_lower v q b

private theorem parity {v : Nat} {es : List Coupling} {q : Frame}
    (shape : spokes v es = [q.1,q.2.1,q.2.2]) (ok : distinct (ports q)) : UniformParity (table q) := by
  obtain ⟨a,_,ha⟩ := (minima shape ok (false,false)).1
  have same (s : State) : (table q).1 % 2 = read (table q) s % 2 := by
    obtain ⟨b,_,hb⟩ := (minima shape ok s).1
    have h := PairBoundary.Summary.eval_parity (localRows v q) a b
    rw [ha,hb] at h
    exact h
  exact ⟨same (false,true),same (true,false),same (true,true)⟩

private theorem raw_score (v : Nat) (q : Frame) (e : Energy) (h : UniformParity (table q)) (a : Nat → Bool) :
    (TripleBoundary.emit (ports q) (table q)).1 + evalInteger (raw v q e).2 a =
      scale (table q) * (read (table q) (relative (ports q) a) + evalInteger (kept v e.2) a) := by
  simp only [raw,eval_append,eval_scale,← add_assoc]
  change PairBoundary.Summary.score (TripleBoundary.emit (ports q) (table q)) a +
    scale (table q)*evalInteger (kept v e.2) a = _
  rw [TripleBoundary.emit_score _ _ h,mul_add]

theorem raw_exact {v : Nat} {q : Frame} {e : Energy} (shape : spokes v e.2 = [q.1,q.2.1,q.2.2])
    (ok : distinct (ports q)) : Feasible (raw v q e) ↔ Feasible e := by
  let d := scale (table q)
  let c := (TripleBoundary.emit (ports q) (table q)).1
  have scores (a : Nat → Bool) : c + evalInteger (raw v q e).2 a =
      d*(read (table q) (relative (ports q) a) + evalInteger (kept v e.2) a) := raw_score v q e (parity shape ok) a
  have target : (raw v q e).1 = d*e.1-c := rfl
  have choices : d = 1 ∨ d = 2 := by by_cases h : TripleBoundary.integral (table q) = true <;> simp [d,scale,h]
  change (∃ a, energyCost a (raw v q e).2 ≤ ((raw v q e).1 : ℚ)) ↔ ∃ a, energyCost a e.2 ≤ (e.1 : ℚ)
  simp only [← evalInteger_exact,Int.cast_le,target]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,atMin,keep⟩ := attain shape a
    have orig := source_score shape b
    rw [atMin,keep] at orig
    have fitted := scores a
    rw [← orig] at fitted
    refine ⟨b,?_⟩
    rcases choices with one | two
    · rw [one] at fitted ha
      omega
    · rw [two] at fitted ha
      omega
  · rintro ⟨a,ha⟩
    have fitted := scores a
    have lower := local_lower v q a
    have orig := source_score shape a
    refine ⟨a,?_⟩
    rcases choices with one | two
    · rw [one] at fitted ⊢
      omega
    · rw [two] at fitted ⊢
      omega

private theorem mass_partition {v : Nat} {q : Frame} {es : List Coupling}
    (shape : spokes v es = [q.1,q.2.1,q.2.2]) :
    Budget.edgeMass es = Budget.edgeMass (localRows v q) + Budget.edgeMass (kept v es) := by
  have h := sum_partition es (touches v) (fun r => r.2.natAbs)
  have localMass : Budget.edgeMass (es.filter (touches v)) = ((spokes v es).map fun r => r.2.natAbs).sum := by
    simp only [Budget.edgeMass,spokes,List.map_map,Function.comp_def]
  change Budget.edgeMass es = Budget.edgeMass (es.filter (touches v)) + Budget.edgeMass (kept v es) at h
  rw [h,localMass,shape]
  rfl

private theorem scale_mass (d : Int) (xs : List Coupling) :
    Budget.edgeMass (scaleRows d xs) = d.natAbs*Budget.edgeMass xs := by
  induction xs with
  | nil => simp [scaleRows,Budget.edgeMass]
  | cons r rs ih =>
    change (d*r.2).natAbs + Budget.edgeMass (scaleRows d rs) = d.natAbs*(r.2.natAbs + Budget.edgeMass rs)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem raw_mass {v : Nat} {q : Frame} {e : Energy} (shape : spokes v e.2 = [q.1,q.2.1,q.2.2])
    (ok : distinct (ports q)) : Budget.mass (raw v q e) ≤ (scale (table q)).natAbs*Budget.mass e := by
  let d := scale (table q)
  let patch := TripleBoundary.emit (ports q) (table q)
  have small : Budget.mass patch ≤ d.natAbs*Budget.edgeMass (localRows v q) :=
    TripleBoundary.emit_mass _ (parity shape ok) (TripleBoundary.conditional_profile_bound (minima shape ok))
  have shift : (d*e.1-patch.1).natAbs ≤ d.natAbs*e.1.natAbs + patch.1.natAbs := by
    simpa only [sub_eq_add_neg,Int.natAbs_mul,Int.natAbs_neg] using Int.natAbs_add_le (d*e.1) (-patch.1)
  have split := mass_partition shape
  change (d*e.1-patch.1).natAbs + Budget.edgeMass (patch.2 ++ scaleRows d (kept v e.2)) ≤ _
  rw [show Budget.edgeMass (patch.2 ++ scaleRows d (kept v e.2)) =
    Budget.edgeMass patch.2 + Budget.edgeMass (scaleRows d (kept v e.2)) by simp [Budget.edgeMass,List.sum_append],scale_mass]
  calc
    _ ≤ d.natAbs*e.1.natAbs + Budget.mass patch + d.natAbs*Budget.edgeMass (kept v e.2) := by unfold Budget.mass; omega
    _ ≤ d.natAbs*e.1.natAbs + d.natAbs*Budget.edgeMass (localRows v q) + d.natAbs*Budget.edgeMass (kept v e.2) := by omega
    _ = _ := by rw [Nat.add_assoc,← Nat.mul_add,← split,Budget.mass,Nat.mul_add]

theorem raw_dilation {v : Nat} {q : Frame} {e : Energy} (shape : spokes v e.2 = [q.1,q.2.1,q.2.2])
    (ok : distinct (ports q)) :
    let d := scale (table q)
    (UniformModFour e.2 → d = 1 ∧ UniformModFour (raw v q e).2) ∧
      (d = 2 → UniformModFour (raw v q e).2) := by
  let m := table q
  let p := ports q
  let d := scale m
  have lift (a : Nat → Bool) : ∃ b, evalInteger e.2 b = read m (relative p a) + evalInteger (kept v e.2) a := by
    obtain ⟨b,_,hit,save⟩ := attain shape a
    exact ⟨b,by rw [source_score shape,hit,save]⟩
  change (UniformModFour e.2 → d = 1 ∧ UniformModFour (raw v q e).2) ∧
    (d = 2 → UniformModFour (raw v q e).2)
  have hm := parity shape ok
  have score (a : Nat → Bool) : (TripleBoundary.emit p m).1 + evalInteger (raw v q e).2 a =
      d*(read m (relative p a) + evalInteger (kept v e.2) a) := raw_score v q e hm a
  constructor
  · intro old
    have integral := TripleBoundary.integral_of_realizations (pin_surjective ok) old lift
    have one : d = 1 := by simp [d,scale,show TripleBoundary.integral m = true from integral]
    refine ⟨one,?_⟩
    intro a b
    obtain ⟨a',ha⟩ := lift a
    obtain ⟨b',hb⟩ := lift b
    have eqA := score a
    have eqB := score b
    rw [one,one_mul,← ha] at eqA
    rw [one,one_mul,← hb] at eqB
    have residues := old a' b'
    omega
  · intro two a b
    have aMod (s : State) : read m s % 2 = m.1 % 2 := by
      obtain ⟨h₁,h₂,h₃⟩ := hm
      rcases s with ⟨_ | _,_ | _⟩ <;> first | rfl | exact h₁.symm | exact h₂.symm | exact h₃.symm
    have rA := aMod (relative p a)
    have rB := aMod (relative p b)
    have h := PairBoundary.Summary.eval_parity (kept v e.2) a b
    have eqA := score a
    have eqB := score b
    rw [two] at eqA eqB
    omega

theorem raw_count {v : Nat} {q : Frame} {e : Energy} (shape : spokes v e.2 = [q.1,q.2.1,q.2.2]) :
    (raw v q e).2.length = e.2.length := by
  have part := sum_partition e.2 (touches v) (fun _ => (1 : Nat))
  have listCount (xs : List Coupling) : (xs.map fun _ => (1 : Nat)).sum = xs.length := by simp
  simp only [listCount] at part
  have spokeCount := congrArg List.length shape
  simp only [spokes,List.length_map,List.length_cons,List.length_nil] at spokeCount
  change (e.2.filter (touches v)).length = 3 at spokeCount
  rw [spokeCount] at part
  simpa only [raw,TripleBoundary.emit,scaleRows,List.length_append,List.length_map,List.length_cons,List.length_nil,kept]
    using part.symm

private theorem emitted_endpoint {q : Frame} {x : Nat} {r : Coupling}
    (h : r ∈ (TripleBoundary.emit (ports q) (table q)).2)
    (loc : x = r.1.1 ∨ x = r.1.2) : x ∈ [(ports q).1,(ports q).2.1,(ports q).2.2] := by
  simp only [TripleBoundary.emit,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> rcases loc with rfl | rfl <;> simp

theorem raw_names {v : Nat} {q : Frame} {e : Energy} (shape : spokes v e.2 = [q.1,q.2.1,q.2.2]) :
    liveNames (raw v q e).2 ⊆ liveNames e.2 := by
  intro x hx
  obtain ⟨r,hit,loc⟩ := live_hit.mp hx
  change r ∈ (TripleBoundary.emit (ports q) (table q)).2 ++ scaleRows (scale (table q)) (kept v e.2) at hit
  rcases List.mem_append.mp hit with emitted | original
  · exact (frame_sources shape _ (emitted_endpoint emitted loc)).2
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp original
    exact live_hit.mpr ⟨s,(List.mem_filter.mp hs).1,loc⟩

def rewriteAt (e : Energy) (v : Nat) : Option Energy :=
  let ss := spokes v e.2
  let q := frame ss
  if (ss.length == 3) && valid (ports q) then
    let out := Budget.normalize (raw v q e)
    if (liveNames out.2).contains v then none else some out
  else none

private theorem incident_key {v : Nat} {r : Coupling} (ordered : r.1.1 < r.1.2)
    (hit : touches v r = true) : edge v (other v r) = r.1 := by
  have endpoints : (r.1.1 == v) = true ∨ (r.1.2 == v) = true := by
    simpa only [Bool.or_eq_true] using (Bool.and_eq_true_iff.mp hit).2
  rcases endpoints with left | right
  · have atLeft := beq_iff_eq.mp left
    rw [← atLeft]
    simp [other,edge,ordered.le]
  · have atRight := beq_iff_eq.mp right
    rw [← atRight]
    simp [other,edge,ordered.ne,not_le_of_gt ordered]

private theorem spokes_distinct {e : Energy} (canon : Fixed.Canonical e.2) (v : Nat) :
    ((spokes v e.2).map Prod.fst).Nodup := by
  let selected := e.2.filter (touches v)
  have sub : selected.Sublist e.2 := List.filter_sublist
  have unique : (selected.map Prod.fst).Nodup := canon.1.sublist (sub.map Prod.fst)
  simp only [spokes,List.map_map,Function.comp_def]
  change (selected.map (other v)).Nodup
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at unique ⊢
  apply List.Pairwise.imp_of_mem _ unique
  intro a b ha hb different eq
  obtain ⟨ha',haTouch⟩ := List.mem_filter.mp ha
  obtain ⟨hb',hbTouch⟩ := List.mem_filter.mp hb
  have keyA := incident_key (canon.2 a ha').1 haTouch
  have keyB := incident_key (canon.2 b hb').1 hbTouch
  exact different (keyA.symm.trans ((congrArg (edge v) eq).trans keyB))

theorem canonical_cubic_total {e : Energy} (canon : Fixed.Canonical e.2) {v : Nat}
    (three : (spokes v e.2).length = 3) : ∃ out, rewriteAt e v = some out := by
  let q := frame (spokes v e.2)
  let out := Budget.normalize (raw v q e)
  have shape : spokes v e.2 = [q.1,q.2.1,q.2.2] := take_frame three
  have noDup := spokes_distinct canon v
  rw [shape] at noDup
  have ok : distinct (ports q) := by simpa [distinct,ports,and_assoc] using noDup
  have absent : v ∉ liveNames out.2 := by
    intro live
    obtain ⟨r,used,atV⟩ := live_hit.mp (Budget.normalize_names (raw v q e) live)
    change r ∈ (TripleBoundary.emit (ports q) (table q)).2 ++ scaleRows (scale (table q)) (kept v e.2) at used
    rcases List.mem_append.mp used with newEdge | oldEdge
    · exact (frame_sources shape _ (emitted_endpoint newEdge atV)).1 rfl
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp oldEdge
      obtain ⟨inside,skip⟩ := List.mem_filter.mp hs
      have notLoop := Nat.ne_of_lt (canon.2 s inside).1
      rcases atV with left | right
      · have endpoint : s.1.1 = v := left.symm
        have miss : touches v s = true :=
          Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr notLoop,by simp [endpoint]⟩
        simp [miss] at skip
      · have endpoint : s.1.2 = v := right.symm
        have miss : touches v s = true :=
          Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr notLoop,by simp [endpoint]⟩
        simp [miss] at skip
  refine ⟨out,?_⟩
  change (if ((spokes v e.2).length == 3) && valid (ports q) then
    if (liveNames out.2).contains v then none else some out else none) = _
  simp [three,(valid_iff _).mpr ok,absent]

theorem rewrite_properties {e r : Energy} {v : Nat} (hit : rewriteAt e v = some r) :
    Preserved e r ∧ v ∉ liveNames r.2 ∧ Fixed.Canonical r.2 := by
  let q := frame (spokes v e.2)
  let old := raw v q e
  let out := Budget.normalize old
  change (if ((spokes v e.2).length == 3) && valid (ports q) then
    if (liveNames out.2).contains v then none else some out else none) = some r at hit
  split at hit
  · rename_i ready
    split at hit
    · contradiction
    · rename_i absent
      have eq : r = out := (Option.some.inj hit).symm
      obtain ⟨len,good⟩ := Bool.and_eq_true_iff.mp ready
      have shape := take_frame (beq_iff_eq.mp len)
      have ok := (valid_iff _).mp good
      let d := scale (table q)
      have signs := raw_dilation shape ok
      have earlier (h : UniformModFour e.2) : d = 1 ∧ UniformModFour r.2 := by
        obtain ⟨one,now⟩ := signs.1 h
        exact ⟨one,eq.symm ▸ normalize_uniform_mod_four now⟩
      have later (two : d = 2) : UniformModFour r.2 := eq.symm ▸ normalize_uniform_mod_four (signs.2 two)
      have bound : Budget.mass r ≤ d.natAbs*Budget.mass e :=
        eq.symm ▸ (Budget.transport_mass [] old).trans (raw_mass shape ok)
      have casesD : d = 1 ∨ d = 2 := by
        by_cases h : TripleBoundary.integral (table q) = true <;> simp [d,scale,h]
      have count : r.2.length ≤ e.2.length := by rw [eq,← raw_count shape]; exact Budget.transport_count [] old
      have names : liveNames r.2 ⊆ liveNames e.2 := by
        rw [eq]
        exact fun _ hv => raw_names shape (Budget.normalize_names old hv)
      exact ⟨.of_dilation (eq.symm ▸ (Budget.normalize_feasible old).trans (raw_exact shape ok)) count names
        casesD earlier later bound,eq.symm ▸ (fun h => absent (List.contains_iff_mem.mpr h)),
        eq.symm ▸ Fixed.normalize_canonical old⟩
  · contradiction

def next (e : Energy) : Option Energy := (liveNames e.2).findSome? (rewriteAt e)

theorem next_properties {e r : Energy} (hit : next e = some r) :
    Preserved e r ∧ (liveNames r.2).length < (liveNames e.2).length ∧ Fixed.Canonical r.2 := by
  obtain ⟨pre,v,post,split,chosen,_⟩ := List.findSome?_eq_some_iff.mp hit
  have present : v ∈ liveNames e.2 := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨same,gone,canon⟩ := rewrite_properties chosen
  have covered : v :: liveNames r.2 ⊆ liveNames e.2 := by
    intro x h
    rcases List.mem_cons.mp h with rfl | old
    · exact present
    · exact same.names old
  have count := (List.nodup_cons.mpr ⟨gone,Iteration.live_nodup _⟩).length_le_of_subset covered
  exact ⟨same,Nat.lt_of_succ_le count,canon⟩

#print axioms raw_exact
#print axioms raw_mass
#print axioms raw_dilation
#print axioms raw_count
#print axioms canonical_cubic_total
#print axioms rewrite_properties
#print axioms next_properties

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Cubic
