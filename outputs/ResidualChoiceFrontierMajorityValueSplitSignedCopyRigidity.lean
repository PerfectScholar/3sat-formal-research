import ResidualChoiceFrontierMajorityValueSplitSignedCopyExtension

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies

def DistinctPins (r : Local) : Prop :=
  (firstSite r).pin ≠ (middleSite r).pin ∧ (firstSite r).pin ≠ (finalSite r).pin ∧
    (middleSite r).pin ≠ (finalSite r).pin

private abbrev Colors := Value × Value × Value

private def put (r : Local) (w : Colors) : Assignment := fun p =>
  if p = (firstSite r).pin then switch (firstSite r).turn w.1
  else if p = (middleSite r).pin then switch (middleSite r).turn w.2.1
  else if p = (finalSite r).pin then switch (finalSite r).turn w.2.2 else escape

private theorem put_first (r : Local) (w : Colors) :
    put r w (firstSite r).pin = switch (firstSite r).turn w.1 := by simp [put]

private theorem put_middle {r : Local} (d : DistinctPins r) (w : Colors) :
    put r w (middleSite r).pin = switch (middleSite r).turn w.2.1 := by simp [put,Ne.symm d.1]

private theorem put_final {r : Local} (d : DistinctPins r) (w : Colors) :
    put r w (finalSite r).pin = switch (finalSite r).turn w.2.2 := by
  simp [put,Ne.symm d.2.1,Ne.symm d.2.2]

private theorem put_valid {r : Local} (d : DistinctPins r) (w : Colors)
    (valid : [w.1,w.2.1,w.2.2] ∈ SignedBarrier.singlePortNAE.2) : eval (table r) (put r w) = true := by
  change (rows r.2.2).contains [put r w (firstSite r).pin,put r w (middleSite r).pin,
    put r w (finalSite r).pin] = true
  rw [put_first,put_middle d,put_final d,List.contains_iff_mem]
  exact List.mem_map.mpr ⟨_,valid,rfl⟩

private theorem vote_except (op : Operations) (p : Nat) (a b c exception out common : Value)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    op.apply p (if a = exception then out else common) (if b = exception then out else common)
      (if c = exception then out else common) = common := by
  by_cases ha : a = exception
  · simp only [ite_eq_left ha,ite_eq_right (ha ▸ Ne.symm ab),ite_eq_right (ha ▸ Ne.symm ac),op.right]
  by_cases hb : b = exception
  · simp only [ite_eq_right ha,ite_eq_left hb,ite_eq_right (hb ▸ Ne.symm bc),op.middle]
  · simp only [ite_eq_right ha,ite_eq_right hb,op.left]

private theorem switch_if (k : Bool) (x exception a b : Value) :
    switch k (if x = exception then a else b) = if x = exception then switch k a else switch k b := by
  by_cases h : x = exception <;> simp [h]

private def firstTestA (x : Value) : Colors := (x,before,if x = before then before else escape)

private def firstTestB (x : Value) : Colors :=
  (x,if x = after then before else escape,if x = before then before else if x = after then escape else after)

private def finalTestA (x : Value) : Colors := (if x = before then before else escape,escape,x)

private def finalTestB (x : Value) : Colors :=
  (if x = before then before else escape,if x = after then escape else before,x)

private theorem testA_first (x : Value) :
    [x,(firstTestA x).2.1,(firstTestA x).2.2] ∈ SignedBarrier.singlePortNAE.2 := by
  rcases x with _ | (_ | _) <;> decide

private theorem testB_first (x : Value) :
    [x,(firstTestB x).2.1,(firstTestB x).2.2] ∈ SignedBarrier.singlePortNAE.2 := by
  rcases x with _ | (_ | _) <;> decide

private theorem testA_final (x : Value) :
    [(finalTestA x).1,(finalTestA x).2.1,x] ∈ SignedBarrier.singlePortNAE.2 := by
  rcases x with _ | (_ | _) <;> decide

private theorem testB_final (x : Value) :
    [(finalTestB x).1,(finalTestB x).2.1,x] ∈ SignedBarrier.singlePortNAE.2 := by
  rcases x with _ | (_ | _) <;> decide

private theorem bound_code {a : Assignment} {p c : Site} {b : Bool}
    (codeEq : a p.pin = switch p.turn (code (decode (a p.pin)) (decode (a c.pin))))
    (need : decode (a p.pin) = false → decode (a c.pin) = b) :
    a p.pin = escape ∨ a p.pin = switch p.turn (code false b) := by
  cases own : decode (a p.pin)
  · exact .inr (by rwa [own,need own] at codeEq)
  · exact .inl (by simpa [own,code] using codeEq)

private theorem intersection_escape {w : Value} {k : Bool}
    (a : w = escape ∨ w = switch k after) (b : w = escape ∨ w = switch k before) : w = escape := by
  rcases a with on | x
  · exact on
  rcases b with on | y
  · exact on
  · exact ((by decide : after ≠ before) (switch_injective k (x.symm.trans y))).elim

theorem first_forces_escape {op : Operations} {r : Local} (d : DistinctPins r)
    (closed : TableClosedBy op (table r)) : SignedBarrier.EscapeTie op (firstSite r).pin := by
  intro a b c ab ac bc
  let p := firstSite r
  let q := middleSite r
  let s := finalSite r
  let n := switch p.turn
  have nab : n a ≠ n b := fun eq => ab (switch_injective _ eq)
  have nac : n a ≠ n c := fun eq => ac (switch_injective _ eq)
  have nbc : n b ≠ n c := fun eq => bc (switch_injective _ eq)
  let x := combineBy op (put r (firstTestA (n a))) (put r (firstTestA (n b))) (put r (firstTestA (n c)))
  let y := combineBy op (put r (firstTestB (n a))) (put r (firstTestB (n b))) (put r (firstTestB (n c)))
  have xOK : eval (table r) x = true := closed _ _ _ (put_valid d _ (testA_first _))
    (put_valid d _ (testA_first _)) (put_valid d _ (testA_first _))
  have yOK : eval (table r) y = true := closed _ _ _ (put_valid d _ (testB_first _))
    (put_valid d _ (testB_first _)) (put_valid d _ (testB_first _))
  have xOwn : x p.pin = op.apply p.pin a b c := by simp only [x,combineBy,p,put_first,firstTestA,n,switch_twice]
  have yOwn : y p.pin = op.apply p.pin a b c := by simp only [y,combineBy,p,put_first,firstTestB,n,switch_twice]
  have xOther : decode (x s.pin) = true := by
    simp only [x,combineBy,s,put_final d,firstTestA,switch_if,switch_escape]
    rw [vote_except op _ _ _ _ before _ escape nab nac nbc,decode_escape]
  have yOther : decode (y q.pin) = true := by
    simp only [y,combineBy,q,put_middle d,firstTestB,switch_if,switch_escape]
    rw [vote_except op _ _ _ _ after _ escape nab nac nbc,decode_escape]
  have xSpec := (table_exact r x).mp xOK
  have ySpec := (table_exact r y).mp yOK
  have boundA : x p.pin = escape ∨ x p.pin = switch p.turn after :=
    bound_code (p := p) (c := s) xSpec.2.1 (fun _ => xOther)
  have boundB : y p.pin = escape ∨ y p.pin = switch p.turn before := by
    apply bound_code (p := p) (c := s) (b := false) ySpec.2.1
    intro off
    have clause : decode (y p.pin) = decode (y q.pin) ∨ decode (y p.pin) = decode (y s.pin) := ySpec.1
    rw [off,yOther] at clause
    exact (clause.resolve_left (by decide)).symm
  rw [xOwn] at boundA
  rw [yOwn] at boundB
  exact intersection_escape boundA boundB

theorem final_forces_escape {op : Operations} {r : Local} (d : DistinctPins r)
    (closed : TableClosedBy op (table r)) : SignedBarrier.EscapeTie op (finalSite r).pin := by
  intro a b c ab ac bc
  let p := firstSite r
  let q := middleSite r
  let s := finalSite r
  let n := switch s.turn
  have nab : n a ≠ n b := fun eq => ab (switch_injective _ eq)
  have nac : n a ≠ n c := fun eq => ac (switch_injective _ eq)
  have nbc : n b ≠ n c := fun eq => bc (switch_injective _ eq)
  let x := combineBy op (put r (finalTestA (n a))) (put r (finalTestA (n b))) (put r (finalTestA (n c)))
  let y := combineBy op (put r (finalTestB (n a))) (put r (finalTestB (n b))) (put r (finalTestB (n c)))
  have xOK : eval (table r) x = true := closed _ _ _ (put_valid d _ (testA_final _))
    (put_valid d _ (testA_final _)) (put_valid d _ (testA_final _))
  have yOK : eval (table r) y = true := closed _ _ _ (put_valid d _ (testB_final _))
    (put_valid d _ (testB_final _)) (put_valid d _ (testB_final _))
  have xOwn : x s.pin = op.apply s.pin a b c := by simp only [x,combineBy,s,put_final d,finalTestA,n,switch_twice]
  have yOwn : y s.pin = op.apply s.pin a b c := by simp only [y,combineBy,s,put_final d,finalTestB,n,switch_twice]
  have xOther : decode (x p.pin) = true := by
    simp only [x,combineBy,p,put_first,finalTestA,switch_if,switch_escape]
    rw [vote_except op _ _ _ _ before _ escape nab nac nbc,decode_escape]
  have yOther : decode (y q.pin) = false := by
    simp only [y,combineBy,q,put_middle d,finalTestB,switch_if,switch_escape]
    rw [vote_except op _ _ _ _ after escape _ nab nac nbc,switch_reads,decode_before]
  have xSpec := (table_exact r x).mp xOK
  have ySpec := (table_exact r y).mp yOK
  have boundA : x s.pin = escape ∨ x s.pin = switch s.turn after :=
    bound_code (p := s) (c := p) xSpec.2.2.2 (fun _ => xOther)
  have boundB : y s.pin = escape ∨ y s.pin = switch s.turn before := by
    apply bound_code (p := s) (c := p) (b := false) ySpec.2.2.2
    intro off
    have clause : decode (y p.pin) = decode (y q.pin) ∨ decode (y p.pin) = decode (y s.pin) := ySpec.1
    exact clause.elim (fun h => h.trans yOther) (fun h => h.trans off)
  rw [xOwn] at boundA
  rw [yOwn] at boundB
  exact intersection_escape boundA boundB

theorem faithful_of_locally_closed_extension {op : Operations} {f : Layout} {origin : Nat → Nat}
    {R : Assignment → Prop} (distinct : ∀ r ∈ f,DistinctPins r)
    (localClosure : ∀ r ∈ f,TableClosedBy op (table r)) (closed : ClosedBy op R)
    (tracks : Tracks f origin R) (blocks : Includes f R) (covers : Covers f origin R) : Faithful (source f) :=
  faithful_of_extension closed tracks blocks (fun r used =>
    ⟨first_forces_escape (distinct r used) (localClosure r used),
      final_forces_escape (distinct r used) (localClosure r used)⟩) covers

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies
