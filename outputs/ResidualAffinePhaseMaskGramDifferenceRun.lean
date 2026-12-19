import ResidualAffinePhaseMaskGramDifferenceNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)

def compact (ts : Table) : Table :=
  if 3 ≤ ts.length then (recognize (ts,1)).elim (Support.compact ts) id else Support.compact ts

theorem compact_value (ts : Table) (a : Assignment) : value a (compact ts) = value a ts := by
  unfold compact
  split
  · cases h : recognize (ts,1) with
    | none => exact Support.compact_value ts a
    | some _ => exact recognize_value h a
  · exact Support.compact_value ts a

def advance (cap : Nat) (curr : Option Table) (c : Row) : Option Table :=
  curr.bind fun ts => Parallel.polish cap (compact (step ts c))

def bounded (cap : Nat) (q : Query) : Option Table :=
  q.2.foldl (advance cap) (clip cap (start q.1))

theorem bounded_value {cap : Nat} {q : Query} {out : Table} (hit : bounded cap q = some out) (a : Assignment) :
    value a out = value a (run q.1 q.2) := by
  have replay (state : Option Table) (f : CNF Nat) :
      f.foldl (advance cap) state = some out →
        ∃ ts, state = some ts ∧ value a out = if f.eval a = true then value a ts else 0 := by
    induction f generalizing state with
    | nil => intro h; exact ⟨out,h,by simp⟩
    | cons c cs ih =>
      intro h
      obtain ⟨t,next,law⟩ := ih _ h
      cases state with
      | none => simp [advance] at next
      | some ts =>
        refine ⟨ts,rfl,?_⟩
        rw [law,Parallel.polish_value next a,compact_value,step_value,CNF.eval_cons]
        cases c.eval a <;> cases CNF.eval a cs <;> rfl
  obtain ⟨ts,seed,law⟩ := replay _ q.2 hit
  have eq : ts = start q.1 := by
    by_cases h : (encTable (start q.1)).length ≤ cap <;> simp_all [clip]
  rw [law,eq,run,SignedCoverStream.fold_value]

def decideBounded (cap : Nat) (q : Query) : Option Bool :=
  (bounded cap q).map fun ts => decide (total ts ≠ 0)

theorem decideBounded_exact {cap : Nat} {q : Query} {b : Bool} (h : decideBounded cap q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  obtain ⟨out,hit,eq⟩ := Option.map_eq_some_iff.mp h
  change decide (total out ≠ 0) = b at eq
  rw [← eq,decide_eq_true_eq]
  exact (not_congr ((Parallel.equal_total_zero (bounded_value hit)).trans (run_total_zero q))).trans not_not

set_option maxHeartbeats 1750000

private abbrev T := encTable
private abbrev E := encEntry
private abbrev B := encBool
private abbrev U := encUnary
private abbrev O := encOption T
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev H := encPair U Q
private abbrev R := BatchBinary.encRow
private abbrev Route := encOption B

attribute [local irreducible] recognize Support.compact in
theorem compact_poly : ComputableInPolyTime compact T T := by
  let ready := unary_le' (const 3) (length_list E)
  let requested := recognize_poly.comp (id'.prod (const (1 : Int) (encOut := encIntBin)))
  have attempt := optionElimWithInput (body := fun (_ : Table) out => out)
    requested Support.compact_poly (snd T T)
  exact ite_decide ready attempt Support.compact_poly

attribute [local irreducible] Parallel.polish compact step in
theorem advance_poly : ComputableInPolyTime (fun p : (Nat × Option Table) × Row => advance p.1.1 p.1.2 p.2)
    (encPair (encPair U O) R) O := by
  let ctx := fst (encPair (encPair U O) R) T
  let arg := snd (encPair (encPair U O) R) T
  have next := compact_poly.comp (step_poly.comp (arg.prod ctx.snd'))
  have body := Parallel.polish_poly.comp (ctx.fst'.fst'.prod next)
  have prog := optionElimWithInput
    (body := fun (p : (Nat × Option Table) × Row) ts => Parallel.polish p.1.1 (compact (step ts p.2)))
    (fst (encPair U O) R).snd' (const none) body
  exact prog.of_enc_eq (fun p => by cases p.1.2 <;> rfl)

private theorem advance_growth (cap : Nat) (s : Option Table) (c : Row) :
    (O (advance cap s c)).length ≤ (O s).length + (cap+1) := by
  cases s with
  | none => simp [advance]
  | some ts =>
    cases hit : Parallel.polish cap (compact (step ts c)) with
    | none => simp [advance,hit,O]
    | some out =>
      have h := Parallel.polish_fits hit
      change (T out).length ≤ cap at h
      simp only [advance,Option.bind_some,hit,O,encOption_some,List.length_cons]
      omega

theorem bounded_poly : ComputableInPolyTime (fun p : Nat × Query => bounded p.1 p.2) H O := by
  let ctx := fst (encPair H O) R
  let q := snd U Q
  have init := cons' (q.fst'.prod (const (1 : Int) (encOut := encIntBin))) (const ([] : Table))
  have seed := SignedCoverStream.clip_poly.comp ((fst U Q).prod init)
  have update := advance_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair H O) R))
  refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := O)
    (list := fun p : Nat × Query => p.2.2) (step := fun p : Nat × Query => advance p.1)
    (growth := fun p => p.1 + 1) seed ⟨q.snd',update,inferInstance,inferInstance⟩ ⟨?_,?_⟩
  · have h : PolyBounded (fun p : Nat × Query => (H p).length) Prod.fst := by
      simpa only [U,encUnary_apply,List.length_replicate] using (fst U Q).polyBounded_length
    exact h.add (.const 1)
  · exact fun p s c _ => advance_growth p.1 s c

attribute [local irreducible] bounded total in
theorem decideBounded_poly : ComputableInPolyTime (fun p : Nat × Query => decideBounded p.1 p.2) H Route := by
  let weight := total_poly.comp (snd H T)
  have body : ComputableInPolyTime (fun p : (Nat × Query) × Table => some (decide (total p.2 ≠ 0)))
      (encPair H T) Route := by
    apply ((optionSome B).comp (bool_not.comp (intBin_isZero.comp weight))).of_enc_eq
    intro p
    simp
  have prog := optionElimWithInput (body := fun (_ : Nat × Query) ts => some (decide (total ts ≠ 0)))
    bounded_poly (const none) body
  exact prog.of_enc_eq (fun p => by unfold decideBounded; cases bounded p.1 p.2 <;> rfl)

def decideQuery (q : Query) : Option Bool := decideBounded (queryCap q) q

attribute [local irreducible] decideBounded queryCap in
theorem decideQuery_poly : ComputableInPolyTime decideQuery Q Route :=
  decideBounded_poly.comp (queryCap_poly.prod id')

def solve (q : Query) : Option Bool := (decideQuery q).orElse (fun _ => Support.solve q)

theorem solve_exact {q : Query} {b : Bool} (h : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases found : decideQuery q with
  | none => exact Support.solve_exact (by simpa [solve,found] using h)
  | some b' =>
    have h' : b' = b := by simpa [solve,found] using h
    exact h' ▸ decideBounded_exact found

attribute [local irreducible] decideQuery Support.solve in
theorem solve_poly : ComputableInPolyTime solve Q Route := by
  have prog := optionElimWithInput (body := fun (_ : Query) b => some b) decideQuery_poly
    Support.solve_poly ((optionSome B).comp (snd Q B))
  exact prog.of_enc_eq (fun q => by unfold solve; cases decideQuery q <;> rfl)

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (h : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact h).trans (exists_congr (MinimumClause.ofCNF_exact f))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Route :=
  solve_poly.comp MinimumClause.ofCNF_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference
