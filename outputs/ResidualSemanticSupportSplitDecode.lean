import ResidualSemanticSupportParityCatalogExamples

/-! Invert the canonical ternary split by reading the continuation bit of each row. -/
namespace CanonicalResidual.SemanticSupport.SplitDecode

open Cslib Cslib.Logic.PL Cslib.Complexity

def original (v : Nat) : Bool := v % 2 == 0

def decodeLit (l : Literal Nat) : Literal Nat := (l.1 / 2,l.2)

def segment (r : Clause Nat) : Clause Nat := (r.filter fun l => original l.1).map decodeLit

def continues (r : Clause Nat) : Bool := r.any fun l => !original l.1 && l.2

def push (p : CNF Nat × Clause Nat) : CNF Nat :=
  if continues p.2 then (segment p.2 ++ p.1.headD []) :: p.1.tail else segment p.2 :: p.1

def recover (f : CNF Nat) : CNF Nat := f.foldr (fun r rest => push (rest,r)) []

private theorem recover_cons (r : Clause Nat) (rest : CNF Nat) :
    recover (r::rest) = push (recover rest,r) := rfl

private abbrev SplitLabel := Nat ⊕ (Nat × Nat)

private def code (l : Literal SplitLabel) : Literal Nat := (splitVarToNat l.1,l.2)

private def liftLit (l : Literal Nat) : Literal SplitLabel := (.inl l.1,l.2)

private def fresh (i j : Nat) : SplitLabel := .inr (i,j)

private def carryPayload (c : Literal SplitLabel) : Clause Nat :=
  match c.1 with
  | .inl n => [(n,c.2)]
  | .inr _ => []

private def validCarry (c : Literal SplitLabel) : Prop :=
  match c.1 with
  | .inl _ => True
  | .inr _ => c.2 = false

private theorem original_code_inl (v : Nat) : original (splitVarToNat (.inl v)) = true := by
  simp [original,splitVarToNat]

private theorem original_code_inr (ij : Nat × Nat) : original (splitVarToNat (.inr ij)) = false := by
  unfold original splitVarToNat
  have h : (2 * Nat.pair ij.1 ij.2 + 1) % 2 = 1 := by omega
  simp [h]

private theorem segment_cons (l : Literal Nat) (r : Clause Nat) :
    segment (l::r) = (if original l.1 then [decodeLit l] else []) ++ segment r := by
  cases h : original l.1 <;> simp [segment,h]

private theorem continuing_cons (l : Literal Nat) (r : Clause Nat) :
    continues (l::r) = ((!original l.1 && l.2) || continues r) := rfl

private theorem segment_carry (c : Literal SplitLabel) (r : Clause Nat) :
    segment (code c :: r) = carryPayload c ++ segment r := by
  obtain ⟨v,b⟩ := c
  cases v with
  | inl n =>
    rw [segment_cons,show original (code (Sum.inl n,b)).1 = true from original_code_inl n]
    simp [code,carryPayload,decodeLit,splitVarToNat]
  | inr ij => simp [segment_cons,code,carryPayload,original_code_inr]

private theorem continuing_carry {c : Literal SplitLabel} (yes : validCarry c) (r : Clause Nat) :
    continues (code c :: r) = continues r := by
  obtain ⟨v,b⟩ := c
  cases v with
  | inl n => simp [continuing_cons,code,original_code_inl]
  | inr ij => simp [continuing_cons,code,original_code_inr,show b = false from yes]

private theorem lifted_segment (r : Clause Nat) : segment (r.map (code ∘ liftLit)) = r := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    change segment (code (liftLit l) :: r.map (code ∘ liftLit)) = l::r
    rw [segment_carry,ih]
    rfl

private theorem lifted_continuing (r : Clause Nat) : continues (r.map (code ∘ liftLit)) = false := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    change continues (code (liftLit l) :: r.map (code ∘ liftLit)) = false
    rw [continuing_carry (c := liftLit l) (by trivial),ih]

private theorem read_terminal (c : Literal SplitLabel) (hc : validCarry c) (r : Clause Nat)
    (rest : CNF Nat) :
    push (rest,code c :: r.map (code ∘ liftLit)) = (carryPayload c ++ r) :: rest := by
  unfold push
  simp only [continuing_carry hc,lifted_continuing,Bool.false_eq_true,ite_false,segment_carry,lifted_segment]

private theorem read_continued (c : Literal SplitLabel) (hc : validCarry c) (l : Literal Nat)
    (i j : Nat) (r : Clause Nat) (rest : CNF Nat) :
    push (r::rest,[code c,code (liftLit l),code (fresh i j,true)]) =
      (carryPayload c ++ l :: r) :: rest := by
  have tailBit : continues [code (fresh i j,true)] = true := by
    rw [continuing_cons]
    simp [code,fresh,original_code_inr,continues]
  have tailSegment : segment [code (fresh i j,true)] = [] := by
    rw [segment_carry]
    rfl
  unfold push
  simp only [continuing_carry hc,continuing_carry (c := liftLit l) (by trivial),tailBit,ite_true,
    segment_carry,tailSegment,List.headD_cons,List.tail_cons]
  simp [carryPayload,liftLit,List.append_assoc]

private theorem recover_aux (i j : Nat) (c : Literal SplitLabel) (hc : validCarry c)
    (tail : Clause Nat) (rest : CNF Nat) :
    recover ((Clause.splitAux (fresh i) j c (tail.map liftLit)).map (List.map code) ++ rest) =
      (carryPayload c ++ tail) :: recover rest := by
  rcases tail with _ | ⟨l,_ | ⟨m,_ | ⟨n,tail⟩⟩⟩
  · change push (recover rest,code c :: ([] : Clause Nat).map (code ∘ liftLit)) = _
    exact read_terminal c hc [] _
  · change push (recover rest,code c :: ([l] : Clause Nat).map (code ∘ liftLit)) = _
    exact read_terminal c hc [l] _
  · change push (recover rest,code c :: ([l,m] : Clause Nat).map (code ∘ liftLit)) = _
    exact read_terminal c hc [l,m] _
  · change push (recover ((Clause.splitAux (fresh i) (j+1) (fresh i j,false)
        ((m::n::tail).map liftLit)).map (List.map code) ++ rest),
        [code c,code (liftLit l),code (fresh i j,true)]) = _
    rw [recover_aux i (j+1) (fresh i j,false) rfl (m::n::tail) rest]
    exact read_continued c hc l i j _ _
termination_by tail.length
decreasing_by simp

private theorem recover_block (i : Nat) (r : Clause Nat) (rest : CNF Nat) :
    recover ((Clause.split3 (fresh i) 0 (r.map liftLit)).map (List.map code) ++ rest) = r :: recover rest := by
  cases r with
  | nil => rfl
  | cons l r => exact recover_aux i 0 (liftLit l) trivial r rest

theorem recover_roundtrip (f : CNF Nat) : recover (toThreeSAT f) = f := by
  have fold (xs : List (Clause Nat × Nat)) :
      recover ((xs.flatMap fun p => Clause.split3 (fresh p.2) 0 (p.1.map liftLit)).map (List.map code)) =
        xs.map Prod.fst := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.map_append,recover_block,ih,List.map_cons]
  change recover ((f.zipIdx.flatMap fun p => Clause.split3 (fresh p.2) 0 (p.1.map liftLit)).map (List.map code)) = f
  rw [fold,List.zipIdx_map_fst]

def checkedRecover (f : CNF Nat) : Option (CNF Nat) :=
  let wide := recover f
  if toThreeSAT wide == f then some wide else none

theorem checkedRecover_roundtrip (f : CNF Nat) : checkedRecover (toThreeSAT f) = some f := by
  simp [checkedRecover,recover_roundtrip]

theorem checkedRecover_image {f wide : CNF Nat} (h : checkedRecover f = some wide) : toThreeSAT wide = f := by
  unfold checkedRecover at h
  dsimp only at h
  split at h
  · rename_i tag
    rw [← Option.some.inj h]
    exact beq_iff_eq.mp tag
  · contradiction

def attempt (f : CNF Nat) : Option Bool := (checkedRecover f).bind ParityCatalog.attempt

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases hr : checkedRecover f with
  | none => simp [attempt,hr] at h
  | some wide =>
    have same := checkedRecover_image hr
    have ans : ParityCatalog.attempt wide = some b := by simpa [attempt,hr] using h
    rw [← same,mem_ThreeSAT_toThreeSAT_iff]
    exact ParityCatalog.attempt_sound ans

theorem attempt_roundtrip (f : CNF Nat) : attempt (toThreeSAT f) = ParityCatalog.attempt f := by
  simp [attempt,checkedRecover_roundtrip]

theorem attempt_split_parityBlocks (bs : List (Finset Nat × Bool))
    (nonempty : ∀ p ∈ bs, p.1.Nonempty) :
    ∃ b, attempt (toThreeSAT (bs.flatMap fun p => CNF.parityOnEq p.1 p.2)) = some b := by
  rw [attempt_roundtrip]
  exact ParityCatalog.attempt_parityBlocks bs nonempty

end CanonicalResidual.SemanticSupport.SplitDecode
