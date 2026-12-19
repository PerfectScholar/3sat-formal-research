import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsTernarySummary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Triple Source rowHolds)

/-- Extending all names below a fresh-name boundary. -/
def Extends (f : Form) (bound : Nat) (a : Nat → Bool) : Prop :=
  ∃ b, Source f b ∧ ∀ x < bound, b x = a x

/-- Make the root agree with some name in a nonempty list. Fresh names are
allocated consecutively from the second argument. -/
def choices (root next : Nat) : List Nat → Form
  | [] => []
  | [a] => [(root,a,a)]
  | [a,b] => [(root,a,b)]
  | a :: b :: c :: rest => (root,a,next) :: choices next (next+1) (b::c::rest)

theorem choices_count (root next : Nat) (keys : List Nat) :
    (choices root next keys).length = if keys.isEmpty then 0 else max 1 (keys.length-1) := by
  induction keys generalizing root next with
  | nil => rfl
  | cons u tail ih =>
    cases tail with
    | nil => rfl
    | cons v rest =>
      cases rest with
      | nil => rfl
      | cons w rest =>
        simp only [choices,List.length_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false] at ih ⊢
        rw [ih]
        omega

theorem choices_names (keys : List Nat) (root next : Nat)
    (rootOld : root < next) (old : ∀ x ∈ keys, x < next) :
    ∀ r ∈ choices root next keys, ∀ x ∈ Pivot.rowNames r, x < next+keys.length := by
  induction keys generalizing root next with
  | nil => intro r hr; cases hr
  | cons u tail ih =>
    have uOld := old u List.mem_cons_self
    cases tail with
    | nil =>
      intro r hr x hx
      have atHead : r = (root,u,u) := by simpa [choices] using hr
      subst r
      simp [Pivot.rowNames] at hx
      rcases hx with rfl | rfl <;> simp only [List.length_cons,List.length_nil] <;> omega
    | cons v rest =>
      have vOld := old v (by simp)
      cases rest with
      | nil =>
        intro r hr x hx
        have atHead : r = (root,u,v) := by simpa [choices] using hr
        subst r
        simp [Pivot.rowNames] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [List.length_cons,List.length_nil] <;> omega
      | cons w rest =>
        intro r hr x hx
        rcases List.mem_cons.mp hr with atHead | later
        · subst r
          simp [Pivot.rowNames] at hx
          rcases hx with rfl | rfl | rfl <;> simp only [List.length_cons] <;> omega
        · have more : ∀ x ∈ v::w::rest, x < next+1 :=
            fun x h => Nat.lt_succ_of_lt (old x (List.mem_cons_of_mem _ h))
          have bound := ih next (next+1) (by omega) more r later x hx
          simp only [List.length_cons] at bound ⊢
          omega

theorem choices_exact (keys : List Nat) (root next : Nat) (a : Nat → Bool)
    (nonempty : keys ≠ []) (rootOld : root < next) (old : ∀ x ∈ keys, x < next) :
    Extends (choices root next keys) next a ↔ ∃ x ∈ keys, a root = a x := by
  induction keys generalizing root next a with
  | nil => exact (nonempty rfl).elim
  | cons u tail ih =>
    have uOld := old u List.mem_cons_self
    cases tail with
    | nil =>
      constructor
      · rintro ⟨b,rows,keep⟩
        have h := rows (root,u,u) List.mem_cons_self
        exact ⟨u,List.mem_cons_self,(keep root rootOld).symm.trans ((h.elim id id).trans (keep u uOld))⟩
      · rintro ⟨x,hx,good⟩
        have eq : x = u := by simpa using hx
        subst x
        refine ⟨a,fun r hr => ?_,fun _ _ => rfl⟩
        have same : r = (root,u,u) := by simpa [choices] using hr
        subst r
        exact .inl good
    | cons v rest =>
      cases rest with
      | nil =>
        have vOld := old v (by simp)
        constructor
        · rintro ⟨b,rows,keep⟩
          have h := rows (root,u,v) List.mem_cons_self
          rcases h with left | right
          · exact ⟨u,List.mem_cons_self,(keep root rootOld).symm.trans (left.trans (keep u uOld))⟩
          · exact ⟨v,by simp,(keep root rootOld).symm.trans (right.trans (keep v vOld))⟩
        · rintro ⟨x,hx,good⟩
          refine ⟨a,fun r hr => ?_,fun _ _ => rfl⟩
          have same : r = (root,u,v) := by simpa [choices] using hr
          subst r
          have two : x = u ∨ x = v := by simpa using hx
          exact two.elim (fun e => Or.inl (e ▸ good)) (fun e => Or.inr (e ▸ good))
      | cons w rest =>
        have tailOld : ∀ x ∈ v::w::rest, x < next+1 :=
          fun x known => Nat.lt_succ_of_lt (old x (List.mem_cons_of_mem _ known))
        constructor
        · rintro ⟨b,rows,keep⟩
          have h := rows (root,u,next) List.mem_cons_self
          rcases h with left | right
          · exact ⟨u,List.mem_cons_self,(keep root rootOld).symm.trans (left.trans (keep u uOld))⟩
          · have localModel : Source (choices next (next+1) (v::w::rest)) b :=
              fun r hr => rows r (List.mem_cons_of_mem _ hr)
            obtain ⟨x,hx,agrees⟩ := (ih next (next+1) b (by simp) (by omega) tailOld).mp
              ⟨b,localModel,fun _ _ => rfl⟩
            have older := old x (List.mem_cons_of_mem u hx)
            exact ⟨x,List.mem_cons_of_mem u hx,
              (keep root rootOld).symm.trans (right.trans (agrees.trans (keep x older)))⟩
        · rintro ⟨x,hx,correct⟩
          have candidate : ∃ y ∈ v::w::rest, a root = a u ∨ a root = a y := by
            rcases List.mem_cons.mp hx with rfl | later
            · exact ⟨v,List.mem_cons_self,.inl correct⟩
            · exact ⟨x,later,.inr correct⟩
          obtain ⟨y,hy,clause⟩ := candidate
          let env (n : Nat) := if n = next then a y else a n
          have same (n : Nat) (h : n < next) : env n = a n := by
            simp [env,Nat.ne_of_lt h]
          have carries : env next = a y := by simp [env]
          have yOld := old y (List.mem_cons_of_mem u hy)
          obtain ⟨b,tailModel,keep⟩ := (ih next (next+1) env (by simp) (by omega) tailOld).mpr
            ⟨y,hy,carries.trans (same y yOld).symm⟩
          have preserved (n : Nat) (h : n < next) : b n = a n :=
            (keep n (by omega)).trans (same n h)
          refine ⟨b,fun r hr => ?_,preserved⟩
          rcases List.mem_cons.mp hr with atHead | later
          · subst r
            change b root = b u ∨ b root = b next
            rw [preserved root rootOld,preserved u uOld,(keep next (by omega)).trans carries]
            exact clause
          · exact tailModel r later

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
