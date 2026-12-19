import ResidualAffineObservationRankAbsorptionNative

/-! An observed affine direction can discharge a clause without altering any
    of the remaining clauses. Rank detects exactly when such a direction exists. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

def Varies (F : Equations) (whole rest : List Nat) : Prop :=
  ∃ a b : Assignment, F.Holds a ∧ F.Holds b ∧
    (∀ v ∈ rest, a v = b v) ∧ ∃ v ∈ whole, a v ≠ b v

private theorem basis_agrees {F : Equations} {ns : List Nat} {a b : Assignment}
    (agree : ∀ v ∈ ns, a v = b v) : ∀ v ∈ cutBasis F ns, a v = b v :=
  fun _ hv => agree _ (List.mem_dedup.mp ((cutBasis_sublist F ns).subset hv))

theorem varies_iff_rank_lt {F : Equations} {whole rest : List Nat}
    (live : XORSAT.Satisfiable F) (inside : rest ⊆ whole) :
    Varies F whole rest ↔ rank F rest < rank F whole := by
  classical
  constructor
  · rintro ⟨a,b,ha,hb,agree,v,hv,diff⟩
    let q : Query := (F,[])
    let ns := cutBasis F rest
    let w := ns.map a
    let H := (phaseBoard q ns w)
    have width : w.length = rank F rest := List.length_map _
    have A : H.Holds a :=
      (holds_append ..).mpr ⟨(phasePins_exact (List.length_map _) a).mpr rfl,ha⟩
    have B : H.Holds b :=
      (holds_append ..).mpr ⟨(phasePins_exact (List.length_map _) b).mpr
        (List.map_congr_left (fun u hu => (basis_agrees (F := F) agree u hu).symm)),hb⟩
    have count := rank_phase_add (q := q) live inside width
    change rank F rest + rank H whole = rank F whole at count
    by_contra! failed
    have zero : rank H whole = 0 := by omega
    have nil : cutBasis H whole = [] := List.length_eq_zero_iff.mp zero
    exact diff (cutBasis_determines (cut := whole) A B (by simp [nil]) v hv)
  · intro gap
    by_contra none
    have small := cutBasis_minimal live whole (cutBasis F rest) (by
      intro a b ha hb pins v hv
      by_contra diff
      exact none ⟨a,b,ha,hb,cutBasis_determines (cut := rest) ha hb pins,v,hv,diff⟩)
    exact (Nat.not_le_of_gt gap) small

def without (f : CNF Nat) (c : Clause Nat) : CNF Nat := f.filter (· != c)

theorem mem_without {f : CNF Nat} {c r : Clause Nat} :
    r ∈ without f c ↔ r ∈ f ∧ r ≠ c := by
  simp [without, bne]

private theorem visible_mono {f g : CNF Nat} (sub : f ⊆ g) :
    f.distinctVars ⊆ g.distinctVars := by
  intro v hv
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,sub hr,b,hb⟩)

def removable (q : Query) (c : Clause Nat) : Bool :=
  decide (observationRank (q.1,without q.2 c) < observationRank q)

theorem removable_exact {q : Query} (live : XORSAT.Satisfiable q.1) (c : Clause Nat) :
    removable q c = true ↔ Varies q.1 q.2.distinctVars (without q.2 c).distinctVars := by
  have law := varies_iff_rank_lt live
    (visible_mono (f := without q.2 c) (g := q.2) fun _ h => (mem_without.mp h).1)
  exact ⟨fun hit => law.mpr (of_decide_eq_true hit),fun h => decide_eq_true (law.mp h)⟩

theorem removable_mono {F : Equations} {f g : CNF Nat} {c : Clause Nat}
    (live : XORSAT.Satisfiable F) (sub : g ⊆ f) (hc : c ∈ g) (hit : removable (F,f) c = true) :
    removable (F,g) c = true := by
  obtain ⟨a,b,ha,hb,agree,v,hv,diff⟩ := (removable_exact live c).mp hit
  have occurs : ∃ s, (v,s) ∈ c := by
    obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    by_cases same : r = c
    · exact ⟨s,same ▸ hs⟩
    · exact (diff (agree v (CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨r,mem_without.mpr ⟨hr,same⟩,s,hs⟩)))).elim
  obtain ⟨s,hs⟩ := occurs
  exact (removable_exact live c).mpr ⟨a,b,ha,hb,
    fun u hu => agree u (visible_mono (fun r hr =>
      mem_without.mpr ⟨sub (mem_without.mp hr).1,(mem_without.mp hr).2⟩) hu),
    v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,s,hs⟩),diff⟩

/-- A deletion lifts every model of the remaining body, preserving all its readings. -/
theorem repair {q : Query} {c : Clause Nat} (hit : removable q c = true)
    {a : Assignment} (ha : q.1.Holds a) :
    ∃ b : Assignment, q.1.Holds b ∧ c.eval b = true ∧
      ∀ v ∈ (without q.2 c).distinctVars, b v = a v := by
  by_cases satisfied : c.eval a = true
  · exact ⟨a,ha,satisfied,fun _ _ => rfl⟩
  · obtain ⟨x,y,hx,hy,agree,v,hv,diff⟩ := (removable_exact ⟨a,ha⟩ c).mp hit
    obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    have same : r = c := by
      by_contra ne
      exact diff (agree v (CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨r,mem_without.mpr ⟨hr,ne⟩,s,hs⟩)))
    subst r
    let b : Assignment := fun u => a u + x u + y u
    refine ⟨b,AffineWidthTwo.mix3 ha hx hy,?_,?_⟩
    · have old : a v = !s :=
        (Clause.eval_eq_false_iff ..).mp (Bool.eq_false_iff.mpr satisfied) (v,s) hs
      have changed : b v = s := by
        cases av : a v <;> cases xv : x v <;> cases yv : y v <;> cases s <;>
          simp_all [b] <;> decide
      exact (Clause.eval_eq_true_iff ..).mpr ⟨_,hs,changed⟩
    · intro u hu
      have eq := agree u hu
      change a u + x u + y u = a u
      rw [← eq]
      cases a u <;> cases x u <;> rfl

def step (q : Query) : Query :=
  (q.1,q.2.filter fun c => !(removable q c))

theorem mem_step {q : Query} {c : Clause Nat} :
    c ∈ (step q).2 ↔ c ∈ q.2 ∧ removable q c = false := by
  simp [step]

theorem step_sublist (q : Query) : (step q).2.Sublist q.2 := List.filter_sublist

private theorem repair_preserves {q : Query} {c r : Clause Nat} {a b : Assignment}
    (same : ∀ v ∈ (without q.2 c).distinctVars, b v = a v) (hr : r ∈ q.2) (ne : r ≠ c) :
    r.eval b = r.eval a := by
  apply Clause.eval_congr
  intro l hl
  exact same l.1 (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,mem_without.mpr ⟨hr,ne⟩,l.2,hl⟩))

theorem step_exact (q : Query) : Satisfiable (step q) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,kept⟩
    have lift (rs : CNF Nat) (sub : rs ⊆ q.2) :
        ∃ b : Assignment, q.1.Holds b ∧
          ∀ r ∈ rs ++ (step q).2, r.eval b = true := by
      induction rs with
      | nil => exact ⟨a,ha,by simpa using (CNF.eval_eq_true_iff ..).mp kept⟩
      | cons c rs ih =>
        obtain ⟨b,hb,satisfied⟩ := ih (fun r hr => sub (List.mem_cons_of_mem _ hr))
        by_cases already : c.eval b = true
        · exact ⟨b,hb,by simpa only [List.cons_append,List.forall_mem_cons] using ⟨already,satisfied⟩⟩
        · have hit : removable q c = true := by
            cases tested : removable q c with
            | true => rfl
            | false =>
              exact (already (satisfied c (List.mem_append_right _ (mem_step.mpr
                ⟨sub List.mem_cons_self,tested⟩)))).elim
          obtain ⟨d,hd,yes,same⟩ := repair hit hb
          refine ⟨d,hd,?_⟩
          intro r uses
          have present : r = c ∨ r ∈ rs ++ (step q).2 :=
            List.mem_cons.mp uses
          rcases present with rfl | rest
          · exact yes
          · by_cases eq : r = c
            · exact eq.symm ▸ yes
            · have orig : r ∈ q.2 := by
                rcases List.mem_append.mp rest with old | after
                · exact sub (List.mem_cons_of_mem _ old)
                · exact (step_sublist q).subset after
              exact (repair_preserves same orig eq).trans (satisfied r rest)
    obtain ⟨b,hb,all⟩ := lift q.2 (fun _ h => h)
    exact ⟨b,hb,(CNF.eval_eq_true_iff ..).mpr fun r hr => all r (List.mem_append_left _ hr)⟩
  · rintro ⟨a,ha,all⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp all r ((step_sublist q).subset hr)⟩

def close (q : Query) : Query := step^[q.2.length] q

theorem iterate_board (q : Query) (i : Nat) : (step^[i] q).1 = q.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rwa [Function.iterate_succ_apply']

theorem iterate_sublist (q : Query) (i : Nat) : (step^[i] q).2.Sublist q.2 := by
  induction i with
  | zero => exact List.Sublist.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step_sublist _).trans ih

theorem iterate_exact (q : Query) (i : Nat) : Satisfiable (step^[i] q) ↔ Satisfiable q := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem close_exact (q : Query) : Satisfiable (close q) ↔ Satisfiable q := iterate_exact q _

private theorem step_decreases {q : Query} (moved : step q ≠ q) : (step q).2.length < q.2.length := by
  by_contra! ge
  have sub := step_sublist q
  exact moved (Prod.ext rfl (sub.eq_of_length (Nat.le_antisymm sub.length_le ge)))

private theorem fixed_after (q : Query) (i : Nat) (budget : q.2.length ≤ i) :
    step (step^[i] q) = step^[i] q := by
  induction i generalizing q with
  | zero =>
    change step q = q
    by_contra moved
    have less := step_decreases moved
    omega
  | succ i ih =>
    by_cases fixed : step q = q
    · simpa [Function.iterate_fixed fixed] using fixed
    · rw [Function.iterate_succ_apply]
      have less := step_decreases fixed
      exact ih _ (by omega)

theorem close_fixed (q : Query) : step (close q) = close q := fixed_after q _ le_rfl

def Stable (F : Equations) (f : CNF Nat) : Prop :=
  ∀ c ∈ f, removable (F,f) c = false

theorem close_stable (q : Query) : Stable q.1 (close q).2 := by
  intro c hc
  have board : (close q).1 = q.1 := iterate_board q _
  have hc' : c ∈ (step (close q)).2 := (close_fixed q).symm ▸ hc
  simpa only [← board] using (mem_step.mp hc').2

/-- All stable subfamilies survive each round. The greatest stable core is
    therefore independent of which available deletions are made first. -/
theorem stable_subset_close {F : Equations} {g f : CNF Nat}
    (live : XORSAT.Satisfiable F) (stable : Stable F g) (sub : g ⊆ f) :
    g ⊆ (close (F,f)).2 := by
  have keep (i : Nat) : g ⊆ (step^[i] ((F,f) : Query)).2 := by
    induction i with
    | zero => exact sub
    | succ i ih =>
      intro c hc
      rw [Function.iterate_succ_apply']
      refine mem_step.mpr ⟨ih hc,?_⟩
      cases hit : removable (step^[i] ((F,f) : Query)) c with
      | false => rfl
      | true =>
        have old : removable (F,(step^[i] ((F,f) : Query)).2) c = true := by
          let s := step^[i] ((F,f) : Query)
          have first : s.1 = F := iterate_board ((F,f) : Query) i
          have equal : (F,s.2) = s := Prod.ext first.symm rfl
          change removable (F,s.2) c = true
          exact equal.symm ▸ hit
        exact (Bool.false_ne_true ((stable c hc).symm.trans (removable_mono live ih hc old))).elim
  exact keep _

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection

