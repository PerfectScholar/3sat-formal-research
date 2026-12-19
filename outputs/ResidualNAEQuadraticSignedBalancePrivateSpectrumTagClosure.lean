import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointShadow

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagClosure

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open JointShadow (Tags Form forms)
open TallyBank (ValidState)
set_option maxHeartbeats 2000000

abbrev Report := TallyRow×TallyRow×List Tags
abbrev Reports := List Report
abbrev Ledger := Equations×Equations

def reports (cap : Nat) (s : TallyState) : Reports :=
  (CliqueBalance.pairs s.2).map fun p=>(p.1,p.2,JointShadow.image cap p.1 p.2)

def admitted (g : Equations) (p : Report) (b : Tags) : Bool :=
  XORSAT.solve (TallyAffine.equation p.1.1 b.1::TallyAffine.equation p.2.1.1 b.2::g)

def filtered (g : Equations) (p : Report) : List Tags := p.2.2.filter (admitted g p)

def offersOf (g : Equations) (p : Report) : Equations :=
  forms.flatMap (JointShadow.formShadow p.1 p.2.1 (filtered g p))

def offers (g : Equations) (rs : Reports) : Equations := rs.flatMap (offersOf g)

def candidateOf (p : Report) : Equations := forms.flatMap fun f=>
  [JointShadow.formEquation p.1 p.2.1 f false,JointShadow.formEquation p.1 p.2.1 f true]

def candidates (rs : Reports) : Equations := rs.flatMap candidateOf

theorem offers_subset (g : Equations) (rs : Reports) : offers g rs⊆candidates rs := by
  intro e em
  obtain ⟨p,pm,hit⟩ := List.mem_flatMap.mp em
  obtain ⟨f,fm,eq⟩ := List.mem_flatMap.mp hit
  refine List.mem_flatMap.mpr ⟨p,pm,List.mem_flatMap.mpr ⟨f,fm,?_⟩⟩
  rcases List.mem_append.mp eq with left|right
  · cases h : JointShadow.possible (filtered g p) f false <;> simp [h] at left
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr left)
  · cases h : JointShadow.possible (filtered g p) f true <;> simp [h] at right
    exact List.mem_cons.mpr (Or.inl right)

theorem admitted_of_model (g : Equations) (p : Report) (a : Nat→Bool) (fit : g.Holds a) :
    admitted g p (JointShadow.tags p.1 p.2.1 a)=true := by
  unfold admitted
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨a,?_⟩
  intro e em
  rcases List.mem_cons.mp em with one|tail
  · rw [one]; exact (TallyShadow.tag_exact _ _ _).mpr rfl
  · rcases List.mem_cons.mp tail with two|old
    · rw [two]; exact (TallyShadow.tag_exact _ _ _).mpr rfl
    · exact fit e old

theorem reports_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Direction.Models s a) (p : Report) (pm : p∈reports cap s) : JointShadow.tags p.1 p.2.1 a∈p.2.2 := by
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp pm
  have both := JointShadow.pair_members s.2 q qm
  exact (JointShadow.image_exact cap q.1 q.2 (valid _ both.1) (valid _ both.2) _).mpr
    ⟨a,fit.2 _ both.1,fit.2 _ both.2,rfl⟩

theorem offers_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (g : Equations) (a : Nat→Bool)
    (fit : Direction.Models s a) (linear : g.Holds a) : (offers g (reports cap s)).Holds a := by
  intro e em
  obtain ⟨p,pm,hit⟩ := List.mem_flatMap.mp em
  obtain ⟨f,_,atForm⟩ := List.mem_flatMap.mp hit
  have live : JointShadow.tags p.1 p.2.1 a∈filtered g p :=
    List.mem_filter.mpr ⟨reports_sound cap s valid a fit p pm,admitted_of_model g p a linear⟩
  have yes : JointShadow.possible (filtered g p) f (JointShadow.linearForm f (JointShadow.tags p.1 p.2.1 a))=true :=
    List.any_eq_true.mpr ⟨_,live,by simp⟩
  exact (JointShadow.form_shadow_exact p.1 p.2.1 _ f a).mpr yes e atForm

def learned (rs : Reports) (st : Ledger) : Equations := st.2.filter (offers st.1 rs).contains
def pending (rs : Reports) (st : Ledger) : Equations := st.2.filter fun e=> !(offers st.1 rs).contains e

def step (rs : Reports) (st : Ledger) : Ledger := (st.1++learned rs st,pending rs st)

theorem partition (rs : Reports) (st : Ledger) : ((step rs st).1++(step rs st).2).Perm (st.1++st.2) := by
  have perm : (learned rs st++pending rs st).Perm st.2 := List.filter_append_perm _ _
  simp only [step,List.append_assoc]
  exact perm.append_left st.1

theorem pending_sublist (rs : Reports) (st : Ledger) : (step rs st).2.Sublist st.2 := List.filter_sublist

theorem step_progress (rs : Reports) (st : Ledger) (changed : step rs st≠st) : (step rs st).2.length<st.2.length := by
  have sub := pending_sublist rs st
  have le := sub.length_le
  by_contra notSmall
  have same : (step rs st).2=st.2 := sub.eq_of_length (by omega)
  have mass := (partition rs st).length_eq
  simp only [List.length_append,same] at mass
  have len : (learned rs st).length=0 := by
    change (st.1++learned rs st).length+st.2.length=st.1.length+st.2.length at mass
    rw [List.length_append] at mass
    omega
  have empty := List.length_eq_zero_iff.mp len
  apply changed
  apply Prod.ext
  · simp [step,empty]
  · exact same

theorem step_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a)
    (st : Ledger) (linear : st.1.Holds a) : (step (reports cap s) st).1.Holds a := by
  intro e em
  rcases List.mem_append.mp em with old|new
  · exact linear e old
  · have hit := List.contains_iff_mem.mp (List.mem_filter.mp new).2
    exact offers_sound cap s valid st.1 a fit linear e hit

def initial (cap : Nat) (s : TallyState) : Ledger := (TallyShadow.shadow cap s,candidates (reports cap s))

theorem iterate_partition (rs : Reports) (st : Ledger) (n : Nat) :
    (((step rs)^[n] st).1++((step rs)^[n] st).2).Perm (st.1++st.2) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (partition rs _).trans ih

theorem fixed_after (rs : Reports) (st : Ledger) (n : Nat) (room : st.2.length<n) :
    step rs ((step rs)^[n] st)=(step rs)^[n] st := by
  induction n generalizing st with
  | zero => omega
  | succ n ih =>
    by_cases fixed : step rs st=st
    · rw [Function.iterate_fixed fixed]; exact fixed
    · have smaller := step_progress rs st fixed
      rw [Function.iterate_succ_apply]
      exact ih (step rs st) (by omega)

theorem iterate_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a)
    (n : Nat) : (((step (reports cap s))^[n] (initial cap s)).1).Holds a := by
  induction n with
  | zero => exact TallyShadow.shadow_sound cap s valid a fit
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_sound cap s valid a fit _ ih

def close (cap : Nat) (s : TallyState) : Ledger :=
  let st := initial cap s
  (step (reports cap s))^[st.2.length+1] st

theorem close_fixed (cap : Nat) (s : TallyState) : step (reports cap s) (close cap s)=close cap s := fixed_after _ _ _ (by omega)

theorem close_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a) :
    (close cap s).1.Holds a := iterate_sound cap s valid a fit _

theorem step_extends (rs : Reports) (st : Ledger) : st.1⊆(step rs st).1 := fun _ h=>List.mem_append_left _ h

theorem iterate_extends (rs : Reports) (st : Ledger) (n : Nat) : st.1⊆((step rs)^[n] st).1 := by
  induction n with
  | zero => exact fun _ h=>h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hm=>step_extends rs _ (ih hm)

theorem close_extends (cap : Nat) (s : TallyState) : s.1⊆(close cap s).1 := by
  intro e em
  exact iterate_extends _ _ _ (List.mem_append_left _ em)

theorem close_saturated (cap : Nat) (s : TallyState) : offers (close cap s).1 (reports cap s)⊆(close cap s).1 := by
  intro e em
  let st := close cap s
  have candidate := offers_subset st.1 (reports cap s) em
  have all : (st.1++st.2).Perm ((initial cap s).1++(initial cap s).2) := iterate_partition _ _ _
  have live : e∈st.1++st.2 := all.mem_iff.mpr (List.mem_append_right _ candidate)
  rcases List.mem_append.mp live with old|new
  · exact old
  · have learnedHit : e∈learned (reports cap s) st := List.mem_filter.mpr ⟨new,List.contains_iff_mem.mpr em⟩
    have fixed := close_fixed cap s
    have remains : (pending (reports cap s) st).length=st.2.length := congrArg (fun p : Ledger=>p.2.length) fixed
    have parts := (partition (reports cap s) st).length_eq
    simp only [step,List.length_append] at parts
    have pos := List.length_pos_of_mem learnedHit
    omega

def solve (cap : Nat) (s : TallyState) : Option Bool :=
  let g := (close cap s).1
  TallyAffine.decideAffine (g,(TallyShadow.kept cap g s.2).map (TallyShadow.shrink cap g))

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  let g := (close cap s).1
  have eq (a : Nat→Bool) : Direction.Models (g,(TallyShadow.kept cap g s.2).map (TallyShadow.shrink cap g)) a↔Direction.Models s a := by
    constructor
    · intro fit
      have linear : g.Holds a := fit.1
      refine ⟨fun e em=>linear e (close_extends cap s em),?_⟩
      intro r rm
      by_cases full : TallyShadow.universal cap g r=true
      · exact TallyShadow.universal_sound cap g r (valid r rm) a linear full
      · have present : r∈TallyShadow.kept cap g s.2 := List.mem_filter.mpr ⟨rm,by simp [full]⟩
        exact (TallyShadow.shrink_exact cap g r (valid r rm) a linear).mp (fit.2 _ (List.mem_map_of_mem present))
    · intro fit
      have linear := close_sound cap s valid a fit
      refine ⟨linear,?_⟩
      intro q qm
      obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
      exact (TallyShadow.shrink_exact cap g r (valid r (List.mem_filter.mp rm).1) a linear).mpr (fit.2 r (List.mem_filter.mp rm).1)
  exact (TallyAffine.decide_affine_exact _ b hit).trans (exists_congr eq)

#print axioms offers_subset
#print axioms offers_sound
#print axioms partition
#print axioms close_sound
#print axioms close_saturated
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagClosure
