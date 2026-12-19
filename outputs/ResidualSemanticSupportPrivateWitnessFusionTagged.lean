import ResidualSemanticSupportPrivateWitnessFusionBatchNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged

open Join (Board Factor Holds Satisfiable encFactor)
open TwoTerminal (Names)
open Turing.MultiTapeTM

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

abbrev Cell := Factor × Nat
abbrev State := List Cell
abbrev Job := Cell × Cell

abbrev encCell := encPair encFactor encUnary
abbrev encState := encList encCell
abbrev encJob := encPair encCell encCell

def initial (ts : Board) : State := ts.zipIdx

def eraseKeys (ts : State) : Board := ts.map Prod.fst

def Keyed (ts : State) : Prop := (ts.map Prod.snd).Nodup

theorem initial_erase (ts : Board) : eraseKeys (initial ts) = ts :=
  List.zipIdx_map_fst 0 ts

theorem initial_keyed (ts : Board) : Keyed (initial ts) := by
  unfold Keyed initial
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

def cut (ts : State) (k : Nat) : State := ts.filter fun t => t.2 != k

def rest (ts : State) (p : Job) : State := cut (cut ts p.1.2) p.2.2

theorem mem_cut {ts : State} {t : Cell} {k : Nat} :
    t ∈ cut ts k ↔ t ∈ ts ∧ t.2 ≠ k := by simp [cut]

theorem mem_rest {ts : State} {p : Job} {t : Cell} :
    t ∈ rest ts p ↔ t ∈ ts ∧ t.2 ≠ p.1.2 ∧ t.2 ≠ p.2.2 := by
  simp only [rest, mem_cut, and_assoc]

private theorem keyed_cut {ts : State} (keyed : Keyed ts) (k : Nat) : Keyed (cut ts k) :=
  keyed.sublist (List.filter_sublist.map Prod.snd)

private theorem key_eq_cell {ts : State} (keyed : Keyed ts) {t u : Cell}
    (ht : t ∈ ts) (hu : u ∈ ts) (same : t.2 = u.2) : t = u := by
  induction ts with
  | nil => simp at ht
  | cons x xs ih =>
    have ⟨absent, unique⟩ := List.nodup_cons.mp keyed
    rcases List.mem_cons.mp ht with rfl | tTail
    · rcases List.mem_cons.mp hu with rfl | uTail
      · rfl
      · exact (absent (List.mem_map.mpr ⟨u,uTail,same.symm⟩)).elim
    · rcases List.mem_cons.mp hu with rfl | uTail
      · exact (absent (List.mem_map.mpr ⟨t,tTail,same⟩)).elim
      · exact ih unique tTail uTail

def frontier (ts : State) (p : Job) : Names :=
  Join.common (p.1.1.1 ++ p.2.1.1).dedup (eraseKeys (rest ts p))

theorem mem_frontier {ts : State} {p : Job} {v : Nat} :
    v ∈ frontier ts p ↔ (v ∈ p.1.1.1 ∨ v ∈ p.2.1.1) ∧ ∃ t ∈ rest ts p, v ∈ t.1.1 := by
  unfold frontier eraseKeys
  simp only [Join.mem_common, List.mem_dedup, List.mem_append]
  constructor
  · rintro ⟨h,f,hf,on⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact ⟨h,t,ht,on⟩
  · rintro ⟨h,t,ht,on⟩
    exact ⟨h,t.1,List.mem_map.mpr ⟨t,ht,rfl⟩,on⟩

def summary (ts : State) (p : Job) : Cell :=
  (Sparse.fuse (frontier ts p) (p.1.1,p.2.1), p.1.2)

def replace (ts : State) (p : Job) : State := summary ts p :: rest ts p

def Live (ts : State) (p : Job) : Prop := p.1 ∈ ts ∧ p.2 ∈ ts ∧ p.1.2 ≠ p.2.2

theorem keyed_replace {ts : State} (keyed : Keyed ts) (p : Job) : Keyed (replace ts p) := by
  refine List.nodup_cons.mpr ⟨?_, keyed_cut (keyed_cut keyed p.1.2) p.2.2⟩
  intro h
  obtain ⟨t, ht, eq⟩ := List.mem_map.mp h
  exact (mem_rest.mp ht).2.1 eq

private theorem models_erase {ts : State} {a : Nat → Bool} :
    Join.Models (eraseKeys ts) a ↔ ∀ t ∈ ts, Holds a t.1 := by
  exact ⟨fun h t ht => h t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩), fun h f hf => by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact h t ht⟩

theorem replace_exact {ts : State} {p : Job} (keyed : Keyed ts) (live : Live ts p) :
    Satisfiable (eraseKeys (replace ts p)) ↔ Satisfiable (eraseKeys ts) := by
  have shape (v : Nat) (h : v ∈ frontier ts p) : v ∈ p.1.1.1 ∨ v ∈ p.2.1.1 :=
    (mem_frontier.mp h).1
  constructor
  · rintro ⟨a, model⟩
    have all := models_erase.mp model
    have merged := (Sparse.fuse_exact shape a).mp (all _ List.mem_cons_self)
    obtain ⟨c, border, left, right⟩ := merged
    let b (v : Nat) := if v ∈ p.1.1.1 ∨ v ∈ p.2.1.1 then c v else a v
    refine ⟨b, models_erase.mpr ?_⟩
    intro t ht
    have transfer (assign : Nat → Bool) (src : Holds assign t.1)
        (same : ∀ v ∈ t.1.1, b v = assign v) : Holds b t.1 := by
      obtain ⟨w,hw,holds⟩ := src
      exact ⟨w,hw,fun v hv => (same v hv).trans (holds v hv)⟩
    by_cases l : t.2 = p.1.2
    · have eq := key_eq_cell keyed ht live.1 l
      subst t
      exact transfer c left (fun v hv => ite_eq_left (Or.inl hv))
    · by_cases r : t.2 = p.2.2
      · have eq := key_eq_cell keyed ht live.2.1 r
        subst t
        exact transfer c right (fun v hv => ite_eq_left (Or.inr hv))
      · have kept : t ∈ rest ts p := mem_rest.mpr ⟨ht,l,r⟩
        apply transfer a (all _ (List.mem_cons_of_mem _ kept))
        intro v hv
        by_cases inside : v ∈ p.1.1.1 ∨ v ∈ p.2.1.1
        · exact (ite_eq_left inside).trans (border v (mem_frontier.mpr ⟨inside,t,kept,hv⟩))
        · exact ite_eq_right inside
  · rintro ⟨a, model⟩
    have all := models_erase.mp model
    refine ⟨a, models_erase.mpr ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · exact (Sparse.fuse_exact shape a).mpr
        ⟨a,fun _ _ => rfl, all _ live.1, all _ live.2.1⟩
    · exact all t (mem_rest.mp tail).1

def Apart (p q : Job) : Prop :=
  q.1.2 ≠ p.1.2 ∧ q.1.2 ≠ p.2.2 ∧ q.2.2 ≠ p.1.2 ∧ q.2.2 ≠ p.2.2

theorem apart_symm {p q : Job} (h : Apart p q) : Apart q p := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨Ne.symm a,Ne.symm c,Ne.symm b,Ne.symm d⟩

private theorem rest_after {ts : State} {p q : Job} (off : Apart p q) :
    rest (replace ts p) q = summary ts p :: rest (rest ts p) q := by
  change rest (summary ts p :: rest ts p) q = _
  have a : (summary ts p).2 ≠ q.1.2 := Ne.symm off.1
  have b : (summary ts p).2 ≠ q.2.2 := Ne.symm off.2.2.1
  simp [rest, cut, a, b]

theorem frontier_stable {ts : State} {p q : Job} (keyed : Keyed ts) (off : Apart p q)
    (lp : Live ts p) (lq : Live ts q) :
    frontier (replace ts p) q = frontier ts q := by
  unfold frontier Join.common
  rw [rest_after off]
  apply List.filter_congr
  intro v on
  have seen : v ∈ q.1.1.1 ∨ v ∈ q.2.1.1 := by simpa using on
  apply Bool.eq_iff_iff.mpr
  simp only [eraseKeys,List.any_eq_true,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨_, ⟨t,ht,rfl⟩,read⟩
    rcases List.mem_cons.mp ht with rfl | tail
    · rcases (mem_frontier.mp read).1 with l | r
      · exact ⟨_, ⟨p.1,mem_rest.mpr ⟨lp.1,Ne.symm off.1,Ne.symm off.2.2.1⟩,rfl⟩,l⟩
      · exact ⟨_, ⟨p.2,mem_rest.mpr ⟨lp.2.1,Ne.symm off.2.1,Ne.symm off.2.2.2⟩,rfl⟩,r⟩
    · obtain ⟨base,left,right⟩ := mem_rest.mp tail
      exact ⟨_,⟨t,mem_rest.mpr ⟨(mem_rest.mp base).1,left,right⟩,rfl⟩,read⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,read⟩
    obtain ⟨base,offL,offR⟩ := mem_rest.mp ht
    by_cases removed : t.2 = p.1.2 ∨ t.2 = p.2.2
    · have localRead : v ∈ p.1.1.1 ∨ v ∈ p.2.1.1 := by
        rcases removed with l | r
        · exact Or.inl (key_eq_cell keyed base lp.1 l ▸ read)
        · exact Or.inr (key_eq_cell keyed base lp.2.1 r ▸ read)
      have exterior : ∃ w ∈ rest ts p, v ∈ w.1.1 := by
        rcases seen with l | r
        · exact ⟨q.1,mem_rest.mpr ⟨lq.1,off.1,off.2.1⟩,l⟩
        · exact ⟨q.2,mem_rest.mpr ⟨lq.2.1,off.2.2.1,off.2.2.2⟩,r⟩
      exact ⟨_,⟨summary ts p,List.mem_cons_self,rfl⟩,mem_frontier.mpr ⟨localRead,exterior⟩⟩
    · have keep : t ∈ rest (rest ts p) q := mem_rest.mpr
        ⟨mem_rest.mpr ⟨base,fun h => removed (Or.inl h),fun h => removed (Or.inr h)⟩,offL,offR⟩
      exact ⟨_,⟨t,List.mem_cons_of_mem _ keep,rfl⟩,read⟩

private theorem live_after {ts : State} {p q : Job} (off : Apart p q) (live : Live ts q) :
    Live (replace ts p) q :=
  ⟨List.mem_cons_of_mem _ (mem_rest.mpr ⟨live.1,off.1,off.2.1⟩),
    List.mem_cons_of_mem _ (mem_rest.mpr ⟨live.2.1,off.2.2.1,off.2.2.2⟩),live.2.2⟩

def bits (ts : State) : Nat := (encState ts).length

def weight (t : Cell) : Nat := 2 * (encCell t).length + 1

theorem bits_cons (t : Cell) (ts : State) : bits (t :: ts) = bits ts + weight t := by
  change (encList encCell (t :: ts)).length =
    (encList encCell ts).length + (2 * (encCell t).length + 1)
  simp only [encList_cons,List.length_append,length_frame]
  omega

private theorem cut_measure (size : State → Nat) (cellSize : Cell → Nat)
    (consSize : ∀ a as, size (a :: as) = size as + cellSize a)
    {ts : State} {t : Cell} (keyed : Keyed ts) (live : t ∈ ts) :
    size (cut ts t.2) + cellSize t = size ts := by
  induction ts with
  | nil => simp at live
  | cons a as ih =>
    have ⟨missing, unique⟩ := List.nodup_cons.mp keyed
    rcases List.mem_cons.mp live with rfl | tail
    · have unchanged : cut as t.2 = as := List.filter_eq_self.mpr (fun x hx => by
        have no : x.2 ≠ t.2 := fun eq => missing (List.mem_map.mpr ⟨x,hx,eq⟩)
        simp [no])
      have form : cut (t :: as) t.2 = as := by simpa [cut] using unchanged
      rw [form,consSize]
    · have different : a.2 ≠ t.2 := fun eq => missing (List.mem_map.mpr ⟨t,tail,eq.symm⟩)
      have form : cut (a :: as) t.2 = a :: cut as t.2 := by simp [cut,different]
      have z := ih unique tail
      rw [form,consSize,consSize]
      omega

private theorem cut_bits {ts : State} {t : Cell} (keyed : Keyed ts) (live : t ∈ ts) :
    bits (cut ts t.2) + weight t = bits ts :=
  cut_measure bits weight bits_cons keyed live

theorem replace_length {ts : State} {p : Job} (keyed : Keyed ts) (live : Live ts p) :
    (replace ts p).length + 1 = ts.length := by
  have left := cut_measure List.length (fun _ => 1) (fun _ _ => rfl) keyed live.1
  have right := cut_measure List.length (fun _ => 1) (fun _ _ => rfl)
    (keyed_cut keyed p.1.2) (mem_cut.mpr ⟨live.2.1,Ne.symm live.2.2⟩)
  change (cut (cut ts p.1.2) p.2.2).length + 1 + 1 = ts.length
  omega

theorem rest_bits_le (ts : State) (p : Job) : bits (rest ts p) ≤ bits ts := by
  have cut_le (ys : State) (k : Nat) : bits (cut ys k) ≤ bits ys := by
    induction ys with
    | nil => rfl
    | cons x xs ih =>
      by_cases same : x.2 = k
      · have form : cut (x::xs) k = cut xs k := by simp [cut,same]
        rw [form,bits_cons]
        omega
      · have form : cut (x::xs) k = x::cut xs k := by simp [cut,same]
        rw [form,bits_cons,bits_cons]
        omega
  exact (cut_le (cut ts p.1.2) p.2.2).trans (cut_le ts p.1.2)

def removed (p : Job) : Nat := weight p.1 + weight p.2

def delta (ts : State) (p : Job) : Int := (weight (summary ts p) : Int) - (removed p : Int)

theorem step_bits {ts : State} {p : Job} (keyed : Keyed ts) (live : Live ts p) :
    (bits (replace ts p) : Int) = (bits ts : Int) + delta ts p := by
  have l := cut_bits keyed live.1
  have r := cut_bits (keyed_cut keyed p.1.2) (mem_cut.mpr ⟨live.2.1,Ne.symm live.2.2⟩)
  change (bits (summary ts p :: cut (cut ts p.1.2) p.2.2) : Int) = _
  rw [bits_cons,delta,removed]
  omega

def Resident (root ts : State) (p : Job) : Prop :=
  Live ts p ∧ frontier ts p = frontier root p

theorem resident_after {root ts : State} {p q : Job} (keyed : Keyed ts) (off : Apart p q)
    (pLive : Resident root ts p) (qLive : Resident root ts q) :
    Resident root (replace ts p) q :=
  ⟨live_after off qLive.1, (frontier_stable keyed off pLive.1 qLive.1).trans qLive.2⟩

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged
