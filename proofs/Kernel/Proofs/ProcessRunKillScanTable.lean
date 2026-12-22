import Kernel.Proofs.ProcessRunKillScanCheck

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def TableEq (m m' : Ram) (p : Addr) : Prop :=
  (∀ k, k < 16 → stateAt m k = stateAt m' k ∧ pidAt m k = pidAt m' k ∧
    parentAt m k = parentAt m' k) ∧ callerPid m p = callerPid m' p

variable {m m' : Ram} {p : Addr} {pid : BitVec 32}

theorem TableEq.hit (T : TableEq m m' p) {k : Nat} (hk : k < 16) :
    Hit m pid k ↔ Hit m' pid k := by
  obtain ⟨st,pd,_⟩ := T.1 k hk
  simp only [Hit,st,pd]

theorem TableEq.slot_cost (T : TableEq m m' p) {k : Nat} (hk : k < 16) :
    slotCost m pid k = slotCost m' pid k := by
  obtain ⟨st,pd,_⟩ := T.1 k hk
  simp only [ProcessKill.slotCost,st,pd]

theorem TableEq.loop_cost (T : TableEq m m' p) :
    ∀ left k, left + k ≤ 16 → loopCost m pid left k = loopCost m' pid left k
  | 0, _, _ => rfl
  | 1, k, hk => by
    have e := T.slot_cost (pid := pid) (k := k) (by omega)
    have h := T.hit (pid := pid) (k := k) (by omega)
    change slotCost m pid k + (if Hit m pid k then 0 else 1) =
      slotCost m' pid k + (if Hit m' pid k then 0 else 1)
    rw [e]
    by_cases c : Hit m pid k
    · rw [ite_eq_left c,ite_eq_left (h.mp c)]
    · rw [ite_eq_right c,ite_eq_right (fun c' => c (h.mpr c'))]
  | left+2, k, hk => by
    have e := T.slot_cost (pid := pid) (k := k) (by omega)
    have h := T.hit (pid := pid) (k := k) (by omega)
    have ih := T.loop_cost (left+1) (k+1) (by omega)
    change slotCost m pid k + (if Hit m pid k then 0 else loopCost m pid (left+1) (k+1)) =
      slotCost m' pid k + (if Hit m' pid k then 0 else loopCost m' pid (left+1) (k+1))
    rw [e,ih]
    by_cases c : Hit m pid k
    · rw [ite_eq_left c,ite_eq_left (h.mp c)]
    · rw [ite_eq_right c,ite_eq_right (fun c' => c (h.mpr c'))]

theorem TableEq.out_cost (T : TableEq m m' p) {c c' : Nat → Nat} (hc : ∀ t, t < 16 → c t = c' t) :
    ∀ left k, left + k ≤ 16 → outCost c m pid left k = outCost c' m' pid left k
  | 0, _, _ => rfl
  | 1, k, hk => by
    have h := T.hit (pid := pid) (k := k) (by omega)
    change (if Hit m pid k then c k else 0) = (if Hit m' pid k then c' k else 0)
    by_cases d : Hit m pid k
    · rw [ite_eq_left d,ite_eq_left (h.mp d)]
      exact hc k (by omega)
    · rw [ite_eq_right d,ite_eq_right (fun d' => d (h.mpr d'))]
  | left+2, k, hk => by
    have h := T.hit (pid := pid) (k := k) (by omega)
    have ih := T.out_cost hc (left+1) (k+1) (by omega)
    change (if Hit m pid k then c k else outCost c m pid (left+1) (k+1)) =
      (if Hit m' pid k then c' k else outCost c' m' pid (left+1) (k+1))
    by_cases d : Hit m pid k
    · rw [ite_eq_left d,ite_eq_left (h.mp d)]
      exact hc k (by omega)
    · rw [ite_eq_right d,ite_eq_right (fun d' => d (h.mpr d'))]
      exact ih

theorem TableEq.hit_cost (T : TableEq m m' p) (sig : Addr) {t : Nat} (ht : t < 16) :
    hitCost m p sig t = hitCost m' p sig t := by
  obtain ⟨_,_,pa⟩ := T.1 t ht
  unfold ProcessKill.hitCost
  rw [pa,T.2]

theorem TableEq.firstHit (T : TableEq m m' p) {t : Nat} :
    FirstHit m pid t → FirstHit m' pid t := by
  rintro ⟨ht,hit,before⟩
  exact ⟨ht,(T.hit ht).mp hit,fun s hs h' => before s hs ((T.hit (by omega)).mpr h')⟩

theorem TableEq.symm (T : TableEq m m' p) : TableEq m' m p :=
  ⟨fun k hk => let ⟨a,b,c⟩ := T.1 k hk; ⟨a.symm,b.symm,c.symm⟩,T.2.symm⟩

theorem TableEq.noHit (T : TableEq m m' p) : NoHit m pid → NoHit m' pid :=
  fun none t ht h' => none t ht ((T.hit ht).mpr h')

theorem TableEq.victim (T : TableEq m m' p) {sig : Addr} {t : Nat} :
    Victim m pid p sig t → Victim m' pid p sig t := by
  rintro ⟨ft,own,nz,live⟩
  obtain ⟨st,_,pa⟩ := T.1 t ft.1
  exact ⟨T.firstHit ft,by rw [← pa,← T.2]; exact own,nz,by rw [← st]; exact live⟩

theorem TableEq.result (T : TableEq m m' p) {sig r : Addr} :
    ScanResult m pid p sig r → ScanResult m' pid p sig r := by
  rintro (⟨none,rfl⟩ | ⟨t,ft,(⟨other,rfl⟩ | ⟨own,cond,rfl⟩)⟩)
  · exact .inl ⟨T.noHit none,rfl⟩
  · obtain ⟨_,_,pa⟩ := T.1 t ft.1
    exact .inr ⟨t,T.firstHit ft,.inl ⟨by rw [← pa,← T.2]; exact other,rfl⟩⟩
  · obtain ⟨st,_,pa⟩ := T.1 t ft.1
    refine .inr ⟨t,T.firstHit ft,.inr ⟨by rw [← pa,← T.2]; exact own,?_,rfl⟩⟩
    rcases cond with zero | z3
    · exact .inl zero
    · exact .inr (by rw [← st]; exact z3)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
