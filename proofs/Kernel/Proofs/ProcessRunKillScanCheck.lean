import Kernel.Proofs.ProcessRunKillScanResult

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def FirstHit (m : Ram) (pid : BitVec 32) (t : Nat) : Prop :=
  t < 16 ∧ Hit m pid t ∧ ∀ s, s < t → ¬ Hit m pid s

def NoHit (m : Ram) (pid : BitVec 32) : Prop := ∀ t, t < 16 → ¬ Hit m pid t

def callerPid (m : Ram) (p : Addr) : BitVec 32 := memLoad m (p + 0x2b4) 32

def Victim (m : Ram) (pid : BitVec 32) (p sig : Addr) (t : Nat) : Prop :=
  FirstHit m pid t ∧ parentAt m t = callerPid m p ∧ sig ≠ 0 ∧ stateAt m t ≠ 3

def ScanResult (m : Ram) (pid : BitVec 32) (p sig r : Addr) : Prop :=
  (NoHit m pid ∧ r = esrch) ∨
  ∃ t, FirstHit m pid t ∧
    ((parentAt m t ≠ callerPid m p ∧ r = eperm) ∨
     (parentAt m t = callerPid m p ∧ (sig = 0 ∨ stateAt m t = 3) ∧ r = 0))

def hitCost (m : Ram) (p sig : Addr) (t : Nat) : Nat :=
  if parentAt m t ≠ callerPid m p then 9 else if sig = 0 then 10 else 12

def outCost (c : Nat → Nat) (m : Ram) (pid : BitVec 32) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, k => if Hit m pid k then c k else 0
  | left+2, k => if Hit m pid k then c k else outCost c m pid (left+1) (k+1)

variable {base : Regs} {m : Ram} {pid : BitVec 32}

theorem afterScan {R : View → Prop} {c : Nat → Nat}
    (hit : ∀ t w, FirstHit m pid t → ScanHit base m t w →
      SysTransition.History.Safe.Proof (c t) w R)
    (ended : ∀ w, NoHit m pid → ScanEnded base m w → SysTransition.History.Safe.Proof 0 w R)
    (left : Nat) : ∀ k w, left + 1 + k = 16 → (∀ s, s < k → ¬ Hit m pid s) →
      Scan base m pid (left+1) k w →
      SysTransition.History.Safe.Proof (outCost c m pid (left+1) k) w R := by
  induction left with
  | zero =>
    intro k w hk before hs
    have k15 : k = 15 := by omega
    subst k15
    change if Hit m pid 15 then ScanHit base m 15 w else ScanEnded base m w at hs
    change SysTransition.History.Safe.Proof (if Hit m pid 15 then c 15 else 0) w R
    by_cases h15 : Hit m pid 15
    · rw [ite_eq_left h15] at hs ⊢
      exact hit 15 w ⟨by omega,h15,before⟩ hs
    · rw [ite_eq_right h15] at hs ⊢
      refine ended w (fun t ht ht' => ?_) hs
      by_cases e : t = 15
      · subst e
        exact h15 ht'
      · exact before t (by omega) ht'
  | succ left ih =>
    intro k w hk before hs
    change (if Hit m pid k then ScanHit base m k w else Scan base m pid (left+1) (k+1) w) at hs
    change SysTransition.History.Safe.Proof
      (if Hit m pid k then c k else outCost c m pid (left+1) (k+1)) w R
    by_cases hh : Hit m pid k
    · rw [ite_eq_left hh] at hs ⊢
      exact hit k w ⟨by omega,hh,before⟩ hs
    · rw [ite_eq_right hh] at hs ⊢
      refine ih (k+1) w (by omega) (fun s hs' => ?_) hs
      by_cases e : s = k
      · subst e
        exact hh
      · exact before s (by omega)

variable {rs : Regs} {m0 : Ram}

theorem scanFrom {z : View} (h : PidReady rs m0 z) (good : ¬ BadPid rs[6])
    (caller : Inside Direct.Inputs (rs[7] + 0x2b4) 4)
    (safe : ∀ t, ¬ Victim (killStack rs m0) (rs[6].setWidth 32) rs[7] rs[2] t) :
    SysTransition.History.Safe.Proof
      (4 + (loopCost (killStack rs m0) (rs[6].setWidth 32) 16 0 +
        outCost (hitCost (killStack rs m0) rs[7] rs[2]) (killStack rs m0) (rs[6].setWidth 32) 16 0))
      z (fun w => ∃ r, Failed rs m0 r w ∧
        ScanResult (killStack rs m0) (rs[6].setWidth 32) rs[7] rs[2] r) := by
  refine AvoidCert.bind (kill_goodpid h good) fun u ⟨head,b⟩ => ?_
  have pid15 : u.regs[15].setWidth 32 = rs[6].setWidth 32 := by rw [b.pid]
  refine AvoidCert.bind (scan head pid15) fun w hw => ?_
  refine afterScan (fun t v ft hv => ?_) (fun v none hv => ?_) 15 0 w rfl
    (fun _ s => absurd s (Nat.not_lt_zero _)) hw
  · have hk : t < 16 := ft.1
    unfold hitCost
    by_cases own : parentAt (killStack rs m0) t = callerPid (killStack rs m0) rs[7]
    · rw [ite_eq_right (fun ne => ne own)]
      by_cases zero : rs[2] = 0
      · rw [ite_eq_left zero]
        exact (hitZero hk hv b.proc caller own (b.sig.trans zero)).weaken fun x hx =>
          ⟨0,hx.failed b,.inr ⟨t,ft,.inr ⟨own,.inl zero,rfl⟩⟩⟩
      · rw [ite_eq_right zero]
        have z3 : stateAt (killStack rs m0) t = 3 :=
          Classical.byContradiction fun live => safe t ⟨ft,own,zero,live⟩
        exact (hitZombie hk hv b.proc caller own (fun e => zero (b.sig.symm.trans e)) z3).weaken
          fun x hx => ⟨0,hx.failed b,.inr ⟨t,ft,.inr ⟨own,.inr z3,rfl⟩⟩⟩
    · rw [ite_eq_left own]
      exact (hitEperm hk hv b.proc caller own).weaken fun x hx =>
        ⟨eperm,hx.failed b,.inr ⟨t,ft,.inl ⟨own,rfl⟩⟩⟩
  · exact .done ⟨esrch,hv.failed b,.inl ⟨none,rfl⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessKill
