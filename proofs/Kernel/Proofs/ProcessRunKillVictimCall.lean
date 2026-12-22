import Kernel.Proofs.ProcessRunKillScanRow

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem FirstHit.unique {m : Ram} {pid : BitVec 32} {t t' : Nat} (a : FirstHit m pid t)
    (b : FirstHit m pid t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with h | h | h
  · exact absurd a.2.1 (b.2.2 t h)
  · exact h
  · exact absurd b.2.1 (a.2.2 t' h)

variable {rs : Regs} {m0 : Ram}

theorem scanVictimFrom {z : View} (h : PidReady rs m0 z) (good : ¬ BadPid rs[6])
    (caller : Inside Direct.Inputs (rs[7] + 0x2b4) 4) {t : Nat}
    (vt : Victim (killStack rs m0) (rs[6].setWidth 32) rs[7] rs[2] t) :
    SysTransition.History.Safe.Proof
      (4 + (loopCost (killStack rs m0) (rs[6].setWidth 32) 16 0 +
        outCost (fun _ => 12) (killStack rs m0) (rs[6].setWidth 32) 16 0))
      z (fun w => ∃ base, ScanBase rs base ∧ VictimCall base (killStack rs m0) t w) := by
  refine AvoidCert.bind (kill_goodpid h good) fun u ⟨head,b⟩ => ?_
  have pid15 : u.regs[15].setWidth 32 = rs[6].setWidth 32 := by rw [b.pid]
  refine AvoidCert.bind (scan head pid15) fun w hw => ?_
  refine afterScan (fun t' v ft hv => ?_) (fun v none _ => absurd vt.1.2.1 (none t vt.1.1)) 15 0 w rfl
    (fun _ s => absurd s (Nat.not_lt_zero _)) hw
  have e := ft.unique vt.1
  subst e
  have nine : u.regs[3] ≠ 0 := fun z3 => vt.2.2.1 (b.sig.symm.trans z3)
  exact (hitVictim ft.1 hv b.proc caller vt.2.1 nine vt.2.2.2 b.sp).weaken fun x hx => ⟨u.regs,b,hx⟩

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x : View}

end Kernel.Proofs.Direct.SlotModel.ProcessKill
