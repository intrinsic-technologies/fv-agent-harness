import Kernel.Proofs.RunServicePreserves
import Kernel.Proofs.ServiceTailRearm

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {k : Nat} {t : BusCpu} {m n : Ram}

structure Scheduled (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop where
  actual : traceWith e sig b k = x
  index : x.stepNum = k
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  armed : Service.Shadow.Rearmed x.nic.cfg x.nic.dev x.cpu.external

theorem Scheduled.next (a : Scheduled e sig b k x)
    (step : BusStep e (raiseSignal (sig k) x) t) :
    Scheduled e sig b (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  have actual := a.actual
  subst x
  have raised := raised_fields (sig k) (traceWith e sig b k)
  refine ⟨(next_trace (sig := sig) (b₀ := b) (k := k) step.retire).1,
    congrArg Nat.succ (raised.2.2.1.trans a.index),?_,Service.rearmed _ _ _⟩
  exact (congrArg (fun n : NicState => n.cfg.dma) raised.1).trans a.dma

abbrev CqPage := Window 0x1605000 4096

def ClearCq (m : Ram) : Prop := ∀ p, CqPage p → peek m p = some 0

theorem ClearCq.frame (zero : ClearCq m) (mem : Frame CqPage m n) : ClearCq n :=
  fun p hp => (mem p hp).trans (zero p hp)

theorem cq_dma {p : Addr} (hp : CqPage p) : c6iMetalLayout.nicDma.contains p :=
  region_dma (.inl hp)

end Kernel.Proofs.Direct.RunService
