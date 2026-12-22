import Kernel.Proofs.BootContinuationSpan
import Kernel.Proofs.SysTransitionDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model c : PlatformState} {sig : SignalSchedule} {k j n : Nat}
  {ip sp : Addr} {up : Bool} {i : Fin 16}

theorem Through.callRegisters (pre : Through w s source e start model sig (j+1))
    (hit : IssuedCall w e sig model j i n ip) :
    Transport.entered pin (traceWith source sig start) j i ∧
      (traceWith source sig start (j+1)).cpu.GPR =
        SysTransition.savedRegs (traceWith source sig start j).cpu ip := by
  have before := (pre.context j (Nat.le_succ _)).rel
  have after := (pre.context (j+1) (Nat.le_refl _)).rel
  obtain ⟨cpl,slot,kernel,pc,root⟩ := hit.call.entered
  have active (t : Nat) (le : t ≤ j+1)
      (sel : Transport.active (traceWith e sig model t) i) :
      Transport.active (traceWith source sig start t) i := by
    have eq : (traceWith source sig start t).cpu.CR3 = (traceWith e sig model t).cpu.CR3 :=
      congrArg (·.CR3) (pre.context t le).rel.cpu
    unfold Transport.active
    rw [eq]
    exact sel
  refine ⟨⟨(congrArg (·.CPL) before.cpu).trans cpl,active j (Nat.le_succ _) slot,
    (congrArg (·.CPL) after.cpu).trans kernel,after.matches.pc.trans pc,
    active (j+1) (Nat.le_refl _) root⟩,?_⟩
  have regs : (traceWith source sig start j).cpu.GPR = (traceWith e sig model j).cpu.GPR :=
    before.matches.regs
  have flags : (traceWith source sig start j).cpu.RFLAGS =
      (traceWith e sig model j).cpu.RFLAGS := before.matches.flags
  refine after.matches.regs.trans (hit.call.regs.trans ?_)
  unfold SysTransition.savedRegs
  rw [regs,flags]

end Kernel.Proofs.Direct.BootPair
