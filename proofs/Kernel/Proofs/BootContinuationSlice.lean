import Kernel.Proofs.AssemblySlice
import Kernel.Proofs.RegistryPCFirstCut
import Kernel.Proofs.ScheduleRunVisitRecord
import Kernel.Proofs.BootContinuationRequestWindow
import Kernel.Proofs.SlotModelHistoryClock
import Kernel.Proofs.BootContinuationPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86Proofs (memLoad)
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Elf
open Kernel.Proofs.Direct.Schedule (procTF)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model a c : PlatformState} {sig : SignalSchedule} {i k m j l n cost : Nat}
  {up : Bool} {ip entry sp : Addr}

def ToolsReturn (x : TraceStates) (j l : Nat) (ip entry sp : Addr) : Prop :=
  Transport.entered pin x j 0 ∧ regRax (x j).cpu = 31 ∧
  (∀ t, j+1 ≤ t → t < l → (x t).cpu.CPL = 0) ∧
  (x l).cpu.CPL = 3 ∧ Transport.active (x l) 1 ∧
  (x l).cpu.RIP = entry ∧ (x l).cpu.GPR[4] = sp ∧ (x l).cpu.GPR[0] = 0 ∧
  procWord 0 (x l).cpu.external 17 = ip ∧
  procWord 0 (x l).cpu.external 19 = SysTransition.fetchedFlags (x j).cpu.RFLAGS ∧
  procWord 0 (x l).cpu.external 20 = regRsp (x j).cpu ∧
  memLoad (x l).cpu.external (procTF 0 + 112) 64 = 1

theorem Through.sliceHardware (pre : Through w s source e start model sig (j+1))
    (last : Through w s source e start model sig l)
    (result : Assembly.Slice.Result w e sig model j n ip entry sp cost l
      (traceWith e sig model l)) :
    ToolsReturn (traceWith source sig start) j l ip entry sp := by
  obtain ⟨t,x,lo,hi,dispatch,scheduled,out⟩ := result
  have visit := out.queued.pid
  have older : j+1 ≤ l := by omega
  have rel := (last.context l (Nat.le_refl _)).rel
  have root : (traceWith source sig start l).cpu.CR3 =
      (traceWith e sig model l).cpu.CR3 := congrArg (·.CR3) rel.cpu
  have regs : (traceWith source sig start l).cpu.GPR =
      (traceWith e sig model l).cpu.GPR := rel.matches.regs
  obtain ⟨nr,pc,fl,rsp,pid⟩ := last.getpidHeld older visit.number visit.issued.call
    visit.queued out.pending.held
  have oldPid : ProcessRun.field (traceWith source sig start j) 0 692 = 1 :=
    (last.pid (by omega) 0).trans visit.firstPid
  refine ⟨(pre.callRegisters visit.issued).1,nr,?_,
    (congrArg (·.CPL) rel.cpu).trans out.pending.active.slot.user.cpl,?_,
    rel.matches.pc.trans out.rip,?_,?_,pc,fl,rsp,?_⟩
  · intro u lower upper
    have eq : (traceWith source sig start u).cpu.CPL = (traceWith e sig model u).cpu.CPL :=
      congrArg (·.CPL) (last.context u (Nat.le_of_lt upper)).rel.cpu
    apply eq.trans
    rcases Nat.lt_or_ge u t with early | late
    · exact ((dispatch.traced rfl visit.issued.covered).2.2 u lower early).kernel
    · exact ((scheduled.traced visit.index.2.2 visit.index.2.1).2.2 u late upper).priv
  · unfold Transport.active
    rw [root]
    exact out.pending.active.slot.active
  · rw [regs]
    exact out.rsp
  · rw [regs]
    exact out.rax
  · rw [oldPid] at pid
    exact pid

end Kernel.Proofs.Direct.BootPair
