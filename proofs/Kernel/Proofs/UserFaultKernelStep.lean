import Kernel.Proofs.UserFaultKernel
import Kernel.Proofs.UserFaultPending
import Kernel.Proofs.UserRunBoot
import Kernel.Proofs.UserRunDispatch

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open DescriptorRead
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false
set_option pp.maxSteps 280

structure KernelReady (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop where
  access : RunNmi.Access inst s
  root : s.CR3 = c6iMetalLayout.slotPml4 i
  tables : Tables s
  more : Installed s.external.ram
  back : UserRun.TrapBacked s.external.ram
  dispatch : UserRun.Dispatch s
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  priv : s.CPL = 0
  cs : s.CS = SysTransition.entryCS
  ss : s.SS = kss
  mov : s.Event_Blocked.MOVSS_BLOCKING = false
  single : s.Debug_Single_Step_Trap_Detected = true
  task : s.Debug_Task_Switch_Trap_Detected = false
  bus : s.Debug_Bus_Lock_Trap_Detected = false

variable {i : Fin 16} {s : BusCpu} {e : PlatformEnv} {c : PlatformState}

theorem kernel_replay (s : BusCpu) (st : UInt8) (m : Ram) (es : Events) :
    UserInstr.ReplayWith es (kernelDebugExit s) (kernelDebugExit (UserInstr.perturb s st m es))
      s.external.ram m := by
  have pair := fault_replay false debugInfo debugHardware (UserRun.debugException_replay s st m es)
  refine ⟨pair.trace,?_,pair.uart,pair.stores,pair.bytes⟩
  unfold kernelDebugExit
  rw [← pair.cpu]
  rfl

theorem kernel_post (i : Fin 16) (s : BusCpu) (mask : s.RFLAGS.extractLsb' 9 1 = 0)
    (uart : s.external.writesRev = []) (stores : s.external.storesRev = []) :
    UserInstr.Post i (UserInstr.ramCpu s) (kernelDebugExit s) := by
  have logs := (kernelFrame s).logs s.external
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    (masked s.RFLAGS).trans mask.symm,.inr ⟨rfl,.inr ⟨1,rfl⟩⟩,?_,?_,?_,?_,?_⟩
  · rw [kernel_external]
    exact ((kernelFrame s).frame s.external).mono fun _ hp h => hp (.inr ⟨rfl,h⟩)
  · change extractNewPortEvents "platform.io_read" PortReadEvent.mk s.traceEventsRev.length
      (List.replicate 5 ("isa.memory","store") ++
       (List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev)) = []
    rw [memory_ports _ _ (by decide),memory_ports _ _ (by decide)]
    exact (NoPort.same (xs := s.traceEventsRev)).empty.1
  · change extractNewPortEvents "platform.io_write" PortWriteEvent.mk s.traceEventsRev.length
      (List.replicate 5 ("isa.memory","store") ++
       (List.replicate 4 ("isa.memory","load") ++ s.traceEventsRev)) = []
    rw [memory_ports _ _ (by decide),memory_ports _ _ (by decide)]
    exact (NoPort.same (xs := s.traceEventsRev)).empty.2
  · rw [kernel_external]
    exact logs.2.1.trans uart
  · intro x hx
    rw [kernel_external,logs.1,stores,List.append_nil,List.mem_reverse] at hx
    exact .inr ⟨rfl,(kernelFrame s).dest hx⟩

namespace KernelReady

variable [inst : Bindings]

theorem perturb (h : KernelReady inst i s) (st : UInt8) (m : Ram) (es : Events)
    (agree : AgreeOn (UserInstr.ReadSet i) m s.external.ram) (support : UserInstr.StackSupport s.external.ram m) :
    KernelReady inst i (UserInstr.perturb s st m es) := by
  have f : Frame (RunNmi.Visible i) s.external.ram m := fun p hp => agree p (read_visible hp)
  have a := h.access.other h.root {s.external with ram := m,status := st} f
  have table : Frame (DescriptorTables c6iMetalLayout).contains s.external.ram m :=
    f.mono (fun _ hp => .inr (.inr hp))
  have d := h.dispatch
  exact ⟨a.same rfl rfl,h.root,⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,
    h.tables.installed.descriptor_frame table⟩,h.more.frame table,
    fun p hp => support p hp (h.back p hp),⟨d.event,d.sti,d.masked,d.active,d.aet,d.cr4⟩,
    h.vmx,h.priv,h.cs,h.ss,h.mov,h.single,h.task,h.bus⟩

theorem step (h : KernelReady inst i s) :
    X86.Machine.step s = some (.next (kernelDebugExit s)) := by
  have delay : ¬ UserRun.TakeNmi s := fun take => Bool.noConfusion (take.single.symm.trans h.single)
  have check := pending (s := resetStepFields s) h.access.machine.env h.access.flat
    h.access.machine.lma h.access.debug h.dispatch.aet h.mov h.single h.task h.bus s.Branch_Taken
  let d := UserRun.debugException s
  have hc := h.access
  have m := hc.machine
  have hd : RunNmi.Access inst d :=
    ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,
      m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,hc.flat,hc.cpl,hc.debug,hc.boot,hc.root⟩
  have ht : Tables d :=
    ⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩
  have handle := kernel_handle hd ht h.back h.more h.dispatch.active h.vmx h.priv h.cs h.ss rfl rfl
  have run := UserRun.step_debug_fault (h.dispatch.deferred delay) check handle
  rw [UserRun.faultExit,h.mov] at run
  exact run

end KernelReady

theorem kernel_synchronous (h : KernelReady (bindAt e c) i (input e c)) :
    UserRun.Synchronous i e c ∧ BusStep e c (kernelDebugExit (input e c)) := by
  letI : Bindings := bindAt e c
  refine ⟨.inr ⟨_,h.step,kernel_post i (input e c) h.dispatch.masked rfl rfl,?_⟩,h.step⟩
  intro st m es agree support
  have alt := h.perturb st m es agree support
  exact ⟨_,alt.step,kernel_replay _ _ _ _,kernel_post i _ alt.dispatch.masked rfl rfl⟩

end Kernel.Proofs.Direct.UserFault
