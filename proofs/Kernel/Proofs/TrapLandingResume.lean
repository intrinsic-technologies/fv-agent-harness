import Kernel.Proofs.TrapLandingFlags
import Kernel.Proofs.TrapLandingKernel
import Kernel.Proofs.TrapLandingService
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {sp fl : Addr}
variable {sig : SignalSchedule} {k : Nat} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem land_core {inst : Bindings} {s : BusCpu} (m : Direct.Schedule.SlotCore inst s)
    (sp fl : Addr) : Direct.Schedule.SlotCore inst (land s sp fl) := by
  let f := m.machine
  have rpl : Segment_Selector.RPL kcs.selector = 0 := by decide
  refine ⟨⟨⟨f.cr0,f.pat,f.deft,f.fixed,f.base,f.mask⟩,f.env,f.cr4,f.nxe,f.lme,f.lma,f.cr3⟩,
    kcs_flat,rfl,rfl,rpl,rfl,m.debug,?_,m.mapping,rfl⟩
  intro stack
  cases stack
  · exact m.seg false
  · exact ⟨rfl,rfl⟩

structure Resumed (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (sp fl : Addr)
    (c : PlatformState) (o : StepObs) : Prop where
  before : Ready w e a
  clean : Clean fl
  iret : Returning (bindAt e a) sp (maskedFlags fl) (input e a)
  svc : Nmi.LiveServiced w e a (result e a sp (maskedFlags fl)) c o

namespace Resumed
variable (r : Resumed w e a sp fl c o)
include r

theorem atTime (tick : Addr) :
    Direct.Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e c) := by
  have core := land_core (r.before.atTime tick) sp (maskedFlags fl)
  rw [r.svc.input_eq]
  exact core.transfer (inst := mkStepBindings e.staticBindings tick) rfl ((r.svc.region r.before.world).mono fun _ hp => .inl (.inr (.inl hp)))

theorem flags : c.cpu.RFLAGS = resumeFlags a.cpu.RFLAGS fl := by rw [r.svc.cpu]; rfl

theorem cleanFlags : Clean c.cpu.RFLAGS := by
  rw [r.flags]
  exact r.clean.resume _

theorem registers :
    c.cpu.GPR = Vector.set a.cpu.GPR (gprIndex 4) sp ∧ c.cpu.RIP = 0x207070 ∧
    c.cpu.CS = kcs ∧ c.cpu.SS = kss ∧ c.cpu.MXCSR = a.cpu.MXCSR := by
  rw [r.svc.cpu]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem data : DataKept a c := by
  constructor <;> rw [r.svc.cpu] <;> rfl

theorem kept : Kept a c := by
  refine ⟨?_,(r.svc.region r.before.world).mono fun _ hp => .inl (.inr (.inl hp.1))⟩
  rw [r.svc.cpu]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem frame : Frame Inputs a.cpu.external c.cpu.external :=
  (r.svc.region r.before.world).mono fun _ hp => .inl (.inr (.inr hp))

theorem back (h : UserRun.TrapBacked a.cpu.external) : UserRun.TrapBacked c.cpu.external :=
  h.frame (r.svc.frame.mono fun _ hp dma => UserRun.trap_off_nic r.before.world hp
    (nicAsyncDmaMemory_subset_nicMemory r.before.world.1.nicMmioBaseValid dma))

theorem run : Prelude.ExecutionReady {c.cpu with Current_Event := .No_Event} := by
  have q := r.before.run
  have ok := r.cleanFlags
  rw [r.svc.cpu] at ok ⊢
  exact ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
    ⟨ok.tf⟩,⟨ok.rf⟩,q.repeatClear,q.msr⟩

theorem event : c.cpu.Current_Event = a.cpu.Current_Event := by rw [r.svc.cpu]; rfl

theorem ready : Ready w e c := by
  have h := r.before
  have s := r.svc
  have hw := h.world
  have tbl := h.tables
  refine ⟨⟨hw,s.immutable hw h.code,s.present hw h.present,r.run,?_,r.cleanFlags.mask,
    ?_,?_,?_,s.tables hw ⟨tbl.gdtr,tbl.idtr,tbl.tr,tbl.ldtr,tbl.installed⟩,
    s.backed hw h.backed,r.cleanFlags.nt,?_,s.precise,s.dma h.dma,s.bar h.bar⟩,r.atTime⟩
  · rw [s.cpu]; exact h.aet
  · rw [s.cpu]; rfl
  · rw [s.cpu]; exact h.vmx
  · rw [r.event]; exact h.event
  · rw [r.flags]; exact resume_vm h.vm fl

end Resumed

theorem Resumed.tracked (r : Resumed w e (raiseSignal (sig k) b) sp fl c o) :
    Live.Tracked w e sig k b c o := by
  have s := r.svc
  have edge : Edge e sig k b c o := s.exactStep
  refine ⟨s.safe,s.privateStep,s.noMmio,s.quiet,s.uart,?_,s.precise,edge.timing.2.2.1,?_⟩
  · rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact s.fixedFrame r.before.world (.refl _)
  · intro del
    exact Bool.noConfusion (r.ready.free.symm.trans del.2)

theorem Resumed.carries (r : Resumed w e (raiseSignal (sig k) b) sp fl c o) :
    Resume.Carries sig k b c := fun pending => r.event.symm.trans pending

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
