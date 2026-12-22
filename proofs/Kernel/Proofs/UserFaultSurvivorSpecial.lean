import Kernel.Proofs.ScheduleRunStartupBase
import Kernel.Proofs.RegistryPCJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open Kernel.Proofs.Direct.Schedule (NullAt BaseAt afterBase nullPc null_effect null_segments
  null_ready base_effect base_ready setup_control StartDetail Control controlImage fx_table_input based_segments withBase)
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c : PlatformState} {o : StepObs} {t : BusCpu} {base : PlatformState}

structure SetupPost (w : InitialWorld) (e : PlatformEnv) (a c : PlatformState) : Prop where
  ready : Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  cs : c.cpu.CS = a.cpu.CS
  ss : c.cpu.SS = a.cpu.SS
  kept : Kept a c
  debugctl : c.cpu.IA32_DEBUGCTL = a.cpu.IA32_DEBUGCTL
  regs : c.cpu.GPR = a.cpu.GPR
  flags : c.cpu.RFLAGS = a.cpu.RFLAGS
  stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external

theorem SetupPost.serviced {o : StepObs} (post : Ready w e c) (hw : valid w)
    (back : UserRun.TrapBacked a.cpu.external)
    (svc : Nmi.LiveServiced w e a t c o) (bus : t.external = (input e a).external)
    (fixed : fixedPart t = fixedPart (controlImage a.cpu t))
    (root : t.CR3 = a.cpu.CR3) (regs : t.GPR = a.cpu.GPR) (flags : t.RFLAGS = a.cpu.RFLAGS) :
    SetupPost w e a c := by
  have eq : fixedPart c.cpu = fixedPart (controlImage a.cpu t) := by rw [svc.cpu]; exact fixed
  have fr := svc.frame
  rw [bus] at fr
  have stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.2
  let z := {a with cpu := controlImage a.cpu t}
  have aux : Kept a z :=
    ⟨⟨⟨rfl,root,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,.refl _⟩
  have backed : UserRun.TrapBacked t.external.ram := by
    rw [bus]
    exact back
  refine ⟨post,backed.frame (svc.frame.mono fun _ hp dma =>
      UserRun.trap_off_nic hw hp (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma)),
    congrArg (·.CS) eq,congrArg (·.SS) eq,
    aux.trans (.ofFixed eq (stable.mono fun _ hp => Inputs.stable post.world (fx_table_input hp.1))),
    congrArg (·.IA32_DEBUGCTL) eq,?_,?_,stable⟩
  · rw [svc.cpu]; exact regs
  · rw [svc.cpu]; exact flags

structure SegDone (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : Ready w e c
  back : UserRun.TrapBacked c.cpu.external
  segments : Trap.Segments c
  caches : Trap.Caches b c
  kept : Kept b c
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  pc : c.cpu.RIP = b.cpu.RIP + 2

omit [Kernel.Proofs.NetworkConfig] in
theorem cachesOf (cs : c.cpu.CS = a.cpu.CS) (ss : c.cpu.SS = a.cpu.SS) : Trap.Caches a c :=
  ⟨fun h => cs.trans h,fun h => ss.trans h,fun _ h => ss.trans h⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
