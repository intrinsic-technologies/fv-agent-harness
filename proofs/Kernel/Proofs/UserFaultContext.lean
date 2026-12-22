import Kernel.Proofs.UserFaultCaller
import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.UserRunTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {i : Fin 16} {j : Fin 32}

structure Context (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  ready : Ready w e b
  back : UserRun.TrapBacked b.cpu.external
  cs : b.cpu.CS = kcs
  ss : b.cpu.SS = DescriptorRead.kss ∨ ∃ old, b.cpu.SS = nullDataSegment old
  nonCode : b.cpu.SS.is_code = some false
  flatStack : b.cpu.SS.is_64bit_mode_data_segment = some false
  data : UserInstr.Segments b.cpu
  system : UserState.System b.cpu
  image : UserState.Image b.cpu.external
  holes : UserAccess.Holes b.cpu.external
  busOff : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0

theorem Context.segments (h : Context w e b) : Trap.Segments b := by
  rcases h.ss with kernel | null
  · exact .inl (Segments.kernel h.cs kernel)
  · exact .inr ⟨h.cs,null⟩

theorem Context.transfer (h : Context w e b) (ready : Ready w e c)
    (back : UserRun.TrapBacked c.cpu.external) (keep : Kept b c) (data : DataKept b c)
    (cs : c.cpu.CS = kcs) (ss : c.cpu.SS = b.cpu.SS)
    (tables : Frame BootPT.area b.cpu.external c.cpu.external) : Context w e c := by
  refine ⟨ready,back,cs,ss.symm ▸ h.ss,?_,?_,data.segments h.data,h.system.transfer keep.regs,
    ready.image h.image tables,h.holes.frame (tables.mono fun _ hp => hp.area),?_⟩
  · rw [ss,h.nonCode]
  · rw [ss,h.flatStack]
  · rw [data.debugctl,h.busOff]

theorem Context.exit (h : Context w e b) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (caller : Caller i j (view b)) (ready : Ready w e c)
    (back : UserRun.TrapBacked c.cpu.external) (keep : Kept b c) (data : DataKept b c)
    (cs : c.cpu.CS = kcs) (ss : c.cpu.SS = b.cpu.SS)
    (run : AtExit i j (view b) (view c)) :
    Context w e c ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
      ramReadU32 c.cpu.external KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32 :=
  ⟨h.transfer ready back keep data cs ss run.tables,keep.root.trans root,run.current caller⟩

theorem Context.scheduler (h : Context w e b) (root : b.cpu.CR3 = c6iMetalLayout.kernelPml4)
    (ready : Ready w e c) (back : UserRun.TrapBacked c.cpu.external)
    (keep : Kept b c) (data : DataKept b c) (cs : c.cpu.CS = kcs) (ss : c.cpu.SS = b.cpu.SS)
    (run : AtSchedule (view b) (view c)) :
    Context w e c ∧ c.cpu.CR3 = c6iMetalLayout.kernelPml4 :=
  ⟨h.transfer ready back keep data cs ss run.tables,keep.root.trans root⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
