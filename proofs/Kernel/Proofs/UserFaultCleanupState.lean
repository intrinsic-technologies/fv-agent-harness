import Kernel.Proofs.SlotModelTrapSelected
import Kernel.Proofs.ScheduleRunExitSwitch
import Kernel.Proofs.UserFaultUnmapFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserRun (UserMemory TableFrame)
open Kernel.Proofs.Direct.Schedule (TrapSwitchReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {b c d : PlatformState} {s i : Fin 16} {a : Addr}

structure ExitMachine (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  ready : Ready w e b
  seg : Trap.Segments b
  system : UserState.System b.cpu
  image : UserState.Image b.cpu.external
  memory : UserMemory b.cpu.external
  off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0

theorem ExitMachine.selected (h : Trap.Selected w e s b) : ExitMachine w e b :=
  ⟨h.ready,h.seg,h.system,h.image,h.memory,h.off⟩

theorem ExitMachine.switch (h : ExitMachine w e b)
    (sw : TrapSwitchReturn w e none b 0x200fed c) : ExitMachine w e c := by
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    sw.frame.mono fun _ hp => by grind [Direct.Inputs]
  have desc := TableFrame.stable h.ready.world sw.stable
  refine ⟨sw.ready,sw.segments,sw.system h.system,sw.ready.image h.image tables,
    ⟨h.memory.holes.frame (tables.mono fun _ p => p.area),h.memory.installed.frame desc.fields,
      sw.back,sw.ready.backed,fun u => ?_⟩,?_⟩
  · exact (h.memory.slots u).frame (sw.stable.mono
      fun p hp => (NanoTime.slot_outside h.ready.world u p hp).1)
  · rw [sw.data.debugctl,h.off]

theorem ExitMachine.ordinary (h : ExitMachine w e b)
    (path : Span e sig (Trap.Checked w e sig) k b l c)
    (ready : Ready w e c) (back : UserRun.TrapBacked c.cpu.external) (seg : Trap.Segments c)
    (keep : Kept b c) (data : DataKept b c) (tables : Frame BootPT.area b.cpu.external c.cpu.external) :
    ExitMachine w e c :=
  ⟨ready,seg,h.system.transfer keep.regs,ready.image h.image tables,
    Trap.Checked.memory path h.ready ready keep h.memory back,by rw [data.debugctl,h.off]⟩

structure ExitEffect (i : Fin 16) (a : Addr) (b c : PlatformState) : Prop where
  keep : KeepsRegs [0,1,2,4,6,7,8] b.cpu.GPR c.cpu.GPR
  data : DataKept b c
  caches : Trap.Caches b c
  frame : Frame (OffExit i a) b.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem ExitEffect.trans (h : ExitEffect i a b c) (g : ExitEffect i a c d) : ExitEffect i a b d :=
  ⟨h.keep.trans g.keep,h.data.trans g.data,h.caches.trans g.caches,h.frame.trans g.frame⟩

theorem ExitEffect.switch (sw : TrapSwitchReturn w e none b 0x200fed c) (i : Fin 16) (a : Addr) :
    ExitEffect i a b c :=
  ⟨sw.keep.mono (by simp),sw.data,sw.caches,sw.frame.mono fun _ hp => hp.1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ExitEffect.call {target ret arg : Addr} {y : View}
    (h : ExitCall (view b) a target ret arg y) (mt : Matches y (view c))
    (ha : ExitStack a) (data : DataKept b c) (caches : Trap.Caches b c) (i : Fin 16) :
    ExitEffect i a b c := by
  refine ⟨?_,data,caches,(h.off ha i).trans (mt.mem.mono fun _ hp => hp.1)⟩
  change KeepsRegs _ (view b).regs (view c).regs
  rw [mt.regs]
  exact h.keep.mono (by simp)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
