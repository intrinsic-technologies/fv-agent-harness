import Kernel.Proofs.ProcessRunCleanup
import Kernel.Proofs.UserFaultCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (lm entryAddr)
open Direct.UserMap (cr3Addr cr3_input)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources CleanupStep cleanupCost ownerCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {s i : Fin 16} {b c : PlatformState} {a ret : Addr} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem Released.tables (h : Released x i a ret y) (ha : ExitStack a) :
    Frame BootPT.area x.ram y.ram := by
  apply (h.stack ha).mono
  intro p hp
  have := ha.hi
  unfold BootPT.area at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Released.owner (h : Released x i a ret y) (ha : ExitStack a) :
    memLoad y.ram 0x20d1f8 32 = memLoad x.ram 0x20d1f8 32 := by
  apply (h.frame ha).load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  have := ha.lo
  simp only [BitVec.reduceToNat] at lo hi
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

structure AtCleanup (w : InitialWorld) (e : PlatformEnv) (s i : Fin 16) (a ret : Addr)
    (b c : PlatformState) : Prop where
  selected : Trap.Selected w e s c
  keep : Kept b c
  data : DataKept b c
  caches : Trap.Caches b c
  pc : c.cpu.RIP = 0x200fbd
  sp : c.cpu.GPR[4] = a
  regs : ExitRegs i (exitStatus (view b)) c.cpu.GPR
  r12 : c.cpu.GPR[12] = b.cpu.GPR[12]
  r13 : c.cpu.GPR[13] = b.cpu.GPR[13]
  saved : ExitSaved b.cpu.GPR a ret c.cpu.external
  stack : Frame (Window (a.toNat + 40) (0x1240000 - (a.toNat + 40)))
    b.cpu.external c.cpu.external
  guards : Frame SysTransition.GuardBytes b.cpu.external c.cpu.external
  paging : Paging.LayoutWords c.cpu.external
  cr3 : memLoad c.cpu.external (cr3Addr i) 64 = memLoad b.cpu.external (cr3Addr i) 64
  owner : memLoad c.cpu.external 0x20d1f8 32 = memLoad b.cpu.external 0x20d1f8 32
  release : ∃ y, Released (view b) i a ret y ∧ Direct.Matches y (view c)

theorem AtCleanup.of_match (sel : Trap.Selected w e s c) (keep : Kept b c)
    (data : DataKept b c) (cache : Trap.Caches b c) (ha : ExitStack a)
    (old : Paging.LayoutWords b.cpu.external) (h : Released (view b) i a ret y)
    (mt : Direct.Matches y (view c)) : AtCleanup w e s i a ret b c := by
  have regs : c.cpu.GPR = y.regs := mt.regs
  have mem : Frame Inputs y.ram c.cpu.external := mt.mem
  refine ⟨sel,keep,data,cache,mt.pc.trans h.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,y,h,mt⟩
  · rw [regs]; exact h.sp
  · rw [regs]; exact h.regs
  · rw [regs]; exact h.r12
  · rw [regs]; exact h.r13
  · apply h.saved.frame ha.area
    exact mem.mono fun _ hp => Workspace.input (ha.area.inside.2.2 _ hp.1 hp.2)
  · intro p hp
    have := ha.lo
    have := ha.hi
    have input : Inputs p := by
      unfold Window at hp
      exact Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
    exact (mem p input).trans (h.stack ha p hp.1)
  · exact (h.guards ha).trans (mem.mono fun _ hp => hp.input)
  · exact (h.paging ha old).frame (mem.mono fun _ hp => by grind [Direct.Inputs])
  · exact (mem.load (n := 64) (cr3_input i)).trans (h.cr3 ha)
  · have ownerIn : Inside Inputs 0x20d1f8 4 :=
      fpuOwner.mono fun _ hp => Workspace.input hp
    exact (mem.load (n := 32) ownerIn).trans (h.owner ha)

theorem AtCleanup.current (h : AtCleanup w e s i a ret b c)
    (cur : ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32) :
    ramReadU32 c.cpu.external lm.currentSlotAddr = s.val.toUInt32 :=
  (SysTransition.same_current h.guards).trans cur

theorem AtCleanup.cost (h : AtCleanup w e s i a ret b c) :
    cleanupCost c.cpu.external s i = cleanupCost b.cpu.external s i := by
  unfold cleanupCost ownerCost ownsFp
  rw [h.owner]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
