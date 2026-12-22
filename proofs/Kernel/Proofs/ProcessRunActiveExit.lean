import Kernel.Proofs.ProcessRunReleasePlan
import Kernel.Proofs.UserFaultCleanupValues
import Kernel.Proofs.UserStateMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (lm entryAddr RoleBytes)
open Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitMachine ExitStack Resources CleanupStep Cleaned cleanupCost cleanupPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j l : Nat}
  {s i : Fin 16} {b c d : PlatformState} {a ret : Addr}

theorem AtCleanup.reads (h : AtCleanup w e s i a ret b c) (ha : ExitStack a)
    (path : Span e sig (CleanupStep w e sig) k b j c) (t : Fin 16) :
    Frame (UserState.Reads t) b.cpu.external c.cpu.external := by
  obtain ⟨y,done,mt⟩ := h.release
  rintro p (slot | pages | tab)
  · exact CleanupStep.slotFrame path h.selected.ready.world t p slot
  · exact (mt.mem p (Inputs.tables pages.1)).trans (done.tables ha p pages.1)
  · exact (CleanupStep.tables path).fields p tab

structure OrphanEntry (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a ret : Addr)
    (b d : PlatformState) : Prop where
  machine : ExitMachine w e d
  caches : Trap.Caches b d
  data : DataKept b d
  pc : d.cpu.RIP = 0x200ff7
  sp : d.cpu.GPR[4] = a
  regs : ExitRegs i (exitStatus (view b)) d.cpu.GPR
  root : d.cpu.CR3 = c6iMetalLayout.kernelPml4
  slot : memLoad d.cpu.external 0x20d1f0 32 = 0xffffffff
  saved : ExitSaved b.cpu.GPR a ret d.cpu.external
  stack : Frame (Window (a.toNat + 40) (0x1240000 - (a.toNat + 40)))
    b.cpu.external d.cpu.external
  roles : Frame RoleBytes b.cpu.external d.cpu.external
  values : ∀ (t : Fin 16) (v : Nat) (u : UInt8),
    userMappedByte d.cpu.external v u t ↔ t ≠ i ∧ userMappedByte b.cpu.external v u t
  cleanup : ∃ c, AtCleanup w e i i a ret b c ∧ Cleaned w e i i a c d

theorem AtCleanup.active (h : AtCleanup w e i i a ret b c) (ha : ExitStack a)
    (old : UserState.Image b.cpu.external)
    (path : Span e sig (CleanupStep w e sig) k b j c)
    (reset : Span e sig (CleanupStep w e sig) j c l d)
    (out : Cleaned w e i i a c d) : OrphanEntry w e i a ret b d := by
  obtain ⟨bx,idx,status,_,_⟩ := out.registers h.regs.proc h.regs.idx
  refine ⟨out.machine,h.caches.trans out.effect.caches,h.data.trans out.effect.data,
    out.pc,out.sp,⟨bx,status.trans h.regs.statusWord,idx⟩,
    out.root.trans (ite_eq_left rfl),out.slot.trans (ite_eq_left rfl),
    out.saved ha h.saved,h.stack.trans ((out.stack ha).mono ?_),
    (h.guards.mono fun _ hp => .inr hp).trans (out.roles ha),?_,c,h,out⟩
  · intro p hp
    have := ha.hi
    unfold Window at hp ⊢
    omega
  · intro t v u
    exact (out.values ha h.selected.image reset t v u).trans
      (and_congr_right fun _ => (old.focus t).value_frame (h.reads ha path t))

end Kernel.Proofs.Direct.SlotModel.ProcessRun
