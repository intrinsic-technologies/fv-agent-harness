import Kernel.Proofs.PrepMsrKillCleanup
import Kernel.Proofs.ProcessRunActiveExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun (lm entryAddr RoleBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat procTF_inside)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseFixed releaseCost AtCleanup
  ExitSaved ExitRegs ownsFp exitStatus)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (Resources CleanupStep ownerCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j l : Nat}
  {p i : Fin 16} {b c d : PlatformState} {x y : View}

theorem releaseCaller (h : AtCleanup w e p i base 0x201e09 b c) :
    Frame (CallerBytes p) b.cpu.external c.cpu.external := by
  obtain ⟨z,done,mt⟩ := h.release
  intro q hq
  rcases hq with high | tf
  · exact h.stack q ⟨Nat.le_trans (by decide) high.1,Nat.lt_of_lt_of_le high.2 (by decide)⟩
  · refine (mt.mem q (.inl ((procTF_inside p).2.2 q tf.1 tf.2))).trans (done.frame stack q ?_)
    unfold Window at tf
    rw [procTF_nat] at tf
    have := stack.lo
    unfold releaseFixed FsRecovery.Close.OutsideTable Window
    by_cases eq : p.val = i.val <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem releaseFamily (h : AtCleanup w e p i base 0x201e09 b c) (f : Family b.cpu.external) :
    Family c.cpu.external := by
  obtain ⟨z,done,mt⟩ := h.release
  apply f.frame (h.guards.mono fun _ hp => .inr hp)
  intro q hq
  have inside := SlotModel.LoaderBoundary.nextPid.2.2 q hq.1 hq.2
  refine (mt.mem q (Workspace.input inside)).trans (done.frame stack q ?_)
  have := stack.lo
  unfold Window at hq
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

def exitCost (b : PlatformState) (i : Fin 16) :=
  releaseCost (view b) i base + inactiveCost b.cpu.external i

structure InactiveExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b : PlatformState) (p i : Fin 16) (l : Nat) (d : PlatformState) : Prop where
  path : Span e sig (CleanupStep w e sig) k b l d
  length : k + exitCost b i ≤ l
  selected : Trap.Selected w e p d
  current : ramReadU32 d.cpu.external lm.currentSlotAddr = p.val.toUInt32
  caches : Trap.Caches b d
  data : DataKept b d
  pc : d.cpu.RIP = 0x200ff7
  sp : d.cpu.GPR[4] = base
  regs : ExitRegs i 9 d.cpu.GPR
  r12 : d.cpu.GPR[12] = b.cpu.GPR[12]
  r13 : d.cpu.GPR[13] = b.cpu.GPR[13]
  saved : ExitSaved b.cpu.GPR base 0x201e09 d.cpu.external
  caller : Frame (CallerBytes p) b.cpu.external d.cpu.external
  victim : Victim p i d.cpu.external
  order : Family b.cpu.external → Family d.cpu.external
  values : ∀ t v u, userMappedByte d.cpu.external v u t ↔
    t ≠ i ∧ userMappedByte b.cpu.external v u t
  splitAt : ∃ j c, Span e sig (CleanupStep w e sig) k b j c ∧
    AtCleanup w e p i base 0x201e09 b c ∧ AtOrphans w e sig j c p i l d

theorem beforeScan (h : AtCleanup w e p i base 0x201e09 b c)
    (entry : Trap.Selected w e p b) (signal : b.cpu.GPR[6] = 9)
    (cur : ramReadU32 b.cpu.external lm.currentSlotAddr = p.val.toUInt32)
    (path : Span e sig (CleanupStep w e sig) k b j c)
    (len : k + releaseCost (view b) i base ≤ j)
    (out : AtOrphans w e sig j c p i l d) : InactiveExit w e sig k b p i l d := by
  have st : exitStatus (view b) = 9 := by
    change b.cpu.GPR[6].setWidth 32 = 9
    rw [signal]
    rfl
  have cost : inactiveCost c.cpu.external i = inactiveCost b.cpu.external i := by
    unfold inactiveCost ownerCost ownsFp
    rw [h.owner]
  have current : ramReadU32 d.cpu.external lm.currentSlotAddr = p.val.toUInt32 := by
    apply UInt32.toBitVec_inj.mp
    rw [← SysTransition.current_load,out.slot,SysTransition.current_load,h.current cur]
  obtain ⟨bx,idx,status,r12,r13⟩ := out.clean.registers h.regs.proc h.regs.idx
  have regs : ExitRegs i (exitStatus (view b)) d.cpu.GPR :=
    ⟨bx,status.trans h.regs.statusWord,idx⟩
  rw [st] at regs
  refine ⟨path.trans out.path,?_,out.selected,current,h.caches.trans out.clean.effect.caches,
    h.data.trans out.clean.effect.data,out.clean.pc,out.clean.sp,regs,r12.trans h.r12,r13.trans h.r13,
    out.clean.saved stack h.saved,(releaseCaller h).trans (callerFrame out.clean),out.victim,
    fun f => cleanupFamily out.clean (releaseFamily h f),?_,j,c,path,h,out⟩
  · have last := out.length
    rw [cost] at last
    unfold exitCost
    omega
  · intro t v u
    exact (out.clean.values stack h.selected.image out.path t v u).trans
      (and_congr_right fun _ => (entry.image.focus t).value_frame (h.reads stack path t))

end Kernel.Proofs.Direct.SlotModel.Kill
