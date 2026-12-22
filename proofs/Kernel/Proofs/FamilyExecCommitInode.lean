import Kernel.Proofs.FamilyExecCommitLoadVisit
import Kernel.Proofs.RoleLoaderExecInodeTruncation
import Kernel.Proofs.RoleLoaderExecInodeStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.Selected (InodeLoadPost inodeLoadCostAfterValidation)
open Kernel.Proofs.Direct.SlotModel.SysTransition (costCarry)
open Assembly.Slice (StrongTick SlotTame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs} {x y z : View}

def ExecElfTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => SlotTame i w e sig k c d o ∧
  BootPair.ModelReplay w e sig k c ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i

theorem ExecElfTick.strong (h : ExecElfTick i w e sig k c d o) (base : PlatformState) :
    StrongTick w e sig base k c d o :=
  SlotTame.strong h.1 h.2.1 h.2.2 base

structure ExecElfReturn (i : Fin 16) (x z : View) : Prop extends ExecLoadFrame i x z where
  pc : z.pc = 0x2016fd
  sp : z.regs[4] = 0x123fe50
  status : z.regs[0] = 0 ∨ z.regs[0] = Direct.ProcRecovery.Load.enoexec

omit [Kernel.Proofs.NetworkConfig] in
theorem execElfWords (h : ExecLoadFrame i x y)
    (fr : Frame (Direct.ProcRecovery.Load.outside i 0x123fe40) y.ram z.ram)
    {u : View} (mt : Matches z u) :
    Direct.UserCopy.Words 0x123fe68 0x201c36 x u.ram := by
  refine h.words.frame Direct.RoleLoader.exec_stack.saved ((fr.mono ?_).trans (mt.mem.mono ?_))
  · intro p hp
    have := (BootPT.slot_bounds i).1
    have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
    change Window 0x123fe68 56 p at hp
    unfold Window at hp
    unfold Direct.ProcRecovery.Load.outside Direct.ProcRecovery.Load.entries
      Direct.ProcRecovery.Load.data Window
    rw [Direct.UserMap.count_nat]
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp
    apply SlotModel.Workspace.input
    right; left
    change Window 0x123fe68 56 p at hp
    unfold Window at hp
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLoadFrame.returned (h : ExecLoadFrame i x y)
    (post : InodeLoadPost i 0x123fea8 y z) {u : View} (mt : Matches z u) :
    ExecElfReturn i x u := by
  rcases post with ok | short
  · exact ⟨⟨h.start,by rw [mt.regs,ok.bp,h.bp],by rw [mt.regs,ok.bx,h.bx],
      by rw [mt.regs,ok.r14,h.r14],by rw [mt.regs,ok.r15,h.r15],
      execElfWords h ok.frame mt⟩,mt.pc.trans ok.pc,by rw [mt.regs]; exact ok.sp,
      .inl (by rw [mt.regs,ok.result])⟩
  · exact ⟨⟨h.start,by rw [mt.regs,short.bp,h.bp],by rw [mt.regs,short.bx,h.bx],
      by rw [mt.regs,short.r14,h.r14],by rw [mt.regs,short.r15,h.r15],
      execElfWords h short.frame mt⟩,mt.pc.trans short.pc,by rw [mt.regs]; exact short.sp,
      .inr (by rw [mt.regs,short.result])⟩

structure ExecInodeReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n l : Nat) (f : PlatformState) : Prop where
  route : ∃ t d, ExecLoadVisit w e sig b k i j a n t d ∧
    Span e sig (ExecElfTick i w e sig) t d l f ∧
    t + inodeLoadCostAfterValidation i (view d) n 0x123fec0 0x123fea8 ≤ l ∧
    HighCert.KernelResult (fun _ => False) w e d (InodeLoadPost i 0x123fea8 (view d)) f
  available : restricted w f.cpu.external
  root : f.cpu.CR3 = c6iMetalLayout.slotPml4 i

theorem ExecInodeReturn.actual (r : ExecInodeReturn w e sig b k i j a n l f) :
    ∃ q c, ExecImageVisit w e sig b k i j a n q c ∧ ExecElfReturn i (view c) (view f) := by
  obtain ⟨_,_,v,_,_,_,_,_,_,_,post,mt,_⟩ := r.route
  obtain ⟨q,c,img,_,start⟩ := v.route
  exact ⟨q,c,img,start.returned post mt.direct⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
