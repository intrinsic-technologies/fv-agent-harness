import Kernel.Proofs.FamilyFilesStatFill
import Kernel.Proofs.FamilyFilesResolveEnd
import Kernel.Proofs.FamilyPathsResolveRxCheck

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {h c : PlatformState} {rs : Direct.ProcessRun.Regs} {m : Ram} {x y z : View}
    {t n : Nat} {i : Fin 16} {proc va stride ret : Addr}

theorem StatResolved.lookup (a : StatResolved rs m y) :
    (∃ cost r, r ≠ KernelObjects.Dispatch.kBlock ∧ Framed.Proof cost y (StatReturn rs y.ram r)) ∨
    (∃ j, j < 256 ∧ Framed.Proof 17 y (StatKind rs y.ram j)) := by
  by_cases ok : y.regs[0] = 0
  · have load := statInode a ok
    rcases a.success ok with small | miss
    · refine .inr ⟨_,small,load.bind (k := 11) ?_⟩
      intro u index
      apply statFill _ small
      rw [BitVec.ofNat_toNat]
      exact index
    · rw [miss] at load
      refine .inl ⟨13,0xfffffffffffffffe,by decide,load.bind (k := 7) ?_⟩
      intro u index
      exact (statMissing index).bind (k := 5) fun _ ep => ep.finish a.saved a.ret
  · exact .inl ⟨7,_,a.nonblocking,statFailed a ok⟩

theorem StatKind.transfer (a : StatKind rs m n x) (mt : Matches x y) : StatKind rs m n y := by
  refine ⟨⟨?_,?_,?_,?_,?_,a.frame.trans (mt.mem.mono fun _ hp => hp.1)⟩,?_,?_⟩
  · rw [mt.regs,a.bx]
  · rw [mt.regs,a.bp]
  · rw [mt.regs,a.sp]
  · rw [mt.regs,a.caller]
  · rw [mt.regs,a.stride]
  · rw [mt.pc]
    exact a.pc
  · rw [mt.regs,a.ax]

structure Copy32 (proc va stride ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x205b90
  sp : x.regs[4] = 0x123fec8
  caller : x.regs[7] = proc
  dest : x.regs[6] = va
  src : x.regs[2] = 0x123fed8
  len : x.regs[1] = 32
  r15 : x.regs[15] = stride
  fetch : memLoad x.ram 0x123fec8 64 = ret

theorem Copy32.transfer (a : Copy32 proc va stride ret x) (mt : Matches x y) :
    Copy32 proc va stride ret y := by
  refine ⟨mt.pc.trans a.pc,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mt.regs,a.sp]
  · rw [mt.regs,a.caller]
  · rw [mt.regs,a.dest]
  · rw [mt.regs,a.src]
  · rw [mt.regs,a.len]
  · rw [mt.regs,a.r15]
  · exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
      fun _ => Workspace.input)).trans a.fetch

def StatCopy (rs : Direct.ProcessRun.Regs) (m : Ram) (x : View) : Prop :=
  Copy32 rs[7] rs[2] rs[15] 0x204302 x ∧ Frame statKeep m x.ram

theorem statCopyCall (a : StatSized rs m y) : Framed.Proof 6 y (StatCopy rs m) := by
  have bp := a.bp
  have sp := a.sp
  apply AvoidCert.atPc a.pc
  slot_avoid_step (stamp _ _ ip2042ea rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip2042ed rfl sameMx rfl) with [bp,sp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2042f1 rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip2042f5 rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip2042fa rfl sameMx rfl) with [bp,sp]
  refine AvoidCert.call (stamp _ _ ip2042fd rfl sameMx rfl) 0x205b90 0x204302
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp,by simpa using a.caller,by simpa using a.bx,by simp,
    by simp,by simpa using a.stride,?_⟩,?_⟩
  · exact word64_at _ _ _
  · exact statStore _ (statStore _ a.frame (by decide) (by decide)) (by decide) (by decide)

theorem StatKind.copy (a : StatKind rs m n y) (hn : n < 256) :
    ∃ cost, Framed.Proof cost y (StatCopy rs m) := by
  obtain ⟨p,path⟩ := statSize a hn
  exact ⟨p+6,path.bind (k := 6) fun _ got => statCopyCall got⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
