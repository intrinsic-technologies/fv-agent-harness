import Kernel.Proofs.ProcessOutOpenBytesGuard
import Kernel.Proofs.ProcessOutOpenRollback
import Kernel.Proofs.ProcessFilePoolOpenReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback.ForPool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes (Journal guardStore Data dataOther)
open NetRun.DenialVisit (LeafCert)
open Registry.PC.Avoid (OtherCert markOther)
open Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Direct.FsRecovery.Inode (links_ea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y : View} {i : Nat}

theorem area (q : Addr) (h : NetRun.DenialVisit.Widen Journal q) : ¬ SysOpen.Area q := by
  rcases h with (old | mem) | other
  · exact ProcessOutside.OpenVisit.Pool.area q (.inl (.inl old))
  · have := mem.bounds
    unfold SysOpen.Area Window
    omega
  exact SysOpen.release_area q (.inr other)

theorem test (pc : x.pc = 0x203ece) :
    LeafCert Journal 2 x
      (Route.Same x (if x.regs[13].setWidth 32 = 0 then 0x203efe else 0x203ed3)) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip203ece rfl unchanged rfl) with [Direct.PrepMap.test32X]
  refine AvoidCert.jcc (markOther _ _ ip203ed1 rfl unchanged rfl)
    0x203efe 0x203ed3 (by decide) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  exact .done ⟨Direct.FsRecovery.Inode.branch32 _ _ _ _,rfl,rfl⟩

theorem call (hi : i < 256) (pc : x.pc = 0x203ed3) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    LeafCert Journal 4 x (Called x i) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip203ed3 rfl unchanged rfl) with [base,links_ea]
  · exact (FsRecovery.Inode.inode hi).sub 28 4 (by decide)
  · have bounds := inodeAddr_bounds hi
    have addr : (inodeAddr i + 28#64).toNat = (inodeAddr i).toNat + 28 :=
      fieldAddr_toNat hi (c := 28) (by decide)
    refine guardStore (a := inodeAddr i + 28#64)
      (Paths.inodeWrite (off := 28) hi (by decide))
      (by omega) ?_
    rintro q win ⟨j,hj,hq⟩
    by_cases eq : j = i
    · subst j
      unfold Data Window at hq
      unfold Window at win
      omega
    exact (dataOther hj hi eq hq).2.1 (by unfold Window at win ⊢; omega)
  jstep (markOther _ _ ip203edf rfl unchanged rfl) with [Direct.PrepCert.Form.move32X]
  jstep (markOther _ _ ip203ee2 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ ip203ee5 rfl unchanged rfl) 0x2032e0 0x203eea
    (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    slot_guard [sp]
  · direct_normalize
    simp only [sp]
    exact SysOpen.avoidStack area _ (by decide) (by decide) _
  direct_normalize
  apply AvoidCert.done
  simp only [sp]
  exact ⟨rfl,by simp,by simp,by simp,by simpa using ino,rfl⟩

theorem prepare (hi : i < 256) (pc : x.pc = 0x203ece) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (made : x.regs[13].setWidth 32 ≠ 0) : LeafCert Journal 6 x (Called x i) := by
  refine (test pc).bind (k := 4) ?_
  rintro a ⟨ip,regs,ram⟩
  rw [ite_eq_right made] at ip
  apply (ForPool.call hi ip (by rw [regs,sp]) (by rw [regs,base]) (by rw [regs,ino])).weaken
  intro b h
  exact ⟨h.pc,h.sp,by rw [h.bp,regs],by rw [h.bx,regs],h.arg,by rw [h.ram,ram]⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback.ForPool
