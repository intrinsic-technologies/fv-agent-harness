import Kernel.Proofs.NicAdminGetcwdTail
import Kernel.Proofs.NicAdminGetcwdRootAt
import Kernel.Proofs.SysTransitionReadParkReturn
import Kernel.Proofs.NicAdminGetcwdRootCopy

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem srcNat (np : Addr) (h : np.toNat ≤ 0xff) :
    (np + 0x629300 : Addr).toNat = np.toNat + 0x629300 := by
  rw [BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

theorem lenNat (np : Addr) (h : np.toNat ≤ 0xff) : (0x100 - np : Addr).toNat = 0x100 - np.toNat := by
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def,BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]

theorem srcByte (np : Addr) (h : np.toNat ≤ 0xff) (k : Nat) (hk : k < 0x100 - np.toNat) :
    ((np + 0x629300 : Addr) + bump k).toNat = np.toNat + 0x629300 + k := by
  rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by rw [srcNat np h]; omega),srcNat np h]

structure GetcwdCopyAt (rs : Direct.ProcessRun.Regs) (np : Addr) (y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = 0x123fea8
  len : y.regs[1] = 0x100 - np
  src : y.regs[2] = np + 0x629300
  count : y.regs[13] = 0x100 - np
  user : y.regs[6] = rs[6]
  proc : y.regs[7] = rs[7]
  fetch : memLoad y.ram 0x123fea8 64 = 0x204ff2
  saves : GetcwdSaves rs y.ram
  bound : np.toNat ≤ 0xff

theorem copyRequestAt {rs : Direct.ProcessRun.Regs} {np : Addr} {x : View} {i : Fin 16}
    (h : GetcwdCopyAt rs np x) (proc : rs[7] = Transport.proc KernelLinkMap.pinned i)
    (data : Direct.UserMap.LayoutWords x.ram) :
    UserCopy.Bulk.Request x.ram true i rs[6] (0x100 - np) 0x123fe60 0x204ff2 x := by
  refine ⟨⟨?_,?_,?_,?_,by decide⟩,h.proc.trans proc,?_,h.len,data,Frame.refl _,by decide,by decide⟩
  · rw [h.pc]
    rfl
  · rw [h.sp]
    rfl
  · refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    unfold Workspace
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · exact h.fetch
  · simp [Direct.UserCopy.Bulk.user,h.user]

theorem copyLowAt {np : Addr} {x : View} {i : Fin 16} (bound : np.toNat ≤ 0xff)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    UserCopy.Bulk.Low i (np + 0x629300) (0x100 - np) 0x123fe60 x.ram := by
  have sn := srcNat np bound
  have ln := lenNat np bound
  refine UserCopy.Bulk.Low.ofPresent tree backed ⟨by rw [sn,ln]; omega,by rw [sn]; omega,
    fun p lo hi => ?_⟩ (by rw [sn,ln]; omega) ?_ present
  · rw [sn] at lo
    rw [sn,ln] at hi
    unfold Workspace
    left
    omega
  · unfold Separate
    rw [sn,ln,show ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 from rfl]
    omega

theorem copiedAt {rs : Direct.ProcessRun.Regs} {np : Addr} {x y : View} {i : Fin 16} {va : Addr}
    (h : GetcwdCopyAt rs np x)
    (r : Direct.UserCopy.Bulk.Result true i va (np + 0x629300) (0x100 - np) 0x123fe60 0x204ff2 x y) :
    GetcwdCopied rs (0x100 - np) y.regs[0] y := by
  have k (a : Addr) (lo : 0x123feb0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :=
    copyKept r.frame a lo hi
  refine ⟨r.pc,?_,rfl,r.r13.trans h.count,?_⟩
  · rw [r.sp]
    rfl
  · exact ⟨(k _ (by decide) (by decide)).trans h.saves.bx,
      (k _ (by decide) (by decide)).trans h.saves.r12,
      (k _ (by decide) (by decide)).trans h.saves.r13,(k _ (by decide) (by decide)).trans h.saves.r14,
      (k _ (by decide) (by decide)).trans h.saves.r15,(k _ (by decide) (by decide)).trans h.saves.bp,
      (k _ (by decide) (by decide)).trans h.saves.ret⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
