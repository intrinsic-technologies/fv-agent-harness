import Kernel.Proofs.ProcRecoveryValidateFinish
import Kernel.Proofs.FamilyExecPreHandoff

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret src info entry : Addr} {x y z u : View} {n : BitVec 16} {a : Scan.Acc}

theorem restoreSuccessGen (h : Caller s ret src info x)
    (start : Ready s src info x y)
    (f : Frame (Scan.outside s) y.ram z.ram)
    (c : Scan.Complete s src info y.regs[0] n a z)
    (out : Scan.Written s info y.regs[0] a.high n z u) :
    Cert 9 u (Success s ret src info x) := by
  have := h.low
  have := h.high
  have := h.afterSp
  have off : (s+104).toNat = s.toNat+104 := addr_sum s 104 (by omega)
  have write : Frame (fun p => ¬ Window info.toNat 20 p) z.ram u.ram := by
    rw [out.mem]
    exact Scan.publish_frame (Scan.destination h)
  have stack : Frame (Window (s+104).toNat 56) y.ram u.ram := by
    refine (f.mono ?_).trans (write.mono ?_)
    · intro p a
      unfold Window at a
      unfold Scan.outside Window
      omega
    · intro p a b
      unfold Window at a b
      omega
  have words := (h.restore start.frame).frame h.saved stack
  have fr : Frame (keep s info) x.ram u.ram := by
    refine ((h.frame start.frame).mono fun _ (a : keep s info _) => a.1).trans
      ((f.mono ?_).trans (write.mono fun _ a => a.2))
    intro p a
    unfold keep outside Window at a
    unfold Scan.outside Window
    omega
  refine (leave h out.pc out.sp words).weaken fun t q => ?_
  exact ⟨q.pc,q.sp,q.bx,q.bp,q.r12,q.r13,q.r14,q.r15,
    q.ax.trans out.code,by rw [q.mem]; exact out.valid h c,by rw [q.mem]; exact fr⟩

theorem finishFrom (h : Caller s ret src info x) (start : Ready s src info x y)
    (f : Frame (Scan.outside s) y.ram z.ram) (c : Scan.Complete s src info y.regs[0] n a z) :
    Cert (18 + 9) z (Success s ret src info x) :=
  (Scan.finish h c).bind (m := 9) fun _ out => restoreSuccessGen h start f c out

theorem Success.exec {x y : View} (post : Success s ret 0x123fec0 0x123fea8 x y) :
    SlotModel.ProcessRun.ExecPre.ExecValidated y.ram :=
  post.valid

end Kernel.Proofs.Direct.ProcRecovery.Validate
