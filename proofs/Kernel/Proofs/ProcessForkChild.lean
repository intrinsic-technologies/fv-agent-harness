import Kernel.Proofs.ProcessForkAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.ProcessRun (answer_peer answered copyRam image_pid)
open SlotModel.ProcessRun.Family (ForkPoint StageReply matchedRoles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {p c : Fin 16} {rs : Regs}
    {u z : View} {d : PlatformState}

theorem forkChildResult (point : ForkPoint w e z d) (post : StageReply rs p c u z) :
    field d c lm.procStateOff = 1 ∧ 0 < d.cpu.GPR[0].toInt ∧
      (field d c lm.procPidOff).toNat = d.cpu.GPR[0].toNat ∧
      d.cpu.GPR[0] = (memLoad u.ram 0x20d1f4 32).setWidth 64 := by
  obtain ⟨y,v,a,r,bp,ram,img,stage,_⟩ := post
  have same (k : Nat) (lo : 688 ≤ k) (hi : k ≤ 712) :
      (field d c k).toBitVec = memLoad (answered p z) (fieldAddr c k) 32 := by
    refine (role_read (matchedRoles point.same.direct) c lo hi).trans
      ((answer_peer p c stage.diff z).load ?_).symm
    unfold Inside Window
    rw [field_nat c (by omega)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  have pid := (same 692 (by decide) (by decide)).trans
    ((stage.identity 692 (by decide) (by decide)).trans stage.child.prepared.id)
  have ax : d.cpu.GPR[0] = (memLoad v.ram 0x20d1f4 32).setWidth 64 :=
    (congrArg (·[0]) point.same.direct.regs).trans stage.done.ax
  have count : memLoad v.ram 0x20d1f4 32 = memLoad u.ram 0x20d1f4 32 := by
    rw [image_pid img,ram,copyRam,read_past _ _ _ _ _ (by decide)]
  have sameNat : d.cpu.GPR[0].toNat = (memLoad v.ram 0x20d1f4 32).toNat := by
    refine (congrArg BitVec.toNat ax).trans ?_
    exact BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)
  refine ⟨UInt32.toBitVec_inj.mp ((same 688 (by decide) (by decide)).trans stage.ready),
    ?_,?_,ax.trans (congrArg (BitVec.setWidth 64) count)⟩
  · have nz := stage.child.prepared.nonzero
    have pos : 0 < (memLoad v.ram 0x20d1f4 32).toNat := by
      apply Nat.pos_of_ne_zero
      intro eq
      exact nz (BitVec.eq_of_toNat_eq eq)
    have bound := (memLoad v.ram 0x20d1f4 32).isLt
    rw [BitVec.toInt_eq_toNat_cond,sameNat,show (64 : Int).toNat = 64 by rfl]
    split <;> omega
  · change (field d c 692).toBitVec.toNat = _
    rw [pid,sameNat]

end Kernel.Proofs.Direct.ProcessFiles
