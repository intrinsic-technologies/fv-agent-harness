import Kernel.Proofs.VisitTxFilterWord

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev total (f : ByteArray) := (loadBe16 f 16).toNat
abbrev tcpSize (f : ByteArray) := total f - 20

variable {w : InitialWorld} {x : View} {f : ByteArray}

theorem shortIpPc (t : UInt16) :
    (if condHolds 2 (cmpSpec t.toBitVec 40) then (0x2066ea : Addr) else 0x2065eb) =
      if 40 ≤ t.toNat then 0x2065eb else 0x2066ea := by
  simp only [Direct.PrepParams.cmp_jb,UInt16.toNat_toBitVec,decide_eq_true_eq]
  change (if t.toNat < 40 then (0x2066ea : Addr) else 0x2065eb) = _
  split <;> split <;> first | rfl | omega

theorem minTotal (ip : x.pc = 0x2065d7) (arg : Arguments f x) :
    Run w 5 x (fun y =>
      y.pc = (if 40 ≤ total f then 0x2065eb else 0x2066ea) ∧
      y.regs[0] = 0 ∧ y.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64 ∧
      KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine readWord arg.packet ip2065d7 (bytes := [0x66,0xc1,0xc1,8]) ip2065db
    (by decide) (by decide) rfl ip 16 (by omega) ?_ fun _ => ?_
  · change x.regs[6] + 16 = buf + 16
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip2065df rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2065e1 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc32 ip2065e5 0x2066ea 0x2065eb (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,?_,rfl⟩)
  · direct_regs [Direct.Form.xor32,Direct.FsRun.FamilyFiles.cmp16Imm,
      StatusFlags.ofRFLAGS_store,BitVec.setWidth_setWidth_of_le]
    exact shortIpPc _
  · direct_regs [Direct.Form.xor32,Direct.FsRun.FamilyFiles.cmp16Imm]
  · direct_regs [Direct.Form.xor32,Direct.FsRun.FamilyFiles.cmp16Imm]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.xor32,Direct.FsRun.FamilyFiles.cmp16Imm,Ne.symm ne.1,Ne.symm ne.2]

theorem plus14 (t : UInt16) :
    ((((t.toBitVec.setWidth 64) + 14).setWidth 32).setWidth 64).toNat = 14 + t.toNat := by
  have := t.toNat_lt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.reduceToNat,UInt16.toNat_toBitVec]
  omega

theorem exactTotal (ip : x.pc = 0x2065eb)
    (cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64)
    (dx : x.regs[2].toNat = f.size) :
    Run w 4 x (fun y =>
      y.pc = (if 14 + total f = f.size then 0x2065fb else 0x2066ea) ∧
      KeepsRegs [8] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2065eb rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2065ee rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2065f2 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc32 ip2065f5 0x2066ea 0x2065fb (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,rfl⟩)
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.lea32X,leaSpec,
      Direct.Form.cmp64,cx,StatusFlags.ofRFLAGS_store,BitVec.setWidth_setWidth_of_le]
    refine (jnePc (((((loadBe16 f 16).toBitVec.setWidth 64) + 14).setWidth 32).setWidth 64)
      x.regs[2] 0x2066ea 0x2065fb).trans ?_
    refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
    rw [← BitVec.toNat_inj,dx,plus14,total]
  · intro j hj ne
    by_cases j1 : j = 1
    · subst j
      direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.lea32X,Direct.Form.cmp64,
        cx,BitVec.setWidth_setWidth_of_le]
    simp at ne
    direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.lea32X,Direct.Form.cmp64,
      Ne.symm ne,Ne.symm j1]

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
