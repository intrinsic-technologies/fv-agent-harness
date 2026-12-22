import Kernel.Proofs.VisitTxFilterHeader

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.IngressFilter (Word shl_value)

abbrev wire (f : ByteArray) (i : Nat) := (loadBe16 f i).toUInt32.toBitVec

def seed (f : ByteArray) : UInt32 :=
  (loadBe16 f 26).toUInt32 + (loadBe16 f 28).toUInt32 +
    (loadBe16 f 30).toUInt32 + (loadBe16 f 32).toUInt32 + 6 + (tcpSize f).toUInt32

theorem wireBytes (f : ByteArray) (i : Nat) :
    ((octet f i).setWidth 32 <<< 8) ||| (octet f (i+1)).setWidth 32 = wire f i := by
  change _ = (((octet f i).setWidth 16 <<< 8) ||| (octet f (i+1)).setWidth 16).setWidth 32
  generalize octet f i = a
  generalize octet f (i+1) = b
  bv_kernel

theorem protocolLength (t : UInt16) (min : 40 ≤ t.toNat) :
    t.toBitVec.setWidth 32 + 0xfffffff2#32 = 6#32 + BitVec.ofNat 32 (t.toNat-20) := by
  have wid : t.toBitVec.setWidth 32 = BitVec.ofNat 32 ((t.toNat - 20) + 20) := by
    rw [Nat.sub_add_cancel (by omega : 20 ≤ t.toNat)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,UInt16.toNat_toBitVec,BitVec.toNat_ofNat]
  rw [wid,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 32 (t.toNat-20))]
  rfl

theorem seedEq (f : ByteArray) (min : 40 ≤ total f) :
    (loadBe16 f 16).toBitVec.setWidth 32 + wire f 26 + wire f 30 + wire f 28 + wire f 32 +
      0xfffffff2#32 = (seed f).toBitVec := by
  calc
    _ = wire f 26 + wire f 28 + wire f 30 + wire f 32 +
        ((loadBe16 f 16).toBitVec.setWidth 32 + 0xfffffff2#32) := by ac_rfl
    _ = _ := by
      rw [protocolLength _ min,← BitVec.add_assoc]
      rfl

variable {w : InitialWorld} {x : View} {f : ByteArray}

theorem pseudoSource (data : Packet x.ram f) (lo : 54 ≤ f.size) (si : x.regs[6] = buf)
    (ip : x.pc = 0x2066fb) (live : Live f x) :
    Run w 4 x (fun y => y.pc = 0x206709 ∧ y.regs[2].setWidth 32 = wire f 26 ∧
      y.regs[7] = (loadBe16 f 28).toBitVec.setWidth 64 ∧
      KeepsRegs [2,7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2066fb rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066fe rfl trivial (fun _ => trivial) fun _ => ?_
  refine readWord data ip206701 (bytes := [0x66,0xc1,0xc7,8]) ip206705
    (by decide) (by decide) rfl rfl 28 (by omega) ?_ fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩
  · direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,si,bump]
  · rw [← wireBytes]
    direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,shl_value,live.dx,live.r9,
      BitVec.setWidth_setWidth_of_le]
  · direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,Ne.symm ne.1,Ne.symm ne.2]

theorem delayedRotate (data : Packet x.ram f) (lo : 54 ≤ f.size) (ip : x.pc = 0x206718)
    (raw : x.regs[9] = (memLoad x.ram (buf+bump 32) 16).setWidth 64) :
    Run w 2 x (fun y => y.pc = 0x206721 ∧ y.regs[9].setWidth 32 = wire f 32 ∧
      KeepsRegs [9] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206718 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20671d rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [Direct.EgressRun.rol16X,Direct.EgressRun.wordOp,Direct.ProcRecovery.movzx16X,
      Direct.EgressRun.low_word,rolSpec,raw,BitVec.setWidth_setWidth_of_le]
    rw [data.word (i := 32) (by omega)]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.EgressRun.rol16X,Direct.EgressRun.wordOp,Direct.ProcRecovery.movzx16X,
      Ne.symm ne]

theorem pseudoDest (data : Packet x.ram f) (lo : 54 ≤ f.size) (si : x.regs[6] = buf)
    (ip : x.pc = 0x206709) (di : x.regs[7] = (loadBe16 f 28).toBitVec.setWidth 64)
    (r8 : x.regs[8] = (octet f 30).setWidth 64) (r10 : x.regs[10] = (octet f 31).setWidth 64) :
    Run w 4 x (fun y => y.pc = 0x206718 ∧ y.regs[7].setWidth 32 = wire f 28 ∧
      y.regs[8].setWidth 32 = wire f 30 ∧
      y.regs[9] = (memLoad y.ram (buf+bump 32) 16).setWidth 64 ∧
      KeepsRegs [7,8,9] x.regs y.regs ∧ y.ram = x.ram) := by
  refine step16 data ip206709 (by decide) ip 32 (by omega) ?_ ?_
  · change x.regs[6] + 32 = buf + 32
    rw [si]
  refine .low ⟨by decide,by decide,rfl⟩ ip20670e rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206711 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206715 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,
      Direct.PrepPci.or32X,di,BitVec.setWidth_setWidth_of_le,wire]
  · rw [← wireBytes]
    direct_regs [Direct.ProcRecovery.movzx16,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,
      Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,r8,r10,shl_value,
      BitVec.setWidth_setWidth_of_le]
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,
      Direct.PrepPci.or32X]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.ProcRecovery.movzx16,Direct.Form.shl32X,Direct.Form.ShiftKind.fixed,
      Direct.PrepPci.or32X,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

theorem addSeed (ip : x.pc = 0x206721) (min : 40 ≤ total f)
    (cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64)
    (dx : x.regs[2].setWidth 32 = wire f 26) (di : x.regs[7].setWidth 32 = wire f 28)
    (r8 : x.regs[8].setWidth 32 = wire f 30) (r9 : x.regs[9].setWidth 32 = wire f 32) :
    Run w 5 x (fun y => y.pc = 0x20672e ∧ y.regs[1].setWidth 32 = (seed f).toBitVec ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206721 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206723 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206726 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206728 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20672b rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [Direct.PrepMap.add32,Direct.PrepMap.add32X,Direct.PrepMap.add32Imm8,
      cx,dx,r8,di,r9,BitVec.setWidth_setWidth_of_le]
    exact seedEq f min
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepMap.add32,Direct.PrepMap.add32X,Direct.PrepMap.add32Imm8,Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
