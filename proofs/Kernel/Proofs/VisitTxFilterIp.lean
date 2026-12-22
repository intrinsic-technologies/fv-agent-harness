import Kernel.Proofs.VisitTxFilterFragment
import Kernel.Proofs.VisitTxFilterWord
import Kernel.Proofs.EgressRunTemplate

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.IngressFilter (cfgPtr)

def high (f : ByteArray) (i : Nat) : BitVec 32 :=
  ((octet f (i+1)).setWidth 32 <<< 16) ||| ((octet f i).setWidth 32 <<< 24)

theorem wireIp (f : ByteArray) (i : Nat) :
    (octet f (i+3)).setWidth 32 ||| (((octet f (i+2)).setWidth 32 <<< 8) ||| high f i) =
      (loadBe32 f i).toBitVec := by
  simp only [high,octet,loadBe32,UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32,UInt32.toBitVec_ofNat]
  bv_kernel

variable {w : InitialWorld} {x : View} {f : ByteArray} {cfg : FilterConfig}

theorem sourceHigh (ip : x.pc = 0x20661c) (arg : Arguments f x) :
    Run w 7 x (fun y =>
      y.pc = 0x206634 ∧ y.regs[2] = (octet f 26).setWidth 64 ∧
      y.regs[9] = (octet f 27).setWidth 64 ∧ y.regs[8].setWidth 32 = high f 26 ∧
      KeepsRegs [0,2,8,9] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine step8 arg.packet ip20661c (by decide) ip 26 (by omega) ?_ ?_
  · change x.regs[6] + 26 = buf + 26
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip206620 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206622 rfl trivial (fun _ => trivial) fun _ => ?_
  refine step8 arg.packet ip206625 (by decide) rfl 27 (by omega) ?_ ?_
  · direct_regs [Direct.PrepPci.shl32,arg.si,bump]
  refine .low ⟨by decide,by decide,rfl⟩ ip20662a rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20662d rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206631 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,octet]
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,octet]
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,
      Direct.IngressFilter.shl_value,BitVec.setWidth_setWidth_of_le,high,octet]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,
      Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

theorem sourceLow (ip : x.pc = 0x206634) (arg : Arguments f x)
    (hi : x.regs[8].setWidth 32 = high f 26) :
    Run w 5 x (fun y =>
      y.pc = 0x206646 ∧ y.regs[8].setWidth 32 = (loadBe32 f 26).toBitVec ∧
      KeepsRegs [0,8] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine step8 arg.packet ip206634 (by decide) ip 28 (by omega) ?_ ?_
  · change x.regs[6] + 28 = buf + 28
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip206638 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20663b rfl trivial (fun _ => trivial) fun _ => ?_
  refine step8 arg.packet ip20663e (by decide) rfl 29 (by omega) ?_ ?_
  · direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,arg.si,bump]
  refine .low ⟨by decide,by decide,rfl⟩ ip206643 rfl trivial (fun _ => trivial) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · rw [← wireIp]
    direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,hi,octet,
      Direct.IngressFilter.shl_value,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,Ne.symm ne.1,Ne.symm ne.2]

theorem sourceCompare (ip : x.pc = 0x206646) (di : x.regs[7] = cfgPtr)
    (settings : Settings x.ram cfg) (value : x.regs[8].setWidth 32 = (loadBe32 f 26).toBitVec) :
    Run w 2 x (fun y =>
      y.pc = (if loadBe32 f 26 = cfg.localIpBe then 0x206650 else 0x2066e8) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  have area : Inside Inputs cfgPtr 22 := by unfold cfgPtr; direct_bounds
  refine .low ⟨by decide,by decide,rfl⟩ ip206646 rfl ?_ (fun _ => trivial) fun _ => ?_
  · change Inside Inputs (x.regs[7]+bump 12) 4
    rw [di]
    exact area.sub 12 4 (by decide)
  refine jcc32 ip20664a 0x2066e8 0x206650 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec (x.regs[8].setWidth 32) (memLoad x.ram (x.regs[7] + bump 12) 32)).store x.flags))
      then _ else _) = _
  simp only [StatusFlags.ofRFLAGS_store,di,settings.host,value,jnePc,UInt32.toBitVec_inj]

theorem destHigh (ip : x.pc = 0x206650) (arg : Arguments f x) :
    Run w 7 x (fun y =>
      y.pc = 0x20666a ∧ y.regs[8] = (octet f 30).setWidth 64 ∧
      y.regs[10] = (octet f 31).setWidth 64 ∧ y.regs[11].setWidth 32 = high f 30 ∧
      KeepsRegs [0,8,10,11] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine step8 arg.packet ip206650 (by decide) ip 30 (by omega) ?_ ?_
  · change x.regs[6] + 30 = buf + 30
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip206655 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206658 rfl trivial (fun _ => trivial) fun _ => ?_
  refine step8 arg.packet ip20665b (by decide) rfl 31 (by omega) ?_ ?_
  · direct_regs [Direct.PrepPci.shl32,Direct.PrepCert.Form.move32X,arg.si,bump]
  refine .low ⟨by decide,by decide,rfl⟩ ip206660 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206663 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206667 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,octet]
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,octet]
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,
      Direct.IngressFilter.shl_value,BitVec.setWidth_setWidth_of_le,high,octet]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepCert.Form.move32X,Direct.PrepPci.shl32,Direct.Form.shl32X,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepPci.or32X,
      Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

theorem destLow (ip : x.pc = 0x20666a) (arg : Arguments f x)
    (hi : x.regs[11].setWidth 32 = high f 30) :
    Run w 5 x (fun y =>
      y.pc = 0x20667c ∧ y.regs[11].setWidth 32 = (loadBe32 f 30).toBitVec ∧
      KeepsRegs [0,11] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine step8 arg.packet ip20666a (by decide) ip 32 (by omega) ?_ ?_
  · change x.regs[6] + 32 = buf + 32
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip20666e rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206671 rfl trivial (fun _ => trivial) fun _ => ?_
  refine step8 arg.packet ip206674 (by decide) rfl 33 (by omega) ?_ ?_
  · direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,arg.si,bump]
  refine .low ⟨by decide,by decide,rfl⟩ ip206679 rfl trivial (fun _ => trivial) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · rw [← wireIp]
    direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,hi,octet,
      Direct.IngressFilter.shl_value,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepPci.shl32,Direct.PrepPci.or32X,Ne.symm ne.1,Ne.symm ne.2]

theorem destCompare (ip : x.pc = 0x20667e) (di : x.regs[7] = cfgPtr)
    (settings : Settings x.ram cfg) (value : x.regs[11].setWidth 32 = (loadBe32 f 30).toBitVec) :
    Run w 2 x (fun y =>
      y.pc = (if loadBe32 f 30 = cfg.providerIpBe then 0x206684 else 0x2066ea) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  have area : Inside Inputs cfgPtr 22 := by unfold cfgPtr; direct_bounds
  refine .low ⟨by decide,by decide,rfl⟩ ip20667e rfl ?_ (fun _ => trivial) fun _ => ?_
  · change Inside Inputs (x.regs[7]+bump 16) 4
    rw [di]
    exact area.sub 16 4 (by decide)
  refine jcc ip206682 0x2066ea 0x206684 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec (x.regs[11].setWidth 32) (memLoad x.ram (x.regs[7] + bump 16) 32)).store x.flags))
      then _ else _) = _
  simp only [StatusFlags.ofRFLAGS_store,di,settings.provider,value,jnePc,UInt32.toBitVec_inj]

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
