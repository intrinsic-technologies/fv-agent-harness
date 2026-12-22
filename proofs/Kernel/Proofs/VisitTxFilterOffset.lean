import Kernel.Proofs.VisitTxFilterHeader
import Kernel.Proofs.IngressRunLengths

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.IngressFilter (cfgPtr shr_value and_value)

abbrev offWords (f : ByteArray) := (PacketFilter.byteAt f 46 >>> 4).toNat

theorem wordsNat (a : UInt8) : (a >>> 4).toNat = a.toNat / 16 := by
  rw [UInt8.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem minOffsetPc (a : UInt8) :
    (if condHolds 2 (cmpSpec (a.toBitVec.setWidth 32) 80) then (0x2066e3 : Addr) else 0x2066d4) =
      if 5 ≤ (a >>> 4).toNat then 0x2066d4 else 0x2066e3 := by
  have := a.toNat_lt
  simp only [Direct.PrepParams.cmp_jb,decide_eq_true_eq,BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec,BitVec.reduceToNat,wordsNat]
  split <;> split <;> first | rfl | omega

theorem scaledBits (a : BitVec 8) :
    (((a.setWidth 64 >>> 2).setWidth 32) &&& 0xfffffffc#32) =
      ((a.setWidth 32 >>> 4) <<< 2) := by
  bv_kernel

theorem scaledNat (a : UInt8) :
    ((((a.toBitVec.setWidth 64 >>> 2).setWidth 32) &&& 0xfffffffc#32)).toNat =
      4 * (a >>> 4).toNat := by
  have := a.toNat_lt
  rw [scaledBits,BitVec.shiftLeft_eq_mul_twoPow,BitVec.toNat_mul,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth,UInt8.toNat_toBitVec,wordsNat]
  change ((a.toNat % 2^32 / 16) * 4) % 2^32 = _
  omega

theorem count32 (v : Addr) (lo : 40 ≤ v.toNat) (hi : v.toNat < 65536) :
    ((v-20).setWidth 32).toNat = v.toNat - 20 := by
  have le : (20 : Addr) ≤ v := BitVec.le_def.mpr (show 20 ≤ v.toNat by omega)
  rw [BitVec.toNat_setWidth,BitVec.toNat_sub_of_le le]
  exact Nat.mod_eq_of_lt (show v.toNat - 20 < 2^32 by omega)

theorem payloadNat (t : UInt16) (min : 40 ≤ t.toNat) :
    ((t.toBitVec.setWidth 64 + 0xffffffffffffffec).setWidth 32).toNat = t.toNat - 20 := by
  have wid : (t.toBitVec.setWidth 64).toNat = t.toNat := by
    rw [BitVec.toNat_setWidth,UInt16.toNat_toBitVec,Nat.mod_eq_of_lt
      (Nat.lt_trans t.toNat_lt (by decide))]
  rw [show (0xffffffffffffffec : Addr) = -20 by decide +kernel,← BitVec.sub_eq_add_neg,
    count32 _ (by rw [wid]; exact min) (by rw [wid]; exact t.toNat_lt),wid]

theorem tcpNat (a : UInt16) (min : 40 ≤ a.toNat) :
    (((a.toBitVec.setWidth 64 + 0xffffffffffffffec).setWidth 32).setWidth 64) =
      bump (a.toNat - 20) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,payloadNat a min,bump,BitVec.toNat_ofNat]

theorem offsetPc (a : UInt8) (t : UInt16) (min : 40 ≤ t.toNat) :
    (if condHolds 3 (cmpSpec ((t.toBitVec.setWidth 64 + 0xffffffffffffffec).setWidth 32)
      (((a.toBitVec.setWidth 64 >>> 2).setWidth 32) &&& 0xfffffffc#32))
      then (0x2066eb : Addr) else 0x2066e3) =
      if 4 * (a >>> 4).toNat ≤ t.toNat - 20 then 0x2066eb else 0x2066e3 := by
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [Direct.PrepParams.cmp_jae,decide_eq_true_eq,scaledNat,payloadNat t min]

variable {w : InitialWorld} {f : ByteArray} {cfg : FilterConfig} {x : View}

theorem minOffset (ip : x.pc = 0x2066cb) (arg : Arguments f x) :
    Run w 3 x (fun y =>
      y.pc = (if 5 ≤ offWords f then 0x2066d4 else 0x2066e3) ∧
      y.regs[0] = (octet f 46).setWidth 64 ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine step8 arg.packet ip2066cb (by decide) ip 46 (by omega) ?_ ?_
  · change x.regs[6] + 46 = buf + 46
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip2066cf rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip2066d2 0x2066e3 0x2066d4 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · direct_regs [StatusFlags.ofRFLAGS_store,BitVec.setWidth_setWidth_of_le]
    exact minOffsetPc _
  · direct_regs [octet]
  · intro j hj ne
    simp at ne
    direct_regs [Ne.symm ne]

theorem fitsOffset (ip : x.pc = 0x2066d4) (min : 40 ≤ total f)
    (ax : x.regs[0] = (octet f 46).setWidth 64)
    (cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64) :
    Run w 5 x (fun y =>
      y.pc = (if 4 * offWords f ≤ tcpSize f then 0x2066eb else 0x2066e3) ∧
      y.regs[11] = bump (tcpSize f) ∧ KeepsRegs [0,11] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2066d4 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066d8 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066db rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066de rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip2066e1 0x2066eb 0x2066e3 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · direct_regs [Direct.PrepMap.lea32X,leaSpec,Direct.Form.shr32,
      Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.PrepMap.and32Imm8,
      Direct.PrepMap.cmpReg32X,shr_value,and_value,ax,cx,StatusFlags.ofRFLAGS_store,
      BitVec.setWidth_setWidth_of_le]
    exact offsetPc (PacketFilter.byteAt f 46) (loadBe16 f 16) min
  · direct_regs [Direct.PrepMap.lea32X,leaSpec,Direct.Form.shr32,
      Direct.Form.ShiftKind.fixed,Direct.PrepMap.and32Imm8,Direct.PrepMap.cmpReg32X,cx]
    exact tcpNat _ min
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepMap.lea32X,Direct.Form.shr32,Direct.Form.ShiftKind.fixed,
      Direct.PrepMap.and32Imm8,Direct.PrepMap.cmpReg32X,Ne.symm ne.1,Ne.symm ne.2]

theorem portCmp (ip : x.pc = 0x2066f5) (di : x.regs[7] = cfgPtr)
    (settings : Settings x.ram cfg) (bx : x.regs[3].setWidth 16 = (loadBe16 f 36).toBitVec) :
    Run w 2 x (fun y =>
      y.pc = (if loadBe16 f 36 = cfg.providerPort then 0x2066fb else 0x2066e5) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  have area : Inside Inputs cfgPtr 22 := by unfold cfgPtr; direct_bounds
  refine .low ⟨by decide,by decide,rfl⟩ WordCompare.ip2066f5 rfl ?_ (fun _ => trivial) fun _ => ?_
  · change Inside Inputs (x.regs[7]+bump 20) 2
    rw [di]
    exact area.sub 20 2 (by decide)
  refine jcc ip2066f9 0x2066e5 0x2066fb (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec (x.regs[3].setWidth 16) (memLoad x.ram (x.regs[7] + bump 20) 16)).store x.flags))
      then _ else _) = _
  simp only [StatusFlags.ofRFLAGS_store,di,settings.port,bx,jnePc,UInt16.toBitVec_inj]

theorem portLoad (ip : x.pc = 0x2066eb) (arg : Arguments f x) :
    Run w 3 x (fun y => y.pc = 0x2066f5 ∧ y.regs[0] = 0 ∧
      y.regs[3].setWidth 16 = (loadBe16 f 36).toBitVec ∧
      KeepsRegs [0,3] x.regs y.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine readWord arg.packet ip2066eb (bytes := [0x66,0xc1,0xc3,8]) ip2066ef
    (by decide) (by decide) rfl ip 36 (by omega) ?_ fun _ => ?_
  · change x.regs[6] + 36 = buf + 36
    rw [arg.si]
  refine .low ⟨by decide,by decide,rfl⟩ ip2066f3 rfl trivial (fun _ => trivial) fun _ =>
    .done ⟨rfl,?_,?_,?_,rfl⟩
  · direct_regs [Direct.Form.xor32]
  · direct_regs [Direct.Form.xor32,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.xor32,Ne.symm ne.1,Ne.symm ne.2]

theorem portTest (ip : x.pc = 0x2066eb) (arg : Arguments f x) (settings : Settings x.ram cfg) :
    Run w 5 x (fun y =>
      y.pc = (if loadBe16 f 36 = cfg.providerPort then 0x2066fb else 0x2066e5) ∧
      y.regs[0] = 0 ∧ KeepsRegs [0,3] x.regs y.regs ∧ y.ram = x.ram) := by
  refine (portLoad (w := w) ip arg).bind (k := 2) ?_
  rintro y ⟨pc,zero,bx,keep,ram⟩
  have st : Settings y.ram cfg := by rw [ram]; exact settings
  refine (portCmp (w := w) pc ((keep 7 (by decide) (by decide)).trans arg.di) st bx).weaken ?_
  rintro z ⟨pz,regs,mz⟩
  exact ⟨pz,by rw [regs,zero],by rw [regs]; exact keep,mz.trans ram⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
