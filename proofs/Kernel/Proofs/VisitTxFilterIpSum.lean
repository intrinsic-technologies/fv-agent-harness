import Kernel.Proofs.VisitTxFilterHeader

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ipPc (i : Nat) : Addr := if i < 34 then 0x206690 else 0x2066a9

theorem ipNext (i : Nat) : bump i - 16 + 2 = bump (i+2) - 16 := by
  rw [← bump_add,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    BitVec.add_comm (-16 : Addr),← BitVec.add_assoc]
  rfl

theorem ipRoundPc (i : Nat) (lo : 14 ≤ i) (hi : i+2 ≤ 34) :
    (if condHolds 2 (cmpSpec (bump i - 16 + 2) 18) then (0x206690 : Addr) else 0x2066a9) =
      ipPc (i+2) := by
  rw [ipNext]
  have le : (16 : Addr) ≤ bump (i+2) := by
    rw [BitVec.le_def,bump,addr_nat (by omega)]
    change 16 ≤ i+2
    omega
  unfold ipPc
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [Direct.PrepParams.cmp_jb,decide_eq_true_eq,BitVec.toNat_sub_of_le le,
    bump,addr_nat (by omega)]
  change (i+2-16 < 18) = (i+2 < 34)
  apply propext
  omega

variable {w : InitialWorld} {f : ByteArray} {x : View} {i k : Nat} {u : UInt32}

theorem ipRound (data : Packet x.ram f) (len : 54 ≤ f.size) (si : x.regs[6] = buf)
    (ip : x.pc = ipPc i) (idx : x.regs[11] = bump i - 16)
    (sum : x.regs[0].setWidth 32 = u.toBitVec) (lo : 14 ≤ i) (hi : i+2 ≤ 34) :
    Run w 7 x (fun y =>
      y.pc = ipPc (i+2) ∧ y.regs[11] = bump (i+2) - 16 ∧
      y.regs[0].setWidth 32 = (u + (loadBe16 f i).toUInt32).toBitVec ∧
      KeepsRegs [0,3,11] x.regs y.regs ∧ y.ram = x.ram) := by
  rw [ipPc,ite_eq_left (by omega)] at ip
  refine readWord data ip206690 (bytes := [0x66,0xc1,0xc3,8]) ip206696
    (by decide) (by decide) rfl ip i (by omega) ?_ fun _ => ?_
  · change x.regs[6] + (x.regs[11] <<< 0) + 16 = _
    rw [si,idx,BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.sub_add_cancel]
  refine .low ⟨by decide,by decide,rfl⟩ ip20669a rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20669d rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20669f rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip2066a3 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip2066a7 0x206690 0x2066a9 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,?_,?_,?_,rfl⟩)
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.Form.add8,
      Direct.Form.compare8,StatusFlags.ofRFLAGS_store,idx]
    exact ipRoundPc i lo hi
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.Form.add8,
      Direct.Form.compare8,idx]
    exact ipNext i
  · direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.Form.add8,
      Direct.Form.compare8,sum,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.ProcRecovery.movzx16,Direct.PrepMap.add32,Direct.Form.add8,
      Direct.Form.compare8,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

theorem ipLoop (data : Packet x.ram f) (len : 54 ≤ f.size) (si : x.regs[6] = buf)
    (ip : x.pc = ipPc i) (idx : x.regs[11] = bump i - 16)
    (sum : x.regs[0].setWidth 32 = u.toBitVec) (lo : 14 ≤ i) (left : i+2*k = 34) :
    Run w (7*k) x (fun y =>
      y.pc = 0x2066a9 ∧ y.regs[0].setWidth 32 = (csumAddPairs f i k u).toBitVec ∧
      KeepsRegs [0,3,11] x.regs y.regs ∧ y.ram = x.ram) := by
  induction k generalizing x i u with
  | zero =>
    have : i = 34 := by omega
    subst i
    exact .done ⟨ip,sum,.refl _ _,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,csumAddPairs]
    refine (ipRound (w := w) data len si ip idx sum lo (by omega)).bind ?_
    rintro y ⟨pc,cursor,acc,keep,ram⟩
    have src : Packet y.ram f := by rw [ram]; exact data
    refine (ih src ((keep 6 (by decide) (by decide)).trans si) pc cursor acc
      (by omega) (by omega)).weaken ?_
    rintro z ⟨pz,az,kz,mz⟩
    exact ⟨pz,az,keep.trans kz,mz.trans ram⟩

abbrev ipSum (f : ByteArray) := csumAddBytes 0 f 14 20

theorem sumHeader {root : View} {cfg : FilterConfig} (s : Start cfg f root)
    (h : Before root x) (ip : x.pc = 0x206684) (zero : x.regs[0] = 0) (live : Live f x) :
    Run w 74 x (fun y => y.pc = 0x2066a9 ∧ y.regs[0].setWidth 32 = (ipSum f).toBitVec ∧
      Stacked root y ∧ Live f y ∧ y.regs[6] = buf ∧ y.regs[7] = Direct.IngressFilter.cfgPtr) := by
  refine (prologue (w := w) s h ip).bind (k := 70) ?_
  rintro y ⟨py,stack,idx,ky⟩
  have arg := h.arg s
  have si := (ky 6 (by decide) (by decide)).trans arg.si
  have di := (ky 7 (by decide) (by decide)).trans arg.di
  have ax : y.regs[0].setWidth 32 = (0 : UInt32).toBitVec := by
    rw [ky 0 (by decide) (by decide),zero]
    rfl
  refine (ipLoop (w := w) (i := 14) (k := 10) (stack.packet s) arg.lo si py idx ax
    (by decide) (by decide)).weaken ?_
  rintro z ⟨pz,az,kz,mz⟩
  exact ⟨pz,az,stack.step kz mz (by decide) (by decide),
    (live.step ky (by decide)).step kz (by decide),(kz 6 (by decide) (by decide)).trans si,
    (kz 7 (by decide) (by decide)).trans di⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
