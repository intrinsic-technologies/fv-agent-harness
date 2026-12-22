import Kernel.Proofs.VisitTxFilterTcpPairs

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {x : View} {f : ByteArray} {n i : Nat} {u : UInt32}

theorem tailPc (hi : n ≤ 1514) :
    (if condHolds 3 (cmpSpec ((bump (2*(n/2))).setWidth 32) ((bump n).setWidth 32))
      then (0x206768 : Addr) else 0x20675c) =
      if n%2 = 1 then 0x20675c else 0x206768 := by
  have fit : 2*(n/2) ≤ 1514 := by omega
  simp only [Direct.PrepParams.cmp_jae,decide_eq_true_eq,lowBump fit,lowBump hi]
  split <;> split <;> first | rfl | omega

theorem tailTest (ip : x.pc = 0x206757) (hi : n ≤ 1514)
    (idx : x.regs[0] = bump (2*(n/2))) (len : x.regs[11] = bump n) :
    Run w 2 x (fun y =>
      y.pc = (if n%2 = 1 then 0x20675c else 0x206768) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206757 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip20675a 0x206768 0x20675c (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  direct_regs [Direct.PrepMap.cmpReg32X,idx,len,StatusFlags.ofRFLAGS_store]
  exact tailPc hi

theorem lastByte (data : Packet x.ram f) (si : x.regs[6] = buf) (ip : x.pc = 0x20675c)
    (idx : x.regs[0] = bump i) (sum : x.regs[1].setWidth 32 = u.toBitVec)
    (fit : 34 + i < f.size) :
    Run w 4 x (fun y => y.pc = 0x206768 ∧
      y.regs[1].setWidth 32 = (u + ((PacketFilter.byteAt f (34+i)).toUInt32 <<< 8)).toBitVec ∧
      KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have hi : i ≤ 1514 := by have := data.bound; omega
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip20675c rfl trivial (fun _ => trivial) fun _ => ?_
  refine step8 data ip20675e (by decide) rfl (34+i) fit ?_ ?_
  · direct_regs [idx,si,narrowBump hi]
    exact tcpAddr i
  refine .low ⟨by decide,by decide,rfl⟩ ip206763 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206766 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [Direct.PrepPci.shl32,Direct.IngressFilter.shl_value,Direct.PrepMap.add32,
      BitVec.setWidth_setWidth_of_le,sum]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepPci.shl32,Direct.PrepMap.add32,Ne.symm ne.1,Ne.symm ne.2]

def tailCost (n : Nat) := 2 + if n%2 = 1 then 4 else 0

theorem tcpTail (data : Packet x.ram f) (size : 34+n = f.size) (si : x.regs[6] = buf)
    (ip : x.pc = 0x206757) (idx : x.regs[0] = bump (2*(n/2))) (len : x.regs[11] = bump n)
    (sum : x.regs[1].setWidth 32 = (csumAddPairs f 34 (n/2) u).toBitVec) :
    Run w (tailCost n) x (fun y =>
      y.pc = 0x206768 ∧ y.regs[1].setWidth 32 = (csumAddBytes u f 34 n).toBitVec ∧
      KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  have hi : n ≤ 1514 := by have := data.bound; omega
  unfold tailCost
  refine (tailTest (w := w) ip hi idx len).bind ?_
  rintro a ⟨pa,ra,ma⟩
  have sa : a.regs[1].setWidth 32 = (csumAddPairs f 34 (n/2) u).toBitVec := by rw [ra,sum]
  by_cases odd : n%2 = 1
  · rw [ite_eq_left odd] at pa ⊢
    have src : Packet a.ram f := by rw [ma]; exact data
    refine (lastByte (w := w) src (by rw [ra,si]) pa
      (i := 2*(n/2)) (by rw [ra,idx]) sa (by omega)).weaken ?_
    rintro b ⟨pb,vb,kb,mb⟩
    refine ⟨pb,?_,by rw [ra] at kb; exact kb,mb.trans ma⟩
    simpa only [csumAddBytes,beq_iff_eq,ite_eq_left odd] using vb
  · rw [ite_eq_right odd] at pa ⊢
    refine .done ⟨pa,?_,by rw [ra]; exact .refl _ _,ma⟩
    simpa only [csumAddBytes,beq_iff_eq,ite_eq_right odd] using sa

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
