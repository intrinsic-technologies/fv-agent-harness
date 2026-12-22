import Kernel.Proofs.VisitTxFilterPseudo

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {x root : View} {f : ByteArray} {cfg : FilterConfig}

theorem seedRun (s : Start cfg f root) (hdr : Header cfg f) (stack : Stacked root x)
    (ip : x.pc = 0x2066fb) (live : Live f x) (si : x.regs[6] = buf)
    (len : x.regs[11] = bump (tcpSize f)) :
    Run w 15 x (fun y => y.pc = 0x20672e ∧ y.regs[1].setWidth 32 = (seed f).toBitVec ∧
      Stacked root y ∧ y.regs[6] = buf ∧ y.regs[11] = bump (tcpSize f)) := by
  have lo := s.arg.lo
  refine (pseudoSource (w := w) (stack.packet s) lo si ip live).bind (k := 11) ?_
  rintro a ⟨pa,dx,di,ka,ma⟩
  have sa := stack.step ka ma (by decide) (by decide)
  refine (pseudoDest (w := w) (sa.packet s) lo ((ka 6 (by decide) (by decide)).trans si)
    pa di ((ka 8 (by decide) (by decide)).trans live.r8)
    ((ka 10 (by decide) (by decide)).trans live.r10)).bind (k := 7) ?_
  rintro b ⟨pb,di',r8,raw,kb,mb⟩
  have sb := sa.step kb mb (by decide) (by decide)
  refine (delayedRotate (w := w) (sb.packet s) lo pb raw).bind (k := 5) ?_
  rintro c ⟨pc,r9,kc,mc⟩
  have sc := sb.step kc mc (by decide) (by decide)
  have k : KeepsRegs [2,7,8,9] x.regs c.regs :=
    ((ka.mono (by simp)).trans (kb.mono (by simp))).trans (kc.mono (by simp))
  refine (addSeed (w := w) pc hdr.min ((k 1 (by decide) (by decide)).trans live.cx)
    (by rw [kc 2 (by decide) (by decide),kb 2 (by decide) (by decide),dx])
    (by rw [kc 7 (by decide) (by decide),di'])
    (by rw [kc 8 (by decide) (by decide),r8]) r9).weaken ?_
  rintro d ⟨pd,seeded,kd,md⟩
  exact ⟨pd,seeded,sc.step kd md (by decide) (by decide),
    (kd 6 (by decide) (by decide)).trans ((k 6 (by decide) (by decide)).trans si),
    (kd 11 (by decide) (by decide)).trans ((k 11 (by decide) (by decide)).trans len)⟩

theorem tcpRange (s : Start cfg f root) (hdr : Header cfg f) :
    20 ≤ tcpSize f ∧ 34 + tcpSize f = f.size ∧ tcpSize f ≤ 1514 := by
  have := hdr.min
  have := hdr.size
  have := s.arg.packet.bound
  unfold tcpSize
  omega

theorem narrowBump {n : Nat} (hi : n ≤ 1514) :
    ((bump n).setWidth 32).setWidth 64 = bump n := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem lowBump {n : Nat} (hi : n ≤ 1514) : ((bump n).setWidth 32).toNat = n := by
  rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]

def tcpPc (n i : Nat) : Addr := if i+1 < n then 0x206739 else 0x206757

variable {n : Nat}

theorem twoBytesPc (lo : 20 ≤ n) (hi : n ≤ 1514) :
    condHolds 2 (cmpSpec ((bump n).setWidth 32) 2) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  rw [Direct.PrepParams.cmp_jb,decide_eq_true_eq,lowBump hi] at hit
  change n < 2 at hit
  omega

theorem testPairs (ip : x.pc = 0x20672e) (len : x.regs[11] = bump n)
    (lo : 20 ≤ n) (hi : n ≤ 1514) :
    Run w 2 x (fun y => y.pc = 0x206734 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip20672e rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip206732 0x206757 0x206734 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  direct_regs [Direct.PrepCert.Form.cmp32X,StatusFlags.ofRFLAGS_store,len]
  exact twoBytesPc lo hi

theorem enterPairs (ip : x.pc = 0x20672e) (len : x.regs[11] = bump n)
    (lo : 20 ≤ n) (hi : n ≤ 1514) :
    Run w 4 x (fun y => y.pc = tcpPc n 0 ∧ y.regs[0] = bump 0 ∧ y.regs[2] = bump n ∧
      KeepsRegs [0,2] x.regs y.regs ∧ y.ram = x.ram) := by
  refine (testPairs (w := w) ip len lo hi).bind (k := 2) ?_
  rintro a ⟨pa,ra,ma⟩
  apply atPc pa
  rw [tcpPc,ite_eq_left (by omega : 0+1 < n)]
  refine .low ⟨by decide,by decide,rfl⟩ ip206734 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206737 rfl trivial (fun _ => trivial) fun _ =>
      .done ⟨rfl,?_,?_,?_,ma⟩
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.Form.xor32,bump]
  · direct_regs [Direct.PrepCert.Form.move32X,Direct.Form.xor32,ra,len]
    exact narrowBump hi
  · intro j hj ne
    simp at ne
    direct_regs [Direct.PrepCert.Form.move32X,Direct.Form.xor32,ra,Ne.symm ne.1,Ne.symm ne.2]

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
