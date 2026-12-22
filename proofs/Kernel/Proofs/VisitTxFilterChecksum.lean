import Kernel.Proofs.VisitTxFilterIpSum
import Kernel.Proofs.VisitTxFilterFold
import Kernel.Proofs.IngressRunAnswer

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.IngressFilter (carry cfgPtr)

variable {w : InitialWorld} {f : ByteArray} {cfg : FilterConfig} {root x : View}

theorem ipVerdict (ip : x.pc = 0x2066c4)
    (sum : x.regs[0].setWidth 32 = carry (carry (ipSum f).toBitVec)) :
    Run w 2 x (fun y =>
      y.pc = (if ipv4HeaderChecksumValid f = true then 0x2066cb else 0x2066e3) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip2066c4 rfl trivial (fun _ => trivial) fun _ => ?_
  refine jcc ip2066c9 0x2066e3 0x2066cb (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  direct_regs [Direct.Form.cmp3D,Direct.PrepPci.cmpEax,StatusFlags.ofRFLAGS_store,sum]
  refine (jnePc (carry (carry (ipSum f).toBitVec)) 0xffff 0x2066e3 0x2066cb).trans ?_
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [carryCheck,ipv4HeaderChecksumValid,beq_iff_eq]

def ipCheckCost (f : ByteArray) := 74 + (foldCost (ipSum f).toBitVec + 2)

theorem ipCheck (s : Start cfg f root) (h : Before root x)
    (ip : x.pc = 0x206684) (zero : x.regs[0] = 0) (live : Live f x) :
    Run w (ipCheckCost f) x (fun y =>
      y.pc = (if ipv4HeaderChecksumValid f = true then 0x2066cb else 0x2066e3) ∧
      Stacked root y ∧ Live f y ∧ y.regs[6] = buf ∧ y.regs[7] = cfgPtr) := by
  unfold ipCheckCost
  refine (sumHeader (w := w) s h ip zero live).bind ?_
  rintro a ⟨pa,va,sa,la,si,di⟩
  refine (ipFold (w := w) pa va).bind ?_
  rintro b ⟨pb,vb,kb,mb⟩
  refine (ipVerdict (w := w) (f := f) pb vb).weaken ?_
  rintro c ⟨pc,rc,mc⟩
  have kc : KeepsRegs [0,11] b.regs c.regs := by rw [rc]; exact .refl _ _
  have keep := kb.trans kc
  exact ⟨pc,sa.step keep (mc.trans mb) (by decide) (by decide),la.step keep (by decide),
    (keep 6 (by decide) (by decide)).trans si,(keep 7 (by decide) (by decide)).trans di⟩

theorem equalWord (v : BitVec 32) :
    condHolds 4#4 (cmpSpec v 0xffff#32) = (v == 0xffff#32) := Direct.PrepParams.cmp_je _ _

theorem jumpPops {Q : View → Prop} (ip : x.pc = 0x20678d)
    (post : Q {x with pc := 0x2066e5}) : Run w 1 x Q := by
  have target : (0x20678d : Addr) + 5 + (0xffffff53#32).signExtend 64 = 0x2066e5 := by
    decide +kernel
  refine .low ⟨by decide,by decide,rfl⟩ ip20678d ip ?_ (fun _ => trivial) fun _ => .done ?_
  · change (x.pc + 5 + (0xffffff53#32).signExtend 64).toNat < 2^30
    rw [ip,target]
    decide
  · change Q {x with pc := x.pc + 5 + (0xffffff53#32).signExtend 64}
    rw [ip,target]
    exact post

theorem tcpVerdict (ip : x.pc = 0x206782) :
    Run w 4 x (fun y =>
      y.pc = 0x2066e5 ∧ y.regs[0] = (if x.regs[1].setWidth 32 = 0xffff then 1 else 0) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply atPc ip
  refine .low ⟨by decide,by decide,rfl⟩ ip206782 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip206784 rfl trivial (fun _ => trivial) fun _ =>
    .low ⟨by decide,by decide,rfl⟩ ip20678a rfl trivial (fun _ => trivial) fun _ =>
    jumpPops rfl ⟨rfl,?_,?_,rfl⟩
  · direct_regs [Direct.Form.xor32,Direct.PrepMap.cmpImm32,Direct.PrepCert.Form.setByte,
      Direct.PrepParams.byteWrite,StatusFlags.ofRFLAGS_store,
      equalWord,Direct.IngressFilter.zeroByte]
  · intro j hj ne
    simp at ne
    direct_regs [Direct.Form.xor32,Direct.PrepMap.cmpImm32,Direct.PrepCert.Form.setByte,
      Direct.PrepParams.byteWrite,Ne.symm ne]

theorem finishChecksum {u : UInt32} (s : Start cfg f root) (h : Stacked root x)
    (ip : x.pc = 0x206768) (sum : x.regs[1].setWidth 32 = u.toBitVec)
    (allowed : csumFold u = 0 → allowedEgressFrame cfg f = true) :
    Run w (foldCost u.toBitVec + 7) x (Result cfg f root) := by
  refine (tcpFold (w := w) ip sum).bind ?_
  rintro a ⟨pa,va,ka,ma⟩
  refine (tcpVerdict (w := w) pa).bind (k := 3) ?_
  rintro b ⟨pb,ax,kb,mb⟩
  refine restore s ((h.step ka ma (by decide) (by decide)).step kb mb
    (by decide) (by decide)) pb ?_
  intro nz
  apply allowed
  apply (carryCheck u).mp
  rw [← va]
  by_cases eq : a.regs[1].setWidth 32 = 0xffff
  · exact eq
  · rw [ite_eq_right eq] at ax
    exact (nz ax).elim

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
