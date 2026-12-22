import Kernel.Proofs.IngressRunMaskSites
import Kernel.Proofs.IngressRunSlot
import Kernel.Proofs.IngressRunWord
import Kernel.Proofs.NetRunPhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.PacketFilter Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Spec.Layout
open Kernel.Proofs.Direct.IngressFilter (maskAt)

variable {x y z l r : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem mask_pc (v : BitVec 32) (af : Bool) :
    (if condHolds 4 (testSpec af (v.setWidth 64) (v.setWidth 64))
      then (0x209810 : Addr) else 0x2097c5) =
      if v = 0 then 0x209810 else 0x2097c5 := by
  have zero : v.setWidth 64 = 0 ↔ v = 0 := by
    constructor
    · intro e
      simpa using congrArg (BitVec.setWidth 32) e
    · intro e
      rw [e]; rfl
  simp only [Direct.Form.test_equal,beq_iff_eq,zero]

omit [Kernel.Proofs.NetworkConfig] in
theorem mask (ip : x.pc = 0x2097bd) : Cert 3 x (Masked x) := by
  apply Cert.atPc ip
  slot_step ip2097bd with [Direct.Borrow.and32X,Direct.IngressFilter.and_value]
  slot_step ip2097c0 with []
  refine Cert.jcc ip2097c3 0x209810 0x2097c5 rfl rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact mask_pc (maskAt x) _
  · simp [maskAt]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem Masked.paired {w : InitialWorld} {a b : PlatformState} {p : Nat}
    {c d : Ena.RxCompletion} {f g : ByteArray} {whole : Bool} {u v : View}
    (left : Masked x l) (right : Masked y r)
    (origin : RunIngress.ReadPair w a b p c d f g whole)
    (hl : Direct.IngressFilter.Returned (effectiveCfg pin w.deviceMac) f u x)
    (hr : Direct.IngressFilter.Returned (effectiveCfg pin w.deviceMac) g v y)
    (fl : u.regs[15] = if whole then 1 else 0)
    (fr : v.regs[15] = if whole then 1 else 0) :
    l.pc = r.pc ∧ l.regs[15] = r.regs[15] ∧
      (l.pc = 0x2097c5 → f = g ∧ RunIngress.accept w f = true) := by
  obtain ⟨eq,ok⟩ := origin.caller hl hr fl fr
  exact ⟨by rw [left.pc,right.pc,eq],by rw [left.flag,right.flag,eq],fun ip => ok (left.copy.mp ip)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem discard (h : Masked x y) (drop : maskAt x = 0) :
    Cert 1 y (fun z => z.pc = 0x209817 ∧ z.regs[0] = again ∧ z.regs[15] = 0 ∧
      KeepsRegs [0,15] x.regs z.regs ∧ z.ram = x.ram) := by
  apply Cert.atPc (h.pc.trans (ite_eq_left drop))
  slot_step ip209810 with []
  apply Cert.done
  refine ⟨rfl,by simp [again],by simp [h.flag,drop],?_,h.ram⟩
  intro j hj ne
  simp at ne
  simpa [Ne.symm ne.1] using h.keep j hj (by simp [ne.2])

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
