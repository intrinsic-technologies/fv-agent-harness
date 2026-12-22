import Kernel.Proofs.DirectExtra
import Kernel.Proofs.DirectBytes

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Literal (a v : Addr) : Prop where
  range : Inside fixedRO a 8
  bytes : ∀ i : Fin 8, fixedAt (a + BitVec.ofNat 64 i.val) = storedByte v i.val

theorem frames_limit : Literal 0x20c3a8 1048576 := by
  refine ⟨⟨by decide,by decide,?_⟩,by decide +kernel⟩
  intro p lo hi
  change 0x20c3a8 ≤ p.toNat at lo
  change p.toNat < 0x20c3b0 at hi
  unfold fixedRO inRO Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset
  omega

theorem bytes_limit : Literal 0x20c3b0 1073741824 := by
  refine ⟨⟨by decide,by decide,?_⟩,by decide +kernel⟩
  intro p lo hi
  change 0x20c3b0 ≤ p.toNat at lo
  change p.toNat < 0x20c3b8 at hi
  unfold fixedRO inRO Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset
  omega

theorem Literal.read [Bindings] {s : BusCpu} {a v : Addr} (lit : Literal a v)
    (h : CpuInput s) : DataReadable s a 8 ∧ memLoad s.external a 64 = v := by
  obtain ⟨cfg,image⟩ := h.code
  letI := cfg
  have word : BusMemory.ValueAt s.external.ram a v := by
    intro i hi
    have fixed := lit.range.byte i hi
    rw [image _ (.inr fixed.1),atPhysical_fixed fixed]
    exact congrArg some (lit.bytes ⟨i,hi⟩)
  exact ⟨⟨lit.range.1,lit.range.2.1,word.present⟩,word.load rfl lit.range.1⟩

def limitLoad (rex : UInt8) (r : BitVec 3) (am : AddrMode) (a v : Addr) : Form where
  bytes := (Form.load64 rex r am).bytes
  book := (Form.load64 rex r am).book
  guard x := x.ea am (3+am.tail.length) = a
  eval x _ := ⟨x.pc+BitVec.ofNat 64 (3+am.tail.length),
    x.put (Form.operandReg rex r) v,x.flags,.none⟩

theorem limitLoad_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode) {a v : Addr}
    (lit : Literal a v) (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (limitLoad rex r am a v) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have ea : am.addrAt s k = a := (effective s am k).trans g
  obtain ⟨safe,read⟩ := lit.read h
  have len : (limitLoad rex r am a v).bytes.length = k := by
    simp [limitLoad,Form.load64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s h.armed [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact ea.symm ▸ safe)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,?_,rfl,rfl,.memory "load"⟩
  let dst := Form.operandReg rex r
  change Vector.set s.GPR (gprIndex dst)
    (mergeGPR 64 (memLoad s.external (am.addrAt s k) 64) s.GPR[gprIndex dst]) = _
  rw [ea,read,mergeGPR_64]
  rfl

theorem ip2077f2 : Site 0x2077f2 (limitLoad 0x48 6 (.rip 0x4bb7) 0x20c3b0 1073741824) :=
  ⟨limitLoad_ok _ _ _ bytes_limit (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.EgressRun
