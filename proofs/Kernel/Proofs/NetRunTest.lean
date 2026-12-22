import Kernel.Proofs.IngressRunLoad
import X86Proofs.Instructions.Test.Generated.MImm32.Step
import Kernel.Proofs.FsRecoveryTest

namespace Kernel.Proofs.Direct.SlotModel.NetRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.IngressFilter (Low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.test_m_imm32_step

def probe (p : Addr) (code : List UInt8) (k bits : Nat) (am : AddrMode) (v : BitVec bits) :
    Form where
  bytes := code
  book s :=
    let t := record k .load (fun _ => false) s
    {t with oracle := oracleSkip t.oracle 1}
  guard x := Low x.ram (x.ea am k) p (bits/8)
  eval x q :=
    let f := testSpec (oracleBit (oracleSkip q.oracle 464)) (memLoad x.ram p bits) v
    ⟨x.pc+bump k,x.regs,f.store x.flags,.none⟩

theorem probe_local (p code k bits am v) :
    Direct.HighCert.Local (fun _ => True) (probe p code k bits am v) := by
  apply Direct.HighCert.Form.local_of_mem
  intro x m fr g
  change Low x.ram (x.ea am k) p (bits/8) at g
  have stable : ∀ i < bits/8, Direct.HighCert.Dma (p+bump i) → True := fun _ _ _ => trivial
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [probe,Direct.HighCert.Region.load (n := bits) g.read stable fr]

theorem probe_present (p code k bits am v) :
    Direct.HighCert.LocalPresent (probe p code k bits am v) := by
  intro x m fr g
  change Low x.ram (x.ea am k) p (bits/8) at g
  have other := g.read.replay (fun _ => id) fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [probe,Direct.HighCert.Region.value (n := bits) g.read fr]

def test32 (p : Addr) (am : AddrMode) (v : BitVec 32) : Form :=
  probe p (0xf7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)) (6+am.tail.length) 32 am v

theorem test32_ok (p : Addr) (am : AddrMode) (v : BitVec 32)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    HighCert.Verified (test32 p am v) := by
  intro inst tick _ s h _ hc g
  let k := 6+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 4 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32
    (by rw [guard.eq]; exact guard.bounds.1)
  have len : (test32 p am v).bytes.length = k := by simp [test32,probe,k]; omega
  have step := IRQ.Library.X86Proofs.test_m_imm32_step s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (guard.data (s := s))
  simp only [BitVec.signExtend_eq] at step
  let flags (t : BusCpu) := testSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem (am.addrAt s k) : Operand 32).read t) v
  refine ⟨trivial,_,step,rfl,
    fixedPart_afterStep_loadFlags s k flags 1 (BitVec.add s.RIP (BitVec.ofNat 64 k)),
    advancePC a.ready _,rfl,?_,rfl,.memory "load"⟩
  change (testSpec (oracleBit (oracleSkip (sampleAt s k tick).oracle 464))
    (memLoad s.external (am.addrAt s k) 32) v).store s.RFLAGS = _
  rw [rd,guard.eq,len]; rfl

def test8X (p : Addr) (rex : UInt8) (am : AddrMode) (v : UInt8) : Form :=
  probe p (rex :: 0xf6 :: am.modrm 0 :: (am.tail ++ [v])) (4+am.tail.length) 8 am v.toBitVec

theorem test8X_ok (p : Addr) (rex : UInt8) (am : AddrMode) (v : UInt8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    HighCert.Verified (test8X p rex am v) := by
  intro inst tick _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8
    (by rw [guard.eq]; exact guard.bounds.1)
  have len : (test8X p rex am v).bytes.length = k := by simp [test8X,probe,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.test_m8_imm8_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc,BitVec.signExtend_eq] at step
  let flags (t : BusCpu) := testSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem (am.addrAt s k) : Operand 8).read t) v.toBitVec
  refine ⟨trivial,_,step,rfl,
    fixedPart_afterStep_loadFlags s k flags 1 (BitVec.add s.RIP (BitVec.ofNat 64 k)),
    advancePC a.ready _,rfl,?_,rfl,.memory "load"⟩
  change (testSpec (oracleBit (oracleSkip (sampleAt s k tick).oracle 464))
    (memLoad s.external (am.addrAt s k) 8) v.toBitVec).store s.RFLAGS = _
  rw [rd,guard.eq,len]; rfl

theorem ip2096b2 (p : Addr) : HighCert.Site (fun _ => True) 0x2096b2
    (test32 p (.base 1 (.d32 0x1605000)) 0x1000000) :=
  ⟨test32_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl,probe_local _ _ _ _ _ _,
    by change Encoded 0x2096b2 [0xf7,0x81,0,0x50,0x60,1,0,0,0,1]; decide +kernel,
    by intro s t; rfl,probe_present _ _ _ _ _ _⟩

theorem ip209610 (p : Addr) : HighCert.Site (fun _ => True) 0x209610
    (test8X p 0x43 (.sib 15 (some 12) 3 (.d8 3)) 1) :=
  ⟨test8X_ok _ _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    probe_local _ _ _ _ _ _,
    by change Encoded 0x209610 [0x43,0xf6,0x44,0xe7,3,1]; decide +kernel,
    by intro s t; rfl,probe_present _ _ _ _ _ _⟩

end Kernel.Proofs.Direct.SlotModel.NetRun
