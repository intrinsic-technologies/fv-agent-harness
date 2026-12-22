import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.FsRecoveryForkWrites
import Kernel.Proofs.FsRecoveryForms
import Kernel.Proofs.FsRecoveryTest
import Kernel.Proofs.RandomRunDec
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8200000

slot_rule PrepCert.Form.xor32X_bus
slot_rule RandomRun.dec32_ok
slot_rule FsRecovery.Form16.read16_ok
slot_rule FsRecovery.Form16.read16X_ok
slot_rule FsRecovery.Form16.ip20865c
slot_rule FsRecovery.Form16.ip202334

namespace FsRecovery.Form16
open Kernel.Proofs.Direct.FsRecovery.Form16

private theorem test_checked (pre : List UInt8) (am : AddrMode) (v : UInt8)
    (raw : ∀ [Bindings] (s : BusCpu), IRQ.Armed s →
      BytesAt s s.RIP (test8 pre am v).bytes →
      let k := pre.length+3+am.tail.length
      s.RIP.toNat + k ≤ memoryLimit Uart.Bus →
      DataReadable s (am.addrAt s k) 1 →
      X86.Machine.step s = some (.next (afterStep s k fun t =>
        writeFlagsOutputs (dataAccess t "load")
          (testSpec (oracleBit (dataAccess t "load").oracle)
            ((Operand.mem (am.addrAt s k) : Operand 8).read t) v.toBitVec) 1
          (BitVec.add s.RIP (BitVec.ofNat 64 k))))) :
    Verified (test8 pre am v) := by
  intro inst tick _ s h _ hc g
  let k := pre.length+3+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (test8 pre am v).bytes.length = k := by simp [test8,k]; omega
  have step := raw s h.armed (encodedAt h hc)
    (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  let flags (t : BusCpu) := testSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem (am.addrAt s k) : Operand 8).read t) v.toBitVec
  refine ⟨trivial,_,step,rfl,
    fixedPart_afterStep_loadFlags s k flags 1 (BitVec.add s.RIP (BitVec.ofNat 64 k)),
    advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (testSpec (oracleBit (oracleSkip (sampleAt s k tick).oracle 464))
    (memLoad s.external (am.addrAt s k) 8) v.toBitVec).store s.RFLAGS = _
  rw [rd,ea,len]; rfl

theorem test8_ok (am : AddrMode) (v : UInt8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (test8 [] am v) := by
  apply test_checked
  intro _ s h hc k low rd
  have step := IRQ.Library.X86Proofs.test_m8_imm8_step s h [] (by simp) (by decide)
    rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v hc low rd
  simp only [BitVec.signExtend_eq] at step
  exact step

theorem test8X_ok (rex : UInt8) (am : AddrMode) (v : UInt8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (test8 [rex] am v) := by
  apply test_checked
  intro _ s h hc k low rd
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.test_m8_imm8_step s h [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v hc low
    (by rw [sc]; exact rd)
  simp only [sc, BitVec.signExtend_eq] at step
  exact step

end FsRecovery.Form16

slot_rule FsRecovery.Form16.ip208644
slot_rule FsRecovery.Form16.ip202329

namespace FsRecovery.Fork

def storeImm32 (am : AddrMode) (v : BitVec 32) : Form where
  bytes := 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (6+am.tail.length)) 4
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

def incMem32 (am : AddrMode) : Form where
  bytes := 0xff :: am.modrm 0 :: am.tail
  book := record (2+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let a := x.ea am k
    let out := incSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem incMem32_local (am) : Local (incMem32 am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (2+am.tail.length)) 4 := g
  have rd := h.load (a := x.ea am (2+am.tail.length)) (n := 32) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [incMem32]
  erw [rd]; rfl

end FsRecovery.Fork

slot_rule FsRecovery.Fork.storeImm32_ok
slot_rule FsRecovery.Fork.storeImm32_local
slot_rule FsRecovery.Fork.incMem32_ok
end Kernel.Proofs.Direct.SlotModel
