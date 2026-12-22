import X86Proofs.Program.ReadWrite.LoadFlags
import Kernel.Proofs.MemoryExtra

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def cmpDword (am : AddrMode) (v : BitVec 8) : Form where
  bytes := 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v)
  book := record (3 + am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3 + am.tail.length)) 4
  eval x _ :=
    let len := 3 + am.tail.length
    let lhs := memLoad x.ram (x.ea am len) 32
    ⟨x.pc + BitVec.ofNat 64 len,x.regs,(cmpSpec lhs (v.signExtend 32)).store x.flags,.none⟩

theorem cmpDword_ok (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (cmpDword am v) := by
  intro inst _ _ s h _ hc g
  let k := 3 + am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (cmpDword am v).bytes.length = k := by simp [cmpDword,k]; omega
  have step := IRQ.Library.X86Proofs.cmp_m_imm8_step s h.armed [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  let out := fun t : BusCpu => cmpSpec (memLoad t.external (am.addrAt s k) 32) (v.signExtend 32)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadFlags s k out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (out s).store s.RFLAGS = _
  unfold out
  rw [rd,ea]
  rfl

theorem cmpDword_local (am : AddrMode) (v : BitVec 8) : Local (cmpDword am v) := by
  apply Form.local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  let k := 3 + am.tail.length
  have rd := fr.load (a := x.ea am k) (n := 32) g
  change Effect.mk (x.pc + BitVec.ofNat 64 k) x.regs
    ((cmpSpec (memLoad m (x.ea am k) 32) (v.signExtend 32)).store x.flags) .none = _
  rw [rd]
  rfl

end Kernel.Proofs.Direct.ProcessRun
