import X86Proofs.Instructions.Or.Generated.R8M8.Step
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Validate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

irq_rule X86Proofs.or_r8_m8_step_data

abbrev macAddrMode : AddrMode := .sib 3 (some 1) 0 (.d8 0x26)

def accumulate : Form where
  bytes := [0x0a,0x44,0x0b,0x26]
  book s :=
    let t := record 4 .load (fun _ => false) s
    { t with oracle := oracleSkip t.oracle 1 }
  guard x := Inside Inputs (x.ea macAddrMode 4) 1
  eval x sample :=
    let old := x.reg 0
    let v := memLoad x.ram (x.ea macAddrMode 4) 8
    let out := orSpec (oracleBit (oracleSkip sample.oracle 464)) (old.setWidth 8) v
    ⟨x.pc+4,x.put 0 (mergeGPR 8 out.1 old),out.2.store x.flags,.none⟩

theorem accumulate_ok : Verified accumulate := by
  intro inst tick _ s h _ hc g
  have ea := effective s macAddrMode 4
  have guard : Inside Inputs (macAddrMode.addrAt s 4) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea macAddrMode 4) 1 from g)
  have rd := BusMemory.load_ram s.external (macAddrMode.addrAt s 4) 8 guard.1
  have step := IRQ.Library.X86Proofs.or_r8_m8_step_data s h.armed [] (by simp) (by decide)
    rfl rfl rfl 0 (.inr (by change (0#5).toNat < 4; decide)) macAddrMode (by unfold macAddrMode AddrMode.Valid; decide)
    (AddrContext.legacy s.DS macAddrMode rfl rfl).toSeg (encodedAt h hc) hc.low (h.readable guard)
  let out := fun t : BusCpu => orSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.reg 0 : Operand 8).read t) ((Operand.mem (macAddrMode.addrAt s 4) : Operand 8).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadWriteOutputs s 4 0 out 1
    (BitVec.add s.RIP (BitVec.ofNat 64 4)),advancePC h.armed.ready _,?_,?_,rfl,.memory "load"⟩
  · change (project s).put 0 (mergeGPR 8 (orSpec (oracleBit (oracleSkip (sampleAt s 4 tick).oracle 464))
      (((project s).reg 0).setWidth 8) (memLoad s.external (macAddrMode.addrAt s 4) 8)).1
      ((project s).reg 0)) = _
    rw [rd,ea]; rfl
  · change (orSpec (oracleBit (oracleSkip (sampleAt s 4 tick).oracle 464))
      (((project s).reg 0).setWidth 8) (memLoad s.external (macAddrMode.addrAt s 4) 8)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl

theorem accumulate_local : Local accumulate := by
  apply Form.local_of_mem
  intro x m fr g
  have rd := fr.load (a := x.ea macAddrMode 4) (n := 8) g
  refine ⟨g,fun sample => ?_⟩
  simp only [accumulate,View.ea,View.reg] at rd ⊢
  rw [rd]; rfl

theorem ip209a10 : Site 0x209a10 accumulate :=
  ⟨accumulate_ok,accumulate_local,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Attr.Validate
