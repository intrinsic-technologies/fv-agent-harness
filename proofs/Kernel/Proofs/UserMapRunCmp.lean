import Kernel.Proofs.PrepMapCompare

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def cmpMem32Reg (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x39 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let val := memLoad x.ram (x.ea am k) 32
    let src := (x.reg (gprNumber 0 0 r)).setWidth 32
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,(cmpSpec val src).store x.flags,.none⟩

theorem cmpMem32Reg_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (cmpMem32Reg r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have len : (cmpMem32Reg r am).bytes.length = k := by simp [cmpMem32Reg,k]; omega
  have step := IRQ.Library.X86Proofs.cmp_m_r_step s h.armed [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  refine ⟨trivial,_,step,rfl,?_,advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
    change (cmpSpec (memLoad s.external (am.addrAt s k) 32)
      ((project s).reg (gprNumber 0 0 r) |>.setWidth 32)).store s.RFLAGS = _
    rw [rd,ea]; rfl

theorem cmpMem32Reg_local (r am) : Local (cmpMem32Reg r am) := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (2+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [cmpMem32Reg]
  erw [rd]; rfl

theorem ip20568f : Site 0x20568f (cmpMem32Reg 0 (.rip 0x7b5b)) :=
  ⟨cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserMap
