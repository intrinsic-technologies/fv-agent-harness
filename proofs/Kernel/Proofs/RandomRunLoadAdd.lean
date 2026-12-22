import Kernel.Proofs.LocalForms
import Kernel.Proofs.NanoTimeSysForms

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

def addLoad32 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x03 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let dst := gprNumber 0 0 r
    let v := memLoad x.ram (x.ea am k) 32
    let out := addSpec ((x.reg dst).setWidth 32) v
    ⟨x.pc+BitVec.ofNat 64 k,x.put dst (out.1.setWidth 64),out.2.store x.flags,.none⟩

theorem addLoad32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (addLoad32 r am) := by
  intro inst _ _ s h _ hc g
  let k := 2 + am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  have len : (addLoad32 r am).bytes.length = k := by simp [addLoad32,k]; omega
  have step := IRQ.Library.X86Proofs.add_r_m_step_data s a [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  let dst := gprNumber 0 0 r
  let out := fun t : BusCpu => addSpec ((Operand.reg dst : Operand 32).read t)
    ((Operand.mem (am.addrAt s k) : Operand 32).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadWriteOutputs s k dst out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC a.ready _,?_,?_,rfl,.memory "load"⟩
  · change (project s).put dst ((addSpec (((project s).reg dst).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).1.setWidth 64) = _
    rw [rd,ea]; rfl
  · change (addSpec (((project s).reg dst).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl

theorem addLoad32_local (r am) : Local (addLoad32 r am) := by
  apply Form.local_of_mem
  intro x m fr g
  have rd := fr.load (a := x.ea am (2+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [addLoad32,View.ea,View.reg] at rd ⊢
  rw [rd]; rfl

theorem ip206b97 : Site 0x206b97 (addLoad32 1 (.sib 5 (some 0) 2 (.d8 0x80))) :=
  ⟨addLoad32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,addLoad32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.RandomRun
