import Kernel.Proofs.PrepMapCompareSites
import Kernel.Proofs.PrepCertRegisters

namespace Kernel.Proofs.Direct.PrepMap.Compare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def form (c : Compare) : Form where
  bytes := c.bytes
  book := record c.bytes.length .load (fun _ => false)
  guard x := PrepCert.Read x.ram (x.ea c.am c.bytes.length) (c.width/8)
  eval x _ :=
    let a := x.ea c.am c.bytes.length
    ⟨x.pc + BitVec.ofNat 64 c.bytes.length,x.regs,
      (c.flags x.regs (memLoad x.ram a c.width)).store x.flags,.none⟩

theorem Raw.verified {c : Compare} (op : c.Raw) : PrepCert.Verified c.form := by
  intro _ _ _ _ _ s h _ hc g
  have ea := PrepCert.effective s c.am c.bytes.length
  have guard : PrepCert.Read s.external (c.am.addrAt s c.bytes.length) (c.width/8) := by
    rw [ea]
    exact g
  have step := op s h.armed (h.encodedAt hc) (h.low hc) (h.readable guard)
  refine ⟨trivial,_,step,rfl,?_,PrepCert.advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · change (c.flags s.GPR (memLoad s.external (c.am.addrAt s c.bytes.length)
      c.width)).store s.RFLAGS = _
    rw [ea]; rfl

theorem local_form (c : Compare) : PrepCert.Local c.form := by
  apply PrepCert.Form.local_of_mem
  intro x m fr g
  have rd := PrepCert.Read.load (a := x.ea c.am c.bytes.length) (n := c.width) g fr
  refine ⟨PrepCert.Read.frame g fr,fun _ => ?_⟩
  change Effect.mk _ x.regs
    ((c.flags x.regs (memLoad m (x.ea c.am c.bytes.length) c.width)).store x.flags) .none = _
  rw [rd]; rfl

theorem Checked.site {pc : Addr} {c : Compare} (h : Checked pc c) : PrepCert.Site pc c.form :=
  ⟨Raw.verified (c := c) h.raw,local_form c,h.bytes,h.running,
    ⟨c.bytes.length,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMap.Compare
