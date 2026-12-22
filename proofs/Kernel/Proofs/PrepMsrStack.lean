import Kernel.Proofs.PrepMsrPop
import Kernel.Proofs.SysTransitionForms
import Kernel.Proofs.PrepCertMemory

namespace Kernel.Proofs.Direct.PrepMsr.Final
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pushTwo : Form where
  bytes := [0x6a,0x02]
  book := record 2 .push (fun _ => false)
  guard x := PrepCert.Store x.ram (x.sp - 8) 8
  eval x _ := ⟨x.pc+2,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (2#64)⟩

theorem push_ok : PrepCert.Verified pushTwo := by
  intro _ _ _ _ _ s h _ hc g
  have step := IRQ.Library.X86Proofs.push_imm8_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl rfl 2 (h.encodedAt hc) (h.low hc) (h.writable g)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,PrepCert.advancePC h.armed.ready _,?_,rfl,rfl,
    .memory "store"⟩
  exact merge64 _ _ _

theorem push_site : PrepCert.Site 0x200394 pushTwo :=
  ⟨push_ok,PrepCert.Form.local_of_mem (fun _ _ fr g => ⟨PrepCert.Store.frame g fr,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

def popFlags : Form where
  bytes := [0x9d]
  book := record 1 .load (fun _ => false)
  guard x := PrepCert.Read x.ram x.sp 8 ∧ memLoad x.ram x.sp 64 = 2 ∧ clearStatusFlags x.flags = 2
  eval x _ := ⟨x.pc+1,x.put 4 (x.sp+8),clearStatusFlags x.flags,.none⟩

theorem pop_ok : PrepCert.Verified popFlags := by
  intro _ _ _ _ _ s h _ hc g
  have step := popStep s h.armed (h.encodedAt hc) (h.low hc) (h.readable g.1) g.2.1 g.2.2
  refine ⟨trivial,_,step,rfl,?_,PrepCert.advancePC h.armed.ready _,merge64 _ _ _,rfl,rfl,
    .memory "load"⟩
  change fixedPart {s with RFLAGS := clearStatusFlags s.RFLAGS} = fixedPart s
  exact congrArg (fun f => {fixedPart s with RFLAGS := clearDirectionFlag f})
    (clearStatusFlags_clearStatusFlags s.RFLAGS)

theorem pop_local : PrepCert.Local popFlags := by
  apply PrepCert.Form.local_of_mem
  intro x m fr g
  have rd := PrepCert.Read.load (a := x.sp) (n := 64) g.1 fr
  exact ⟨⟨g.1.frame fr,rd.trans g.2.1,g.2.2⟩,fun _ => rfl⟩

theorem pop_site : PrepCert.Site 0x200396 popFlags :=
  ⟨pop_ok,pop_local,by decide +kernel,by decide,⟨1,.load,fun _ => false,rfl⟩,
    by prep_upper,fun x _ => dfBit_clearStatusFlags x.flags⟩

theorem call_site : PrepCert.Site 0x200397 (PrepCert.Form.call 0x7c64) :=
  ⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PrepMsr.Final
