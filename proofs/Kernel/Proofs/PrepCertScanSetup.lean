import Kernel.Proofs.PrepCertScanArgs

namespace Kernel.Proofs.Direct.PrepCert.ScanSetup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram} {x y : View}

theorem Counted.bank (p : Counted l m x) (bank : PrepCert.Entry.Bank m) :
    PrepCert.Entry.Bank x.ram := by
  rw [p.ram]
  simp only [sized,command]
  iterate 4 apply LoaderSpan.backed_store
  exact bank

theorem Counted.read (p : Counted l m x) :
    memLoad x.ram (0x123ffb0#64) 64 = bump l.sources.length := by
  rw [p.ram]
  exact word64_at _ _ _

theorem finish (h : Entry w l e x) (y : View) (p : Counted l x.ram y) :
    Cert w l 8 y (Post w l x.ram) := by
  have bank := p.bank h.bank
  have post := scanned h
  obtain ⟨count,mods,bytes⟩ := saved_args l x.ram
  have frame : Frame (Outside 0x123ff30 0x123ffc8) x.ram (saved l x.ram) := by
    apply (saved_frame l x.ram).mono
    intro q hp
    unfold Outside at *
    omega
  apply Cert.atPc p.pc
  prep_step ip20a9c0 with [p.bp,p.read]
  · exact PrepRam.stack_read bank (by decide) (by decide)
  prep_step ip20a9c4 with [scaled]
  prep_step ip20a9cc
  prep_step ip20a9cf
  prep_step ip20a9d4
  prep_step ip20a9d7 with [p.bp,p.cx]
  entry_store bank
  prep_step ip20a9db with [p.bp]
  entry_store bank
  prep_jmp8 ip20a9df to 0x20a9f1
  rw [p.ram]
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,?_,post,count,mods,bytes,frame⟩
  all_goals prep_regs [p.sp,p.bp,p.cx,bump]

theorem execute (h : Entry w l e x) : Cert w l 20 x (Post w l x.ram) :=
  (patch h).bind (k := 16) fun _ p =>
  (resetLengths h p).bind (k := 8) (finish h)

end Kernel.Proofs.Direct.PrepCert.ScanSetup
