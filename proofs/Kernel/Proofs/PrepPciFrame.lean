import Kernel.Proofs.PrepPciFrameSites

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x : View} {rs : Regs} {key : Addr}

theorem enter_pci (ip : x.pc = 0x20ae3b) (sp : x.sp = 0x123fef0) (back : Low x.ram) :
    PrepCert.Cert w l 7 x (fun y => y.pc = 0x20b10b ∧ y.sp = 0x123fec0 ∧
      y.ram = pciStack x.ram x.regs) := by
  refine call_pci.cert (slotAddr := 0x123fee8) (by unfold inText; decide) ip
    (by rw [sp]; rfl) (by decide) (by decide) back ?_
  prep_step ip20b100
  · exact PrepRam.stack_store (LoaderSpan.backed_store back _ _) (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20b101
  prep_step ip20b104
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    iterate 2 apply LoaderSpan.backed_store
    exact back
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20b106
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    iterate 3 apply LoaderSpan.backed_store
    exact back
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20b108
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    iterate 4 apply LoaderSpan.backed_store
    exact back
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20b10a
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    iterate 5 apply LoaderSpan.backed_store
    exact back
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  refine .done ⟨rfl,?_,rfl⟩
  prep_regs []

theorem return_pci (ip : x.pc = 0x20b6cd) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (saved : Saved rs x.ram) :
    PrepCert.Cert w l 7 x (fun y => y.pc = 0x20ae40 ∧ y.sp = 0x123fef0 ∧
      y.regs[5] = rs[5] ∧ y.regs[0] = (x.regs[3].setWidth 32).setWidth 64 ∧ y.ram = x.ram) := by
  change x.regs[4] = 0x123fec0 at sp
  apply PrepCert.Cert.atPc ip
  prep_step ip20b6cd
  prep_step ip20b6cf with [sp]
  · exact PrepRam.stack_read back (by decide) (by decide)
  prep_step ip20b6d0
  · exact PrepRam.stack_read back (by decide) (by decide)
  prep_step ip20b6d2
  · exact PrepRam.stack_read back (by decide) (by decide)
  prep_step ip20b6d4
  · exact PrepRam.stack_read back (by decide) (by decide)
  prep_step ip20b6d6
  · exact PrepRam.stack_read back (by decide) (by decide)
  refine PrepCert.Cert.retTo ip20b6d7 0x20ae40 (by unfold inText; decide) rfl ?_ ?_
    (.done ⟨rfl,?_,?_,?_,rfl⟩)
  · prep_regs []
    exact PrepRam.stack_read back (by decide) (by decide)
  · prep_regs []
    exact saved.ret
  · prep_regs []
  · prep_regs []
    exact saved.bp
  · prep_regs []

theorem caller (ip : x.pc = 0x20ae40) (sp : x.sp = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (back : Low x.ram) (load : memLoad x.ram 0x123ffa0 64 = key) :
    PrepCert.Cert w l 4 x (fun y => y.sp = 0x123fef0 ∧ y.regs[0] = key ∧ y.ram = x.ram ∧
      (x.regs[0] = 1 → y.pc = 0x20aad8) ∧ (x.regs[0] = 0 → y.pc = 0x20ae4e)) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20ae40
  prep_step ip20ae42 with [bp]
  · exact PrepRam.stack_read back (by decide) (by decide)
  let r := (Vector.set x.regs 1 ((x.regs[0].setWidth 32).setWidth 64)).set 0
    (memLoad x.ram 0x123ffa0 64)
  change PrepCert.Cert w l 2 ⟨0x20ae46,r,x.flags,x.ram⟩ _
  refine PrepCert.Cert.issue ip20ae46 rfl trivial fun q => ⟨by change inText 0x20ae48; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20ae48,r,(testSpec (oracleBit q.oracle) (r[1].setWidth 32)
    (r[1].setWidth 32)).store x.flags,x.ram⟩ _
  refine PrepCert.Cert.jccNear ip20ae48 0x20aad8 0x20ae4e rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,?_,rfl,?_,?_⟩)
  · change r[4] = _
    simpa [r] using (show x.regs[4] = _ from sp)
  · change r[0] = _
    simp [r]
    exact load
  · intro yes
    have ecx : r[1].setWidth 32 = 1 := by simp [r,yes]
    simp only [StatusFlags.ofRFLAGS_store,ecx]
    rfl
  · intro no
    have ecx : r[1].setWidth 32 = 0 := by simp [r,no]
    simp only [StatusFlags.ofRFLAGS_store,ecx]
    rfl

end Kernel.Proofs.Direct.PrepPci
