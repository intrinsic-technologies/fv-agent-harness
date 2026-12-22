import Kernel.Proofs.PrepCertEntryPush

namespace Kernel.Proofs.Direct.PrepCert.Entry
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Check (l : Loader) (m : Ram) (pc : Addr) (x : View) :=
  Cursor l m pc x ∧ x.regs[1] = 1

variable {l : Loader} {w : InitialWorld} {m : Ram} {x : View} {b : Bool}

theorem low (h : Check l m 0x20a655 x)
    (take : condHolds 2 (cmpSpec (l.info.setWidth 32) 0x9dfcd) = b) :
    Cert w l 2 x (Check l m (if b then 0x20a52b else 0x20a661)) := by
  apply Cert.atPc h.1.ip
  prep_step ip20a655 with [PrepMap.cmpImm32,h.1.si]
  prep_jcc_near ip20a65b to 0x20a52b else 0x20a661
  rw [StatusFlags.ofRFLAGS_store]
  erw [take]
  exact .done ⟨⟨rfl,h.1.sp,h.1.bp,h.1.r15,h.1.si,h.1.ax,h.1.ram⟩,h.2⟩

theorem middle (h : Check l m 0x20a661 x)
    (take : condHolds 2 (cmpSpec ((l.info+0xfffffffffff00000).setWidth 32) 0xfffcd) = b) :
    Cert w l 3 x (Check l m (if b then 0x20a52b else 0x20a673)) := by
  apply Cert.atPc h.1.ip
  prep_step ip20a661 with [PrepMap.lea32,leaSpec,h.1.si]
  prep_step ip20a667 with [PrepMap.cmpImm32,narrow]
  prep_jcc_near ip20a66d to 0x20a52b else 0x20a673
  rw [StatusFlags.ofRFLAGS_store]
  erw [take]
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,h.1.ram⟩,?_⟩
  all_goals prep_regs [h.1.sp,h.1.bp,h.1.r15,h.1.si,h.1.ax,h.2]

theorem splitUpper (h : Check l m 0x20a673 x)
    (take : condHolds 7 (cmpSpec (l.info.setWidth 32) 0x11fffcc) = b) :
    Cert w l 2 x (Check l m (if b then 0x20a688 else 0x20a67b)) := by
  apply Cert.atPc h.1.ip
  prep_step ip20a673 with [PrepMap.cmpImm32,h.1.si]
  refine Cert.jcc ip20a679 0x20a688 0x20a67b (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store]
  erw [take]
  exact .done ⟨⟨rfl,h.1.sp,h.1.bp,h.1.r15,h.1.si,h.1.ax,h.1.ram⟩,h.2⟩

theorem aboveImage (h : Check l m 0x20a67b x)
    (take : condHolds 3 (cmpSpec l.info 0x62b000) = true) :
    Cert w l 2 x (Check l m 0x20a52b) := by
  apply Cert.atPc h.1.ip
  prep_step ip20a67b with [h.1.r15]
  prep_jcc_near ip20a682 to 0x20a52b else 0x20a688
  rw [StatusFlags.ofRFLAGS_store]
  erw [take]
  exact .done ⟨⟨rfl,h.1.sp,h.1.bp,h.1.r15,h.1.si,h.1.ax,h.1.ram⟩,h.2⟩

theorem upper (h : Check l m 0x20a688 x)
    (take : condHolds 3 (cmpSpec (l.info.setWidth 32) 0x21a00000) = true) :
    Cert w l 4 x (Check l m 0x20a52b) := by
  apply Cert.atPc h.1.ip
  prep_step ip20a688
  prep_step ip20a68a with [PrepMap.cmpImm32,h.1.si]
  prep_step ip20a690 with [Form.setByte,PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  erw [take]
  prep_jmp_near ip20a693 to 0x20a52b
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,h.1.ram⟩,?_⟩
  all_goals first | rfl | prep_regs [h.1.sp,h.1.bp,h.1.r15,h.1.si,h.1.ax]
  decide +kernel

theorem accept (h : Check l m 0x20a52b x) :
    Cert w l 2 x (Cursor l m 0x20a533) := by
  apply Cert.atPc h.1.ip
  prep_step ip20a52b with [PrepMap.test32,h.2]
  prep_jcc_near ip20a52d to 0x20aad8 else 0x20a533
  rw [StatusFlags.ofRFLAGS_store]
  exact .done ⟨rfl,h.1.sp,h.1.bp,h.1.r15,h.1.si,h.1.ax,h.1.ram⟩

theorem windows (w : InitialWorld) (safe : SafeSpan ⟨l.info,52⟩) :
    ∃ n, ∀ {m x}, Check l m 0x20a655 x → Cert w l n x (Cursor l m 0x20a533) := by
  rcases PrepMap.info_windows safe with a | ⟨a,b | ⟨b,⟨c,d⟩ | ⟨c,d⟩⟩⟩
  · exact ⟨4,fun h => (low h a).bind (k := 2) fun _ u => accept u⟩
  · exact ⟨7,fun h => (low h a).bind (k := 5) fun _ u =>
      (middle u b).bind (k := 2) fun _ v => accept v⟩
  · exact ⟨11,fun h => (low h a).bind (k := 9) fun _ u =>
      (middle u b).bind (k := 6) fun _ v =>
      (splitUpper v c).bind (k := 4) fun _ z =>
      (aboveImage z d).bind (k := 2) fun _ q => accept q⟩
  · exact ⟨13,fun h => (low h a).bind (k := 11) fun _ u =>
      (middle u b).bind (k := 8) fun _ v =>
      (splitUpper v c).bind (k := 6) fun _ z =>
      (upper z d).bind (k := 2) fun _ q => accept q⟩

end Kernel.Proofs.Direct.PrepCert.Entry
