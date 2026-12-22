import Kernel.Proofs.PrepCertEntryRange
import Kernel.Proofs.PrepCertEntryWindows
import Kernel.Proofs.PrepCertLoader
import Kernel.Proofs.PrepRamKeep

namespace Kernel.Proofs.Direct.PrepCert.Entry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}
variable {hw : Hardware} {original m : Ram} {s t : GrubBoot.State}

theorem front (hl : l.Valid w e x.ram) (bank : Bank x.ram) (ip : x.pc = 0x20a4d0)
    (sp : x.regs[4] = 0x123fff8) (di : x.regs[7] = 0x2badb002) (si : x.regs[6] = l.info) :
    Cert w l 26 x (Check l (stack l x) 0x20a655) :=
  (guards hl ip sp di si).bind (k := 17) fun _ g =>
  (pushes hl bank g).bind (k := 8) fun _ p =>
  (base hl p).bind (k := 4) fun _ b => endpoints bank b

theorem Cursor.post (h : Cursor l (stack l x) 0x20a533 y) (bank : Bank x.ram)
    (ret : memLoad x.ram 0x123fff8 64 = 0x20034b) : Post l x.ram y ∧ Saved x y.ram := by
  have frame : Frame PrepMap.OutsideStack x.ram y.ram := h.ram.symm ▸ stack_frame l x
  have present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome :=
    h.ram.symm ▸ stack_present l x
  exact ⟨⟨⟨h.ip,h.sp,h.bp,h.r15,h.si,h.ax,h.ram.symm ▸ stack_stored l x,
      fun p hp => present p (bank p hp),(PrepMap.caller_ret frame).trans ret⟩,frame,present⟩,
    h.ram.symm ▸ stack_saved l x⟩

theorem strong (hl : l.Valid w e x.ram) (bank : Bank x.ram) (ip : x.pc = 0x20a4d0)
    (sp : x.regs[4] = 0x123fff8) (di : x.regs[7] = 0x2badb002) (si : x.regs[6] = l.info)
    (ret : memLoad x.ram 0x123fff8 64 = 0x20034b) :
    ∃ n, Cert w l n x (fun z => Post l x.ram z ∧ Saved x z.ram) := by
  obtain ⟨k,suffix⟩ := windows (l := l) w (LoaderSpan.info_ok hl).1
  exact ⟨26+k,(front hl bank ip sp di si).bind fun _ h =>
    (suffix h).weaken fun _ result => result.post bank ret⟩

theorem cert (hl : l.Valid w e x.ram) (bank : Bank x.ram) (ip : x.pc = 0x20a4d0)
    (sp : x.regs[4] = 0x123fff8) (di : x.regs[7] = 0x2badb002) (si : x.regs[6] = l.info)
    (ret : memLoad x.ram 0x123fff8 64 = 0x20034b) :
    ∃ n, Cert w l n x (Post l x.ram) := by
  obtain ⟨n,c⟩ := strong hl bank ip sp di si ret
  exact ⟨n,c.weaken fun _ h => h.1⟩

end Kernel.Proofs.Direct.PrepCert.Entry
