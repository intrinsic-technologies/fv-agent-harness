import Kernel.Proofs.SysTransitionTokenReturn
import Kernel.Proofs.AssemblyDriverFramedRule
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.UserCopyDispatchRule
import Kernel.Proofs.ProcessFilesOther

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {pc : Addr} {op : Form} {n : Nat} {x : View} {Q : View → Prop}

theorem Mark.ok (h : Mark pc op) : (pc == 0x202310) = false := by
  have skip := h.skip
  simp only [Bool.or_eq_false_iff] at skip
  grind

theorem Mark.other (h : Mark pc op) : (pc == 0x205b90) = false := by
  have skip := h.skip
  simp only [Bool.or_eq_false_iff] at skip
  grind

theorem Mark.body (h : Mark pc op) : CopyGuard.Dispatch.BodySite pc op :=
  ⟨h.site,(Bool.or_eq_false_iff.mp h.skip).1,h.mx⟩

theorem Mark.before (h : Mark pc op) : ProcessFiles.Ordinary.OtherSite pc op :=
  ProcessFiles.Ordinary.markOther _ _ h.site h.ok h.mx
    (Bool.or_eq_false_iff.mpr ⟨h.other,(Bool.or_eq_false_iff.mp h.skip).2⟩)

theorem keptOutside (p : Addr) (hp : Registry.PC.Journal.kept p) : Outside p := by
  intro hit
  unfold Window at hit
  rcases hp with role|file
  · have := Registry.role_below role
    omega
  · have := Registry.file_bounds file
    omega

theorem driverOutside (p : Addr) (hp : Driver.Framed.Protected p) : Outside p := by
  rcases hp with (((base|file)|miss)|words)
  · exact loaderOutside _ base
  · exact keptOutside _ (.inr file)
  · have := miss.bounds
    unfold Outside Window
    omega
  · have := words.bounds
    unfold Outside Window
    omega

theorem Code.framed (c : Code n x Q) : Driver.Framed.Safe.Proof n x Q :=
  c.project driverOutside fun _ _ mark => NetRun.Pid.stamp _ _ mark.site mark.ok mark.mx mark.other

theorem Code.journal (c : Code n x Q) : Registry.PC.Journal.Cert n x Q :=
  c.project keptOutside fun _ _ mark => Registry.PC.Mx.mark _ _ mark.site mark.ok mark.mx

theorem Code.leaf (c : Code n x Q) : Registry.PC.PhysicalJournal.Cert n x Q := by
  refine c.project ?_ fun _ _ mark => Registry.PC.Avoid.markOther _ _ mark.site mark.ok mark.mx mark.other
  rintro p (kept|passive)
  · exact keptOutside _ kept
  · have := passive.bounds
    unfold Outside Window
    omega

theorem Code.body (c : Code n x Q) : CopyGuard.Dispatch.Proof n x Q := by
  refine c.project ?_ fun _ _ mark => mark.body
  rintro p (kept|off)
  · exact loaderOutside _ kept
  · unfold Outside Window
    omega

theorem Code.before (c : Code n x Q) : ProcessFiles.Ordinary.OtherCert Outside n x Q :=
  c.project (fun _ hp => hp) fun _ _ mark => mark.before

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
