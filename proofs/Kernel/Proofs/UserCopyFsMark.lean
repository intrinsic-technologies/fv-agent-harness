import Kernel.Proofs.UserCopyOtherReplay
import Kernel.Proofs.FamilyFilesLeaf

namespace Kernel.Proofs.Direct.CopyGuard.Fs
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.SysTransition
open SlotModel.SysTransition.Driver.Framed (fromGuard)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192

def Mark (pc : Addr) (op : Form) : Prop := History.Site pc op ∧ Away pc

theorem stamp (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310) = false) (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (other : (pc == 0x205b90 || pc == 0x208280 || pc == 0x205970 || pc == 0x205db0) = false) :
    Mark pc op := ⟨History.stamp pc op site ok mx,away_of_test other⟩

abbrev Proof := Direct.LoaderBoundary.AvoidCert Driver.Framed.Protected Mark

variable {n : Nat} {x : View} {Q : View → Prop}

theorem fileLeaf (proof : Proof n x Q) : LeafCert HistKept n x Q := by
  have sub : ∀ p, Widen HistKept p → Driver.Framed.Protected p := by
    rintro p (hist|extra)
    · exact .inl (.inl hist)
    rcases fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

end Kernel.Proofs.Direct.CopyGuard.Fs
