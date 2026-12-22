import Kernel.Proofs.ProcessOutExecMapPlan
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.VmProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.HighCert (FTrackLS execKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem mapJournal {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop}
    (h : Registry.PC.Avoid.OtherCert Exec.Page.kept n x Q) :
    FTrackLS w C D J execKeep n x Q := by
  induction h with
  | done q => exact .done q
  | issue site ip g av _ ih =>
    refine .issue site.1.original.site site.1.skip site.2 site.1.original.stable ip g ?_ ih
    rintro q p v mem ((k | mac | flag) | file)
    · exact (av q).2 p v mem (.inl k)
    · exact ((av q).1 p v mem).1 mac
    · exact ((av q).1 p v mem).2 flag
    · exact (av q).2 p v mem (.inr file)

theorem mapFrame [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {t : Nat} {a d : PlatformState} {o : StepObs}
    {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (hw : valid w) (hit : SlotModel.HighCert.TickS C execKeep D J w e sig t a d o) :
    WithMetadata (SlotModel.HighCert.TickS C SlotModel.HighCert.physKeep D J w e sig) t a d o := by
  obtain ⟨⟨⟨tr,⟨⟨priv,avoid⟩,rest⟩,slot⟩,ctrl⟩,rx⟩ := hit
  have narrow : SlotModel.HighCert.StoresAvoid SlotModel.HighCert.physKeep e sig t a :=
    fun p v mem hp => avoid p v mem (.inl hp)
  refine ⟨?_,SlotModel.Selected.execMapFrame hw tr avoid⟩
  exact ⟨⟨⟨tr,⟨⟨priv,narrow⟩,rest⟩,slot⟩,ctrl⟩,rx⟩

end Kernel.Proofs.Direct.ProcessOutside.VmProof

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

copy_replay Kernel.Proofs.OutsideVMMap [
  Kernel.Proofs.Registry.PC.MapJournal.kept => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.kept,
  Kernel.Proofs.Registry.PC.MapJournal.stackAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.stackAvoid,
  Kernel.Proofs.Registry.PC.MapJournal.mapCountAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.mapCountAvoid,
  Kernel.Proofs.Registry.PC.MapJournal.countAvoidAny => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.countAvoidAny,
  Kernel.Proofs.Registry.PC.MapJournal.cellAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.cellAvoid,
  Kernel.Proofs.Direct.SlotModel.HighCert.physKeep => Kernel.Proofs.Direct.SlotModel.HighCert.execKeep,
  Kernel.Proofs.Direct.SlotModel.HighCert.physKeep_high => Kernel.Proofs.Direct.SlotModel.HighCert.execKeep_high,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.ofMapJournal => Kernel.Proofs.Direct.ProcessOutside.VmProof.mapJournal
] in
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapHugePhys
