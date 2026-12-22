import Kernel.Proofs.FamilyFilesDentsExit
import Kernel.Proofs.FamilyFilesStatReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd TickOf)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.FsRun (TableBytes ChannelEdge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a c : PlatformState} {i : Fin 16} {l k t j : Nat} {n : BitVec 16} {o : StepObs}

abbrev DentsLeaf := Direct.NetRun.DenialVisit.Leaf DentsProtected

theorem dentsPaired (hw : valid w) (s : DentsLeaf w e sig k a c o) :
    RunGuardCold.StrongParkTick w e sig b k a c o := by
  obtain ⟨strong,guard⟩ := Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s
  have fr : Frame TableBytes a.cpu.external c.cpu.external :=
    s.1.1.frame.mono fun _ hp => .inl (.inr hp)
  have edge : ChannelEdge a c := by
    refine ⟨s.1.2,?_⟩
    intro q
    have area := TableBytes.pipe ⟨q.val,by omega⟩
    exact LoaderSpan.word32 fr _ fun j hj => area.byte j (by omega)
  exact ⟨⟨strong.1.1,strong.1.2,Direct.ProcessRun.RoleStep.frame (s.1.1.frame.mono Widen.roles),
    s.1.2,guard,edge⟩,strong.2⟩

theorem dentsSegment (rd : SlotModel.Ready w e a) (endRd : SlotModel.Ready w e c)
    (kc : KernelState c) (kp : Kept a c) (dk : DataKept a c) (mx : c.cpu.MXCSR = a.cpu.MXCSR)
    (path : Span e sig (DentsLeaf w e sig) k a t c) :
    SegEnd w e sig b k a t c ∧ Frame DentsProtected (view a).ram (view c).ram := by
  have steps : Span e sig (KernelChecked w e sig) k a t c :=
    path.map fun _ _ _ _ _ s => s.1.1.kernel
  have back : Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    path.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge s p hp =>
        HighCert.replayPresent edge s.1.1.kernel.replays p (prev p hp)
  exact ⟨⟨path.map fun _ _ _ _ _ s => .inr (.inr (dentsPaired rd.world s)),endRd,kc,kp,dk,back,
    UserRun.TableFrame.block steps,fun old => KernelChecked.memory steps rd endRd kp old,
    fun old => old.block steps,fun v => by rw [mx]; exact v⟩,
    path.fold (fun _ z => Frame DentsProtected (view a).ram (view z).ram) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.1.1.frame.mono fun _ hp => .inl hp)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
