import Kernel.Proofs.FamilyFilesEntry
import Kernel.Proofs.FamilyFilesChmodTables
import Kernel.Proofs.FamilyFilesResolveEnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables TableBytes)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (toEntry HistKept)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip : Addr} {x y : View}

structure ResolveInputs (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  layout : Direct.UserMap.LayoutWords (view c).ram
  tree : UserState.Tree (view c).ram i
  back : UserRun.SlotBacked (view c).ram i
  slot : i ≠ 0
  cwd : (Resolve.cwd (view c).ram i).toNat < 256
  parents : ∀ p, p < 256 → (KernelObjects.Ramfs.inoParent (view c).ram p).toNat < 256

theorem resolveInputs
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (steps : Span e sig (KernelChecked w e sig) l h t c)
    (frame : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram (view c).ram)
    (rd : SlotModel.Ready w e c) : ResolveInputs w e i c := by
  have hw := ent.selected.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have path := (hist.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel).trans steps
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 path
  have first := toEntry fresh hd mt
  have before : Frame BootPT.area a.cpu.external h.cpu.external :=
    first.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have after : Frame BootPT.area h.cpu.external c.cpu.external :=
    (scratchKeep frame).mono fun _ hp => ⟨Direct.Inputs.tables hp,.inr (.inr (.inl hp))⟩
  have image := rd.image ent.selected.image (before.trans after)
  have rt : RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => hp.input)
  have records := scratchRecords frame
  have tabs : Frame TableBytes a.cpu.external c.cpu.external :=
    (first.mono fun _ hp => ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩).trans
      (records.mono fun _ hp => hp.records)
  have inv := rt.fields tabs fun p lo hi _ => rd.present p (Records.input ⟨by omega,by omega⟩)
  refine ⟨HighCert.Ready.ofImage rd image dma,io.data,image.slots i,io.slots i,entry.slot,?_,
    inv.boot.fs.parent⟩
  have area : Inside Records (fieldAddr i 724) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩
  change (memLoad (view c).ram (fieldAddr i 724) 32).toNat < 256
  rw [records.load (n := 32) area]
  exact entry.cwd

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
