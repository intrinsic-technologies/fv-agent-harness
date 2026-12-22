import Kernel.Proofs.ProcessSwitchImagePath
import Kernel.Proofs.ProcessSwitchImagePathDirectory
import Kernel.Proofs.ProcessSwitchOpen
import Kernel.Proofs.ProcessRunCallReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Path
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (PidStep)
open SlotModel.FsRun.FamilyFiles (OutStep)
open SlotModel.FsRun.Resolve (CopyTickS)
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.HighCert (KernelTrace TrapSecure)
open SlotModel.UserCopy.Bulk (slotStores)
open RunGuardCold.Fresh (HistKept)
open NetRun.DenialVisit (Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {i v : Fin 16} {o : StepObs}

inductive Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  | pid : PidStep w e sig k a c o → Step w e sig i k a c o
  | files : SlotModel.KernelChecked w e sig k a c o →
      Frame Registry.fileBytes a.cpu.external c.cpu.external → Step w e sig i k a c o
  | release : Leaf ReleaseAll w e sig k a c o → Step w e sig i k a c o
  | offset : SlotModel.FsRun.FamilyFiles.DentsLeaf w e sig k a c o → Step w e sig i k a c o
  | resolve : CopyTickS w e sig k a c o → Step w e sig i k a c o
  | output : OutStep w e sig i k a c o → Step w e sig i k a c o
  | cwd : SlotModel.VisitGetcwd.CopyTick w e sig i k a c o → Step w e sig i k a c o

theorem Step.history (h : Registry.PC.Avoid.Step HistKept w e sig k a c o) :
    Step w e sig i k a c o :=
  .files h.1.kernel (h.1.frame.mono fun _ hp => .inr hp)

theorem Step.leaf (h : Leaf HistKept w e sig k a c o) : Step w e sig i k a c o :=
  .history (SlotModel.FsRun.FamilyFiles.leafHistory h)

theorem Step.answer
    (h : Leaf SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF w e sig k a c o) :
    Step w e sig i k a c o :=
  .history (SlotModel.FsRun.FamilyFiles.VisitStatPath.leafHistoryF h)

theorem Step.body (h : SlotModel.FsRun.Paths.BodyTick w e sig b k a c o) :
    Step w e sig i k a c o := by
  rcases h.1 with copy | walk
  · exact .resolve copy
  exact .files walk.1.1.kernel (walk.1.1.frame.mono fun _ hp => .inl (.inr hp))

theorem Step.row (h : SlotModel.FsRun.VisitChmod.RowStep w e sig b k a c o) :
    Step w e sig i k a c o :=
  h.2.elim (fun s => .leaf s) (fun s => .body s)

theorem Step.openFile (h : SlotModel.FsRun.SysOpen.OpenPhys w e sig b k a c o) :
    Step w e sig i k a c o := by
  rcases h.1 with leaf | rel | resolve
  · exact .leaf leaf
  · exact .release rel
  exact Step.body (b := b) ⟨resolve,h.2⟩

theorem Step.stat (h : SlotModel.FsRun.FamilyFiles.VisitStatPath.VStatTick w e sig i b k a c o) :
    Step w e sig i k a c o := by
  rcases h.1 with leaf | resolve | copy
  · exact .leaf leaf
  · exact Step.body (b := b) ⟨resolve,h.2⟩
  exact .output copy.1

theorem Step.directory (h : SlotModel.FsRun.FamilyFiles.DirectoryTick i w e sig b k a c o) :
    Step w e sig i k a c o := by
  rcases h.1 with leaf | update | copy
  · exact .leaf leaf
  · exact .offset update
  exact .output copy.1

theorem Step.getcwd (h : SlotModel.VisitGetcwd.BodyTick w e sig b i k a c o) :
    Step w e sig i k a c o :=
  h.elim (fun s => .leaf s) (fun s => .cwd s.1.1)

theorem Step.priv (hw : valid w) (s : Step w e sig i k a c o) : a.cpu.CPL = 0 := by
  cases s with
  | pid h => exact (h.guarded hw).priv
  | files h _ => exact h.priv.1
  | release h => exact h.1.1.kernel.priv.1
  | offset h => exact h.1.1.kernel.priv.1
  | resolve h => exact h.1.1.1.1.priv.1
  | output h => exact h.1.1.1.priv.1
  | cwd h => exact (SlotModel.SysTransition.CodeCheck.control h).1.priv.1

private def Region (v : Fin 16) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange v).contains p ∨ (DescriptorTables c6iMetalLayout).contains p

private theorem kernelRegion (hw : valid w) (s : SlotModel.KernelChecked w e sig k a c o) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  have exit : SlotModel.ExitStep w e sig v 0 k a c o := .inl s
  rintro p (slot | desc)
  · exact exit.slot hw v p slot
  exact (UserRun.TableFrame.kernel s).fields p desc

variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

private def Outside (v : Fin 16) (J : Addr → UInt8 → Prop) : Prop :=
  ∀ p, (c6iMetalLayout.slotRange v).contains p → ∀ x, ¬ J p x

omit [Kernel.Proofs.NetworkConfig] in
private theorem outside (ne : v ≠ i) : Outside v (slotStores true i) := by
  rintro p hp _ ⟨_,hi⟩
  have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint v i ne
  unfold PhysRange.disjoint at dis
  unfold PhysRange.contains at hp hi
  omega

private theorem copy (hw : valid w) (ok : Outside v J) (h : KernelTrace D J w e sig k a c o) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  have avoid : SlotModel.SysTransition.StoresAvoid (c6iMetalLayout.slotRange v).contains
      e sig k a := by
    intro p x mem hp
    have safe := SlotModel.NanoTime.slot_outside hw v p hp
    exact ok p hp x (h.trace.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,cpu⟩ := RunService.cpu_frame h.replays avoid
  have fr := cpu.trans (device_frame_on h.edge ret h.trace.dma
    (SlotModel.SysTransition.trace_bar h.trace) fun _ hp nic =>
      RunSecurity.nic_outside_slot hw nic v hp)
  rintro p (slot | desc)
  · exact fr p slot
  exact h.descriptors.fields p desc

private theorem trap (hw : valid w) (ok : Outside v J) (h : TrapSecure D J w e sig k a c o) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  have avoid : SlotModel.SysTransition.StoresAvoid (c6iMetalLayout.slotRange v).contains
      e sig k a := by
    intro p x mem hp
    have safe := SlotModel.NanoTime.slot_outside hw v p hp
    exact ok p hp x (h.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,cpu⟩ := RunService.cpu_frame h.replays avoid
  have fr := cpu.trans (device_frame_on h.edge ret h.dma
    (SlotModel.SysTransition.trap_bar h) fun _ hp nic =>
      RunSecurity.nic_outside_slot hw nic v hp)
  rintro p (slot | desc)
  · exact fr p slot
  have tables : UserRun.TableFrame a c := h.descriptors
  exact tables.fields p desc

private theorem Step.region (hw : valid w) (ne : v ≠ i) (s : Step w e sig i k a c o) :
    Frame (Region v) a.cpu.external c.cpu.external := by
  cases s with
  | pid h =>
    rcases h.dispatch with db | kern
    · exact (SlotModel.ProcessRun.debug_reads db v).mono fun _ hp =>
        Or.elim hp Or.inl fun desc => .inr (.inr desc)
    exact kernelRegion hw kern
  | files h _ => exact kernelRegion hw h
  | release h => exact kernelRegion hw h.1.1.kernel
  | offset h => exact kernelRegion hw h.1.1.kernel
  | resolve h => exact copy (J := fun _ _ => False) hw (fun _ _ _ impossible => impossible) h.1.1.1.1
  | output h => exact copy hw (outside ne) h.1.1.1
  | cwd h => exact trap hw (outside ne) (SlotModel.SysTransition.CodeCheck.control h).1

theorem reads {j l : Nat} (entry : NetRun.DenialVisit.PhysicalEntry
    NetRun.DenialVisit.LiveQueueVisits w e sig b j i)
    (path : Span e sig (Step w e sig i) (j+1) (traceWith e sig b (j+1)) l c)
    (ne : v ≠ i) (held : Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external c.cpu.external) :
    Frame (UserState.Reads v) (traceWith e sig b j).cpu.external c.cpu.external := by
  have first : Frame (Region v) (traceWith e sig b j).cpu.external
      (traceWith e sig b (j+1)).cpu.external :=
    (entry.log.peerReads ne).mono fun _ hp => Or.elim hp Or.inl fun desc => .inr (.inr desc)
  have frame := path.fold
    (fun _ z => Frame (Region v) (traceWith e sig b j).cpu.external z.cpu.external)
    first fun _ _ _ _ prev _ h => prev.trans (h.region entry.here.boot.1 ne)
  rintro p (slot | page | desc)
  · exact frame p (.inl slot)
  · exact held p (.inl page.1)
  exact frame p (.inr desc)

end Kernel.Proofs.Direct.ProcessSwitch.Path
