import Kernel.Proofs.ProcessFilesRenameBody
import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessFilesMkdirDelta

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun
open SlotModel.FsRun.Paths (pathScratch callerUid)
open SlotModel.FsRun.Rename (OldCall NewCall OldResolved Resolved)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h a c d : PlatformState} {i : Fin 16} {j n k l t v va : Nat} {ip : Addr}
  {x y z : View} {rs : ProcessRun.Regs} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem renameScratch (call : OldCall i rs m x) (mt : Matches x y) :
    Frame (fun p => Inputs p ∧ ¬ pathScratch p) m y.ram := by
  refine (call.scratch mt).mono ?_
  intro p hp
  refine ⟨hp.1,?_⟩
  have out := hp.2
  unfold pathScratch Window at out
  unfold FamilyFiles.Scratch Window
  omega

theorem renameLookupSlots (hw : valid w)
    (lookup : Resolve.CallResult w e sig k a 0x123fe20 0x204ae6 v c)
    (steps : Span e sig (SlotModel.KernelChecked w e sig) v c t d) :
    Frame (c6iMetalLayout.slotRange i).contains a.cpu.external d.cpu.external := by
  obtain ⟨_,u,copy,walk⟩ := lookup.route
  let region := (c6iMetalLayout.slotRange i).contains
  have first : Frame region a.cpu.external u.cpu.external := by
    refine copy.fold (fun _ q => Frame region a.cpu.external q.cpu.external) (.refl _) ?_
    intro l p q _ prev _ hit
    have step := hit.1.1
    have avoid : SlotModel.SysTransition.StoresAvoid region e sig l p := by
      intro addr val mem hp
      have outside := SlotModel.NanoTime.slot_outside hw i addr hp
      exact step.trace.journal mem outside.2 outside.1.1
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
    exact prev.trans (fr.trans (device_frame_on step.edge ret step.trace.dma
      (SlotModel.SysTransition.trace_bar step.trace)
      (fun _ hp nic => RunSecurity.nic_outside_slot hw nic i hp)))
  have rest := (walk.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ hit => hit.1.kernel).trans steps
  exact rest.fold (fun _ q => Frame region a.cpu.external q.cpu.external) first
    fun _ _ _ _ prev _ op => prev.trans
      ((SlotModel.ClockRow.checkedOutside op).mono (SlotModel.NanoTime.slot_outside hw i))

theorem renameNewSource (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (arr : Arrived w e sig b j i ip 15 l h)
    (pre : Span e sig (SlotModel.KernelChecked w e sig) l h k a)
    (lookup : Resolve.CallResult w e sig k a 0x123fe20 0x204ae6 v c)
    (steps : Span e sig (SlotModel.KernelChecked w e sig) v c t d)
    (old : OldResolved i (view h).regs (view h).ram y)
    (new : NewCall i (view h).regs y.ram x) (matchNew : Matches x (view d)) :
    ProcessPath.Source (traceWith e sig b j) d i va := by
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) h.cpu.external d.cpu.external := by
    refine old.frame.trans ((new.frame.mono ?_).trans (matchNew.mem.mono fun _ hp => hp.1))
    intro p hp hit
    apply hp.2
    left
    unfold Window at hit ⊢
    omega
  have records : Frame FsRun.Records h.cpu.external d.cpu.external := by
    refine fr.mono ?_
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold pathScratch Window
    unfold FsRun.Records at hp
    omega
  refine ⟨?_,?_,?_⟩
  · have headers : Frame FsRun.Metadata (traceWith e sig b j).cpu.external d.cpu.external :=
      (arr.scalar.tables.mono fun _ hp => .inl hp).trans
        (records.mono fun _ hp => FsRun.TableBytes.records (.inl hp))
    exact MetaAgree.of_agreeOn (FsRun.metadata_agreement headers) (by simp [ramfsInvSupport])
  · have area : Inside FsRun.Records (fieldAddr i 724) 4 := by
      unfold Inside
      rw [field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by unfold FsRun.Records; omega⟩
    exact ((records.load (n := 32) area).trans
      (arr.pathField (off := 724) (by decide) (by decide))).symm
  · have slots := (arr.pathSlots ent call pre).trans (renameLookupSlots ent.here.boot.1 lookup steps)
    have tables := arr.pathTables fr
    have tree := ent.src.user.cpu.ready.slot.focus.tree
    intro data bytes k hk
    obtain ⟨wr,p,hit,value⟩ := bytes k hk
    refine ⟨wr,p,?_,(slots p (userByteAddress_in_slot hit)).trans value⟩
    have walk : walkUserVa d.cpu.external (c6iMetalLayout.slotPml4 i) (va+k) =
        walkUserVa (traceWith e sig b j).cpu.external (c6iMetalLayout.slotPml4 i) (va+k) :=
      tree.holds.walk_frame tables _ _ _ _
    unfold userByteAddress
    rw [walk]
    exact hit

omit [Kernel.Proofs.NetworkConfig] in
theorem renameOldWord (new : NewCall i rs y.ram x) (mt : Matches x (view d))
    (post : ProcessPath.Post d i 0x123fe20 0x204b09 z) :
    memLoad z.ram 0x123fee4 32 = memLoad y.ram 0x123fee4 32 := by
  have keep : Frame (Window 0x123fee4 4) y.ram z.ram := by
    refine (new.frame.mono ?_).trans ((mt.mem.mono ?_).trans (post.linked.frame.mono ?_))
    · intro p hp
      unfold Window at *
      omega
    · intro p hp
      unfold Window at hp
      exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
    · intro p hp
      unfold Window at hp
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [mt.regs,new.path,new.name,new.dir,new.ino]
      unfold Window
      simp only [BitVec.reduceToNat]
      omega
  exact keep.load (n := 32) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

theorem renameUid (arr : Arrived w e sig b j i ip 15 l h)
    (resolved : Resolved i (view h).regs (view h).ram z) :
    (callerUid i z.ram).toNat =
      (Transport.procField ProcessView.link (traceWith e sig b j) i ProcessView.link.procUidOff).toNat := by
  have role : Inside (fun p => Inputs p ∧ RunGuardCold.Fresh.BodyKeep p) (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),.inl (by omega)⟩
  exact congrArg BitVec.toNat ((resolved.effect.effect.keep.load (n := 32) role).trans
    ((arr.pathField (off := 700) (by decide) (by decide)).trans
      (ProcessRun.field_load _ i (off := 700) (by decide))))

end Kernel.Proofs.Direct.ProcessFiles
