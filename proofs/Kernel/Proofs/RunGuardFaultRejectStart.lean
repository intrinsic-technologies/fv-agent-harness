import Kernel.Proofs.RunGuardFaultRestoreFacts
import Kernel.Proofs.UserFaultSurvivorBad
import Kernel.Proofs.RunGuardFaultReject

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerImage PeerStatus UserResources)
open SlotModel.Schedule (stateWord owner mode_nat OutsideRestore resourceCleanup)
open SlotModel.SysTransition (AtBadExit BadStart slotNum badExitCost)
open SlotModel.FaultDispatch (Context FaultLoaded CleanupStep Resources restoreCurrent)
open SlotModel.FaultDispatch.PrepCleanup (RichStep)
open SlotModel.ProcessRun (ownsFp)
open Schedule (OutsideTF stackTF)
open ProcessRun (lm)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

structure TrapFailure (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (i : Fin 16) (ret : Addr) (l : Nat) (f : PlatformState)
    (m : Nat) (g : PlatformState) : Prop where
  src : RestoreFacts w e sig b l f
  loaded : ∃ fs, FaultLoaded w e i fs x f
  run : stateWord x.cpu.external i = 1
  prior : UserRun.Prior sig l f
  path : Span e sig (RichStep w e sig) l f m g
  bound : l + badExitCost i f.cpu.external ≤ m
  ctx : Context w e g
  root : g.cpu.CR3 = c6iMetalLayout.slotPml4 i
  keep : SlotModel.Kept f g
  data : SlotModel.DataKept f g
  out : ∃ y, AtBadExit i ret (view f) y ∧ SlotModel.Trap.Matches y (view g)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g d : PlatformState} {i : Fin 16} {ret : Addr} {l m q : Nat}

namespace TrapFailure
variable (h : TrapFailure w e sig b x i ret l f m g)
include h

theorem exit : BadStart i (view f) (view g) := by
  obtain ⟨_,load⟩ := h.loaded
  obtain ⟨_,bad,mt⟩ := h.out
  exact bad.start (restoreCurrent load.atRestore) mt.ordinary

theorem live : Transport.live lm f i := by
  obtain ⟨_,load⟩ := h.loaded
  have run : stateWord f.cpu.external i = 1 :=
    (restorePeerFrame (x := x) (f := f) load.frame i).state.trans h.run
  exact (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) i).mpr (.inl run)

theorem original (v : Fin 16) (active : Transport.live lm g v) : Transport.live lm f v := by
  have roles : Frame ProcessRun.RoleBytes f.cpu.external g.cpu.external :=
    h.exit.guards.mono fun _ hp => .inr hp
  exact (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) v).mpr
    ((SlotModel.ProcessRun.Orphan.frame_live (c := g) roles v).mp active)

theorem peers (v : Fin 16) (ne : v ≠ i) (active : Transport.live lm g v) :
    PeerImage g.cpu.external v ∧ PeerStatus g.cpu.external v := by
  obtain ⟨_,bad,mt⟩ := h.out
  obtain ⟨image,status⟩ := h.src.peers v (h.original v active)
  have roles : Frame ProcessRun.RoleBytes f.cpu.external g.cpu.external :=
    h.exit.guards.mono fun _ hp => .inr hp
  have same : stateWord g.cpu.external v = stateWord f.cpu.external v :=
    roles.load (n := 32) (ProcessRun.role_inside v (off := 688) (by decide) (by decide))
  exact survivorStatus ((rejectFrame bad mt.ordinary).mono fun _ hp => (survivorRegion ne hp).1)
    same image status

theorem decrease (s : TrapReaped w e sig i m g q d) : alive d < alive x := by
  obtain ⟨_,load⟩ := h.loaded
  apply s.decrease ((SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) i).mpr (.inl h.run))
  exact fun v active => (restorePeerFrame (x := x) (f := f) load.frame v).live (h.original v active)

theorem field : memLoad g.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i := by
  obtain ⟨_,bad,mt⟩ := h.out
  exact (rejectRoot bad mt.ordinary).trans (h.src.peers i h.live).1.root

theorem selected : SlotModel.Trap.Selected w e i g := by
  obtain ⟨_,load⟩ := h.loaded
  have trap := h.path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ step => step.1.1.1
  exact ⟨h.ctx.ready,h.ctx.segments,h.ctx.system,h.ctx.image,h.root,
    SlotModel.Trap.Checked.memory trap load.ctx.ready h.ctx.ready h.keep h.src.common.memory
      h.ctx.back,h.ctx.busOff⟩

theorem releaseInput : Resources i g.cpu.external := by
  obtain ⟨_,bad,mt⟩ := h.out
  have r := h.src.resources
  exact AnswerRestore.exitResources r.tables r.io.data r.root (r.cwd i h.live)
    bad mt.ordinary h.ctx.ready.present

theorem cleanup : Span e sig (CleanupStep w e sig) l f m g :=
  h.path.map fun _ _ _ _ _ hit => .trap hit.1.1.1

theorem resources : UserResources w g := by
  obtain ⟨_,bad,mt⟩ := h.out
  have frame := rejectFrame bad mt.ordinary
  have old := h.src.resources
  exact old.keep (old.tables.of_present (frame.mono fun _ hp => ⟨hp.records,hp.restore i⟩)
    h.ctx.ready.present) (resourceCleanup h.src.boot.1 old.io old.dma h.cleanup)
    (frame.mono fun _ hp => ⟨hp.records,hp.restore i⟩)

theorem driver : Frame RunService.DriverWord f.cpu.external g.cpu.external := by
  obtain ⟨_,bad,mt⟩ := h.out
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro p hp
  have range := hp.range
  have away : ¬ Window 0x123ff28 40 p := by unfold Window; omega
  exact (mt.ordinary.mem p hp.input).trans ((stack p away).trans (restore.frame p (hp.outside i)))

theorem owns : ownsFp g.cpu.external i = true := by
  obtain ⟨_,load⟩ := h.loaded
  obtain ⟨_,bad,mt⟩ := h.out
  have same : owner g.cpu.external = owner f.cpu.external := by
    apply (rejectFrame bad mt.ordinary).load (a := 0x20d1f8) (n := 32)
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    unfold FsRun.Records OutsideRestore OutsideTF stackTF Window
    rw [mode_nat]
    simp only [BitVec.reduceToNat] at *
    omega
  have word : memLoad g.cpu.external 0x20d1f8 32 = (slotNum i).setWidth 32 :=
    same.trans load.atRestore.owned
  have eq := (by decide +kernel : ∀ a : Fin 16,
    (slotNum a).setWidth 32 = (bump a.val).setWidth 32) i
  rw [ownsFp,word,eq]
  simp

end TrapFailure

end Kernel.Proofs.Direct.RunGuardCold
