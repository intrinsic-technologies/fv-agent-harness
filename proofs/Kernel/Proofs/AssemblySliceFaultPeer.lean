import Kernel.Proofs.AssemblySliceFaultDecision
import Kernel.Proofs.UserFaultSavedFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser PeerImage PeerStatus PeerReply)
open SlotModel.Schedule (stateWord modeAddr mode_nat OutsideScan)
open SlotModel.SysTransition (SavedFrame)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c d u z : PlatformState} {k cost j l n t : Nat} {i v : Fin 16}
  {p : Addr} {m r : Ram}

namespace SlotModel.FaultDispatch

def SurvivorBytes (v : Fin 16) (p : Addr) : Prop :=
  RoleLoader.ContextRegion v p ∨ ProcessRun.Orphan.identity v p

omit [Kernel.Proofs.NetworkConfig] in
theorem SurvivorBytes.bounds (hp : SurvivorBytes v p) :
    Window (0x20d210 + 912*v.val) 696 p ∨
    Window (0x20d210 + 912*v.val + 716) 4 p ∨
    Window (0x20d210 + 912*v.val + 728) 16 p := by
  unfold SurvivorBytes RoleLoader.ContextRegion RoleLoader.SavedRegion
    ProcessRun.Orphan.identity Window at hp
  rw [RoleLoader.proc_nat] at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SurvivorBytes.outside (hp : SurvivorBytes v p) : OutsideScan p := by
  have h := hp.bounds
  unfold Window at h
  exact ⟨Workspace.input (.inl ⟨by omega,by omega⟩),by unfold Window; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SurvivorBytes.image (fr : Frame (SurvivorBytes v) m r)
    (old : PeerImage m v) : PeerImage r v := by
  apply old.frame
  apply fr.mono
  rintro p (saved | fx)
  · exact .inl (.inl saved)
  · exact .inl (.inr (.inl fx))

omit [Kernel.Proofs.NetworkConfig] in
theorem SurvivorBytes.reply (fr : Frame (SurvivorBytes v) m r)
    (old : PeerReply m v) : PeerReply r v := by
  obtain ⟨orig,value,ans⟩ := old.words
  refine ⟨(fr.load (a := modeAddr v) (n := 32) ?_).trans old.mode,orig,value,
    preserveAnswer (fr.mono fun _ hp => .inl (.inl hp)) ans⟩
  change Inside (SurvivorBytes v) (modeAddr v) 4
  unfold Inside
  rw [mode_nat]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  left; right; right
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SurvivorBytes.status (fr : Frame (SurvivorBytes v) m r)
    (old : PeerStatus m v) : PeerStatus r v := by
  have eq : stateWord r v = stateWord m v :=
    ProcessRun.Orphan.identity_state (t := v) (fr.mono fun _ hp => .inr hp)
  cases old with
  | fresh live ctx low high =>
    exact .fresh (eq.trans live) (ctx.frame (fr.mono fun _ hp => .inl hp)) low high
  | saved live words => exact .saved (eq.trans live) (SurvivorBytes.reply fr words)
  | blocked wait words retry =>
    refine .blocked (eq.trans wait) (SurvivorBytes.reply fr words) (retry.frame (fr.mono ?_))
    intro p hp
    left; left; left
    unfold SavedFrame Window at hp
    rw [Direct.Schedule.procTF_nat] at hp
    unfold Window
    rw [RoleLoader.proc_nat]
    omega

theorem AtOrphan.survivorFrame {irq : Int} {hv : Hardware irq}
    (h : AtOrphan w e sig k x y i irq hv l c j d) (v : Fin 16) :
    Frame (SurvivorBytes v) x.cpu.external d.cpu.external := by
  have ha : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  obtain ⟨_,rel,clean⟩ := h.out.cleanup
  obtain ⟨_,run,mt⟩ := rel.release
  refine Frame.trans (h.entry.records.mono ?_) (Frame.trans ((run.frame ha).mono ?_)
    (Frame.trans (mt.mem.mono fun _ hp => hp.outside.1) ((clean.table ha).mono ?_)))
  all_goals
    intro p hp
    have h' := hp.bounds
    unfold Window at h'
  · unfold records
    omega
  · unfold ProcessRun.releaseFixed FsRecovery.Close.OutsideTable Window
    simp only [BitVec.reduceToNat]
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · unfold Window
    rw [UserMap.count_nat]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SurvivorBytes.orphans (code : BitVec 32) (ne : v ≠ i)
    (live : ProcessRun.Orphan.state m v ≠ 3) :
    Frame (SurvivorBytes v) m (ProcessRun.Orphan.result m i code) := by
  rintro p (ctx | id)
  · apply ProcessRun.Orphan.result_fixed
    unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at ctx
    rw [RoleLoader.proc_nat] at ctx
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  · exact ProcessRun.Orphan.result_peer code ne.symm live p id

theorem AfterScan.survivorFrame {code : BitVec 32}
    (out : AfterScan w e sig i code j d n u t z) (ne : v ≠ i)
    (live : ProcessRun.Orphan.state d.cpu.external v ≠ 3) :
    Frame (SurvivorBytes v) d.cpu.external z.cpu.external := by
  refine (SurvivorBytes.orphans code ne live).trans (out.recordsFrame.mono ?_)
  intro p hp
  have h := hp.bounds
  unfold Window at h
  unfold records
  omega

end SlotModel.FaultDispatch

namespace RunGuardCold
open SlotModel.FaultDispatch (SurvivorBytes)

theorem FaultPick.survivorFrame (h : FaultPick w e sig b k x y i cost t z)
    (ne : v ≠ i) (live : Transport.live ProcessRun.lm x v) :
    Frame (SurvivorBytes v) x.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,out,_⟩ := h.history
  have fr := orphan.survivorFrame v
  refine fr.trans (out.survivorFrame ne ?_)
  rw [SlotModel.ProcessRun.Orphan.identity_state (t := v) (fr.mono fun _ hp => .inr hp)]
  rcases (SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) v).mp live with one | two
  · rw [one]; decide
  · rw [two]; decide

theorem FaultDecision.survivorFrame (h : FaultDecision w e sig b k x y i cost t c)
    (ne : v ≠ i) (live : Transport.live ProcessRun.lm x v) :
    Frame (SurvivorBytes v) x.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,round,_,_,_,exit⟩ := h.history
  obtain ⟨_,_,_,pick,_,_,_,_,_,_,fr⟩ := round.history
  exact (pick.survivorFrame ne live).trans
    ((fr.mono fun _ hp => hp.outside).trans (exit.frame.mono fun _ hp => hp.outside.1))

end RunGuardCold
end Kernel.Proofs.Direct
