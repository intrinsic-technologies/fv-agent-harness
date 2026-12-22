import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.ScheduleRunParkFresh
import Kernel.Proofs.SysTransitionParkPending

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.NetRun.Denial (Pending PendingAll PendingKept)
open SlotModel.Schedule (stateWord roundSlot ChangeBytes wakeRam wake_outside WakeOutside
  retryWrite retry_rax Rechecked FreshVisit RestartVisit FreshStep
  IdlePoll OutsideScan scanTop ScanWords)
open SlotModel.SysTransition (raxCell rax_nat procWord)
open SlotModel.FaultDispatch (RetryRestoredAt idle_scan)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open SlotModel.ProcessRun.Orphan (frame_live)
open Schedule (Logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z c : PlatformState} {u : Option (Fin 16)} {ret r entry sp : Addr}
  {k j l m first n t d : Nat} {idle flag : Bool} {v i : Fin 16}

theorem ParkHandler.pending (h : ParkHandler w e sig b u ret idle first n flag k x j a) :
    PendingAll x.cpu.external a.cpu.external :=
  PendingAll.park (h.outside.mono fun _ hp => ParkOutside.dispatch idle hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem parkChangePending {src dst : Ram} (fr : Frame (ChangeBytes i) src dst) :
    PendingAll src dst :=
  PendingAll.ofFrame (fun _ _ hp => ChangeBytes.held i hp) fr

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkWake.raxPending {src dst : Ram} (wait : stateWord src v = 2)
    (saved : Frame Inputs (memStore src (raxCell v) r) dst) :
    PendingAll src dst := by
  intro q run old
  have ne : q ≠ v := by
    rintro rfl
    rw [run] at wait
    contradiction
  apply old.held
  have ra := rax_nat v
  refine Frame.trans (Frame.afterWrite src (raxCell v) r (.refl _) (by omega) ?_)
    (saved.mono fun _ hp => hp.input)
  exact fun _ hp lo hi => (WakeOutside.held ne hp).2.1 ⟨lo,hi⟩

theorem ParkFacts.retryRaxPending (h : ParkFacts w e sig b u ret false k x)
    (hit : Rechecked idle first n ret 0x2085e3 (view x))
    (wait : stateWord x.cpu.external (roundSlot first n) = 2) :
    Resume.PlanCost e sig (ParkWake.Tick w e sig) 1 k x (fun l y =>
      Span e sig (ParkWake.Tick w e sig) k x l y ∧ k + 1 ≤ l ∧
      y.cpu.RIP = 0x2085ea ∧
      Frame Inputs (memStore x.cpu.external (raxCell (roundSlot first n)) x.cpu.GPR[0])
        y.cpu.external ∧ PendingAll x.cpu.external y.cpu.external) := by
  have save := SlotModel.Trap.followMxControl (k := k)
    (SlotModel.Trap.handler (sig := sig) h.boot.2.1) h.ready h.back h.segments
    (fun _ hp => Inputs.stable h.boot.1 (Registry.PC.Journal.kept_input hp))
    (retry_rax hit.pc hit.off) (.refl _)
  apply (save.map (Q := ParkWake.Tick w e sig)
    fun _ _ _ _ _ step => ParkWake.journal step).history.weaken
  rintro l y ⟨path,len,_,_,_,_,_,_,_,_,⟨pc,_,ram⟩,mt⟩
  have saved := mt.mem
  rw [ram] at saved
  exact ⟨path,len,mt.pc.trans pc,saved,ParkWake.raxPending wait saved⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkWake.pending {src dst : Ram} (fr : Frame Inputs
    (if retryWrite src v r then wakeRam src v r else src) dst) :
    PendingAll src dst := by
  split at fr
  · rename_i write
    intro q run old
    have ne : q ≠ v := by
      rintro rfl
      have wait := write.1
      rw [run] at wait
      contradiction
    exact old.peer (ParkWake.other (wake_outside fr) ne)
  exact PendingAll.ofFrame (fun _ _ hp => hp.input) fr

theorem ParkHandler.pendingThroughWake
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y)
    (done : RetryRestoredAt w e idle first n ret flag u y z)
    (fr : Frame Inputs (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
      wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
      c.cpu.external) :
    PendingAll x.cpu.external c.cpu.external := by
  have dispatch : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have restore : Frame ParkOutside y.cpu.external z.cpu.external :=
    done.frame.mono fun _ hp => ParkOutside.retry idle hp
  intro q run old
  have atHandler := (ParkOutside.state dispatch q).trans run
  have live : Transport.live ProcessRun.lm a q :=
    (frame_live (c := a) (.refl _) q).mpr (.inl atHandler)
  have atReturn : stateWord y.cpu.external q = 1 :=
    (out.preserved q live).state.trans atHandler
  have atCheck := (ParkOutside.state restore q).trans atReturn
  exact ParkWake.pending fr q atCheck (PendingAll.park restore q atReturn
    (out.pending q atHandler (h.pending q run old)))

end Kernel.Proofs.Direct.RunGuardCold
