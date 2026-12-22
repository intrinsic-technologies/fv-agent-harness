import Kernel.Proofs.VisitTokenEntry
import Kernel.Proofs.SysTransitionTokenTrap
import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyClockPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck WithRx TameKcS costCarry)
open SysTransition.Token (Log Outcome)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {i l : Nat} {o : StepObs} {x : View}

abbrev Precise (x : View) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  HighCert.TrapSecure (fun _ => False) (Log x) w e sig

theorem userStep (hit : Precise x w e sig i a c o) :
    HighCert.TrapSecure (fun _ => False) (RandomRun.UserWrite 0) w e sig i a c o := by
  cases hit with
  | pause t => exact .pause t
  | @issue _ _ _ _ y pc op step live =>
    obtain ⟨t,issued,svc⟩ := step.bus
    have origin : HighCert.Origin (fun _ => False) (RandomRun.UserWrite 0) y pc op := by
      cases step.site with
      | direct s => exact .direct s
      | memory s log => exact .memory s fun sm p v atP off => Log.user (log sm p v atP off)
      | dma s log => exact .dma s fun sm p v atP off => Log.user (log sm p v atP off)
    exact .issue (x := y) (pc := pc) (op := op)
      ⟨step.ready,step.clear,origin,step.ip,step.same,step.guard,t,
       ⟨issued.uniform,issued.allowed,fun p v atP off => Log.user (issued.recorded p v atP off),
        issued.raw⟩,svc⟩ live

abbrev BodyCheck (x : View) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  CodeCheck (fun _ => False) (Log x) w e sig
    (WithRx (TameKcS ((0 : Fin 16) ≠ 0) Keep (fun _ => False) (Log x) w e sig))

theorem eraseLog (hit : BodyCheck x w e sig i a c o) : BodyTick w e sig i a c o :=
  ⟨⟨⟨userStep hit.1.1.1,hit.1.1.2⟩,⟨hit.1.2.1.1,fun ne => (ne rfl).elim⟩,hit.1.2.2⟩,hit.2⟩

/-- Keep one trace for memory framing, the user-copy certificate and the exact byte proof. -/
structure BodyStep (x : View) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  checked : RandomRow.RootTick 0 w e sig i a c o
  metadata : Frame Direct.FsRun.Metadata a.cpu.external c.cpu.external
  stores : Precise x w e sig i a c o
  site : CopyGuard.Caller.handler 0 e sig i a

theorem bodyPlan (hw : valid w) (he : EnvValid c6iMetalLayout e) (base : PlatformState)
    (inp : EntryInputs w e c) (root : c.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (hm : restricted w c.cpu.external) :
    ∃ n, Resume.PlanCost e sig (fun t a d o => BodyStep (view c) w e sig t a d o ∧
      StrongParkTick w e sig base t a d o) n l c (fun j d =>
        (Span e sig (BodyStep (view c) w e sig) l c j d ∧ l+n ≤ j ∧
          ((HighCert.TrapResult (fun _ => False) w e c (Outcome (view c)) d ∧
            Direct.SysTransition.kernelCode d.cpu.CS) ∧ d.cpu.CR3 = c6iMetalLayout.slotPml4 0)) ∧
        restricted w d.cpu.external) := by
  obtain ⟨n,cert⟩ := SysTransition.Token.totalTrapWith (e := e) (sig := sig)
    (J := Log (view c)) hw inp.entry inp.memory keep_free keep_low (fun _ _ hit => hit)
  have path : CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler 0) e sig
      (BodyCheck (view c) w e sig) n l c
      (fun _ d => HighCert.TrapResult (fun _ => False) w e c (Outcome (view c)) d ∧
        Direct.SysTransition.kernelCode d.cpu.CS) := by
    refine CopyGuard.Caller.PlanCost.weaken
      (SysTransition.Token.followCodeUK (I := fun _ _ => True) cert root
        (Trap.handler he) inp.ready inp.segments (.refl _) (.refl _)
        (fun p v hit => RandomRun.protects hw 0 p v (Log.user hit))
        Direct.HighCert.Policy.none trivial (fun p => SysTransition.TameKcS.pause p
          fun _ hp => keep_nmi hp) inp.cs (CopyGuard.Caller.trap (Trap.handler he))) ?_
    exact fun h => ⟨h.1.2,h.2⟩
  have carried := costCarry (X := fun _ a _ _ => a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (H := fun _ a => a.cpu.CR3 = c6iMetalLayout.slotPml4 0) path root
    (fun _ chk cur => ⟨cur,(CodeCheck.control chk.1).1.kept.root.trans cur⟩)
  have joined := Resume.PlanCost.map (Q := BodyStep (view c) w e sig) carried fun _ _ _ _ _ h =>
    let check := widen hw (eraseLog h.1.1)
    ⟨⟨check.1,h.2⟩,check.2,(CodeCheck.control h.1.1).1,h.1.2⟩
  exact ⟨n,SysTransition.PipeEffects.pairedPlan (T := BodyStep (view c) w e sig) base joined
    (fun h => h.checked.1.widen h.checked.2) hm hw RandomRow.userWrite_dma (RandomRow.userWrite_nic hw)⟩

end Kernel.Proofs.Direct.SlotModel.TokenRow
