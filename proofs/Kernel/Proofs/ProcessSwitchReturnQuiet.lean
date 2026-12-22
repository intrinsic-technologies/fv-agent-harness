import Kernel.Proofs.ProcessSwitchPeerLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (WaitingScan ParkLanding freshTrapReturnReturn freshReturnFacts)
open SlotModel.FaultDispatch (SavedStep RestorePoint)
open SlotModel.SysTransition (procWord FastResult CanResume)
open SlotModel.Schedule (stateWord FreshStep)
open Assembly.Slice (PeerReply PeerStatus)
open RunService (QuietCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x : PlatformState} {i : Fin 16} {k l m : Nat} {ret : Addr}

theorem landing (p : ParkLanding w e sig b i ret k x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    NoDoorbell e sig b k l ∨ InvalidReply i x := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  cases (p.peers i (.inl p.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans p.run) (by decide)
  | fresh _ ctx lo hi =>
    obtain ⟨d,c,low,_,atC,out,entered,_⟩ := freshLanding p ctx lo hi le user
    obtain ⟨_,_,_,_,start,_,_,_,_,last,_⟩ := out
    have path := (start.map (Q := FreshStep w e sig) fun _ _ _ _ _ s => .inl s).trans
      (last.map fun _ _ _ _ _ s => .inr s)
    exact .inl (untilUser (k := d) (ofSpan path (fun s => (QuietCpu.fresh s).empty) atX cov)
      (by omega) (by rw [atC]; exact entered.ready.slot.user.cpl))
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,_,atC,path,_,entered,_⟩ := savedLanding (p.saved reply) ok le user
      exact .inl (untilUser (k := d) (ofSpan path (fun s => (s.guarded p.boot.1).empty) atX cov)
        (by omega) (by rw [atC]; exact entered.ready.slot.user.cpl))
    exact .inr ⟨reply,ok⟩

private theorem savedPlan (s : PeerReply x.cpu.external i)
    (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ok : CanResume i x.cpu.external) :
    Resume.PlanCost e sig (SavedStep w e sig i (procWord i x.cpu.external 19)) 153 k x
      (fun t y => FastResult w x i ret (view x) y ∧ UserRun.AtUser w sig t i y) := by
  have loaded := p.reached.loaded
  rcases loaded.ctx.ss with kss | ⟨_,null⟩
  · have sel : SlotModel.Trap.Selected w e i x :=
      ⟨loaded.ctx.ready,loaded.ctx.segments,loaded.ctx.system,loaded.ctx.image,loaded.root,
        p.reached.memory,loaded.ctx.busOff⟩
    have ks : SlotModel.KernelState x := ⟨.inl loaded.ctx.cs,kss,loaded.ctx.data⟩
    have plan := RunGuardCold.ReturnLog.savedAtFiltered (k := k) (sig := sig)
      (sel.toSlot ks) h.boot.2.1 (loaded.reloadReturn allowed p.word s.mode ok)
      loaded.ordinary p.reached.mxcsr p.prior p.reached.gdt
    exact plan.map fun _ _ _ _ _ hit =>
      .inr (.inr (RunGuardCold.ReturnLog.Saved.record h.boot.1 hit))
  have plan := loaded.savedNullReturn (l := k) (sig := sig) h.boot.2.1 allowed p.word s.mode ok
    p.reached.memory p.reached.mxcsr p.prior p.reached.gdt null
  exact plan.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.SavedPhys.typed hit.phys

theorem trapLanding (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord x.cpu.external i = 1) (status : PeerStatus x.cpu.external i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    NoDoorbell e sig b k l ∨ InvalidReply i x := by
  cases status with
  | blocked wait _ _ => exact absurd (wait.symm.trans run) (by decide)
  | fresh _ ctx lo hi =>
    have plan := freshTrapReturnReturn (l := k) (sig := sig) h.boot.2.1 p.reached.loaded
      p.reached.memory p.reached.mxcsr p.reached.gdt p.word allowed ctx lo hi
    have checked := plan.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge tick =>
      (freshReturnFacts.check (b := b) h.boot.1 edge tick).2
    obtain ⟨d,c,low,_,path,atC,out⟩ := byUser checked (fun s => s.priv) p.actual p.covered le user
    exact .inl (untilUser (k := d) (ofSpan path (fun s => s.empty) p.actual p.covered)
      (by omega) (by rw [atC]; exact out.atUser.ready.slot.user.cpl))
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,_,path,atC,_,entered⟩ := byUser (savedPlan reply p h allowed ok)
        (fun hit => (SavedStep.guarded h.boot.1 hit).priv) p.actual p.covered le user
      exact .inl (untilUser (k := d)
        (ofSpan path (fun s => (SavedStep.guarded h.boot.1 s).empty) p.actual p.covered)
        (by omega) (by rw [atC]; exact entered.ready.slot.user.cpl))
    exact .inr ⟨reply,ok⟩

end Kernel.Proofs.Direct.ProcessSwitch.NoDoorbell
