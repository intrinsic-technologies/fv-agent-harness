import Kernel.Proofs.ChildCreatePark
import Kernel.Proofs.FsRunVisit

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (WaitingScan ParkLanding)
open SlotModel.FaultDispatch (SavedStep RestorePoint)
open SlotModel.SysTransition (procWord FastResult CanResume)
open SlotModel.Schedule (stateWord)
open Assembly.Slice (PeerReply PeerStatus)
open ProcessSwitch (freshLanding savedLanding freshTrapLanding byUser InvalidReply)
open FsRun (TableBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i : Fin 16} {k l m t : Nat} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem arrived (after : k ≤ t) (le : t ≤ l)
    (silent : ∀ u, k ≤ u → u < l → (traceWith e sig b u).cpu.CPL ≠ 3)
    (atY : traceWith e sig b t = y) (cpu : UserRun.AtUser w sig t i y)
    (fr : Frame TableBytes x.cpu.external y.cpu.external) :
    Frame TableBytes x.cpu.external (traceWith e sig b l).cpu.external := by
  have eq : t = l := (Nat.eq_or_lt_of_le le).resolve_right fun early =>
    silent t after early (by rw [atY]; exact cpu.ready.slot.user.cpl)
  rw [← eq,atY]
  exact fr

theorem landTables (p : ParkLanding w e sig b i ret k x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (silent : ∀ u, k ≤ u → u < l → (traceWith e sig b u).cpu.CPL ≠ 3) :
    Frame TableBytes x.cpu.external (traceWith e sig b l).cpu.external ∨ InvalidReply i x := by
  cases (p.peers i (.inl p.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans p.run) (by decide)
  | fresh run ctx lo hi =>
    obtain ⟨d,c,low,high,atC,out,entered,_⟩ := freshLanding p ctx lo hi le user
    obtain ⟨_,_,_,_,_,_,rest,pop,_,_,back,_⟩ := out
    exact .inl (arrived (by omega) high silent atC entered ((TableBytes.popped rest pop).trans
      (back.entered.frame.mono fun _ hp => hp.records.input)))
  | saved run reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,high,atC,_,out,entered,_⟩ := savedLanding (p.saved reply) ok le user
      exact .inl (arrived (by omega) high silent atC entered (TableBytes.resumed p.boot.1 out))
    exact .inr ⟨reply,ok⟩

private theorem savedTrap (s : PeerReply x.cpu.external i)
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

theorem trapLandTables (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord x.cpu.external i = 1) (status : PeerStatus x.cpu.external i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (silent : ∀ u, k ≤ u → u < l → (traceWith e sig b u).cpu.CPL ≠ 3) :
    Frame TableBytes x.cpu.external (traceWith e sig b l).cpu.external ∨ InvalidReply i x := by
  cases status with
  | blocked wait _ _ => exact absurd (wait.symm.trans run) (by decide)
  | fresh _ ctx lo hi =>
    obtain ⟨d,c,low,high,atC,out⟩ := freshTrapLanding p h allowed ctx lo hi le user
    have cpu := out.atUser
    obtain ⟨_,_,_,_,_,_,_,_,_,rest,pop,_,_,_,entered,_⟩ := out
    exact .inl (arrived (by omega) high silent atC cpu ((TableBytes.popped rest pop).trans
      (entered.frame.mono fun _ hp => hp.records.input)))
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,high,_,atC,out,entered⟩ := byUser (savedTrap reply p h allowed ok)
        (fun hit => (SavedStep.guarded h.boot.1 hit).priv) p.actual p.covered le user
      exact .inl (arrived (by omega) high silent atC entered (TableBytes.resumed h.boot.1 out))
    exact .inr ⟨reply,ok⟩

end Kernel.Proofs.Direct.ChildCreate
