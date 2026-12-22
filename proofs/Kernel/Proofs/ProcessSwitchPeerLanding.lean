import Kernel.Proofs.ProcessSwitchTrapSaved
import Kernel.Proofs.ProcessSwitchTrapFresh
import Kernel.Proofs.ProcessSwitchQuiet
import Kernel.Proofs.RoleLoaderFaultFreshPeers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (WaitingScan ParkLanding)
open SlotModel.FaultDispatch (SavedStep RestorePoint)
open SlotModel.SysTransition (procWord FastResult CanResume)
open SlotModel.Schedule (stateWord)
open Assembly.Slice (PeerFrame PeerReply PeerStatus)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i v : Fin 16} {k l m : Nat} {ret : Addr}

def PeerArrival (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (x : PlatformState) (l : Nat) : Prop :=
  ∃ d y, k < d ∧ d ≤ l ∧ traceWith e sig b d = y ∧ UserRun.AtUser w sig d i y ∧
    (∀ v, v ≠ i → PeerFrame v x.cpu.external y.cpu.external) ∧
    (∀ v, Frame (UserState.Reads v) x.cpu.external y.cpu.external)

def InvalidReply (i : Fin 16) (x : PlatformState) : Prop :=
  PeerReply x.cpu.external i ∧ ¬ CanResume i x.cpu.external

theorem peerLanding (p : ParkLanding w e sig b i ret k x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    PeerArrival w e sig b i k x l ∨ InvalidReply i x := by
  cases (p.peers i (.inl p.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans p.run) (by decide)
  | fresh run ctx lo hi =>
    obtain ⟨d,c,low,high,atC,out,entered,fr⟩ := freshLanding p ctx lo hi le user
    exact .inl ⟨d,c,by omega,high,atC,entered,fr,(Frames.transferVisit out).reads⟩
  | saved run reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,high,atC,path,out,entered,_⟩ := savedLanding (p.saved reply) ok le user
      have steps := path.map (Q := SavedStep w e sig i (procWord i x.cpu.external 19))
        fun _ _ _ _ _ tick => .inr (.inr tick)
      exact .inl ⟨d,c,by omega,high,atC,entered,fun _ ne => PeerFrame.fast p.boot.1 out ne,
        savedReads p.boot.1 steps out⟩
    exact .inr ⟨reply,ok⟩

private theorem peerRestorePlan (s : PeerReply x.cpu.external i)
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

theorem peerTrapLanding (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord x.cpu.external i = 1) (status : PeerStatus x.cpu.external i)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    PeerArrival w e sig b i k x l ∨ InvalidReply i x := by
  cases status with
  | blocked wait _ _ => exact absurd (wait.symm.trans run) (by decide)
  | fresh _ ctx lo hi =>
    obtain ⟨d,c,low,high,atC,out⟩ := freshTrapLanding p h allowed ctx lo hi le user
    exact .inl ⟨d,c,by omega,high,atC,out.atUser,fun _ ne => out.peerFrame (Ne.symm ne),
      (Frames.trapVisit h.boot.1 out).reads⟩
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,high,path,atC,out,entered⟩ := byUser (peerRestorePlan reply p h allowed ok)
        (fun hit => (SavedStep.guarded h.boot.1 hit).priv) p.actual p.covered le user
      exact .inl ⟨d,c,by omega,high,atC,entered,fun _ ne => PeerFrame.fast h.boot.1 out ne,
        savedReads h.boot.1 path out⟩
    exact .inr ⟨reply,ok⟩

end Kernel.Proofs.Direct.ProcessSwitch
