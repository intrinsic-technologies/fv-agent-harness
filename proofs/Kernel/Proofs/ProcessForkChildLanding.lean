import Kernel.Proofs.ProcessForkChildSaved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch
open SlotModel.FaultDispatch (RestorePoint SavedStep)
open SlotModel.SysTransition (IssuedAt procWord FastResult CanResume)
open ProcessView (User Away Registers)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {p q : Fin 16} {j t k l m d : Nat} {ip ret : Addr}
  {u : Option (Fin 16)}

structure ChildStop (s : TraceStates) (q : Fin 16) (t l : Nat) : Prop where
  user : User s l q
  away : Away s q t l
  live : ∀ d, t ≤ d → d ≤ l → Transport.live ProcessRun.lm (s d) q

private theorem childRestore (old : ChildSaved (traceWith e sig b) j q x)
    (point : RestorePoint w e sig b m z q ret k x)
    (scan : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ok : CanResume q x.cpu.external) :
    Resume.PlanCost e sig (SavedStep w e sig q (procWord q x.cpu.external 19)) 153 k x
      (fun r a => FastResult w x q ret (view x) a ∧ UserRun.AtUser w sig r q a) := by
  have loaded := point.reached.loaded
  rcases loaded.ctx.ss with kss | ⟨_,null⟩
  · have sel : SlotModel.Trap.Selected w e q x :=
      ⟨loaded.ctx.ready,loaded.ctx.segments,loaded.ctx.system,loaded.ctx.image,loaded.root,
        point.reached.memory,loaded.ctx.busOff⟩
    have ks : SlotModel.KernelState x := ⟨.inl loaded.ctx.cs,kss,loaded.ctx.data⟩
    have plan := ReturnLog.savedAtFiltered (k := k) (sig := sig) (sel.toSlot ks)
      scan.boot.2.1 (loaded.reloadReturn allowed point.word old.mode ok)
      loaded.ordinary point.reached.mxcsr point.prior point.reached.gdt
    exact plan.map fun _ _ _ _ _ hit =>
      .inr (.inr (ReturnLog.Saved.record scan.boot.1 hit))
  have plan := loaded.savedNullReturn (l := k) (sig := sig) scan.boot.2.1 allowed point.word
    old.mode ok point.reached.memory point.reached.mxcsr point.prior point.reached.gdt null
  exact plan.map fun _ _ _ _ _ hit => SlotModel.FaultDispatch.SavedPhys.typed hit.phys

def ChildLanding (s : TraceStates) (q : Fin 16) (j l : Nat) (x : PlatformState) : Prop :=
  Registers s j l ∧ (s l).cpu.GPR[0] = 0 ∧ FetchClear (s l) ∧
    Frame (UserState.Reads q) x.cpu.external (s l).cpu.external

private theorem childArrived (stop : ChildStop (traceWith e sig b) q t l)
    (issue : IssuedAt w e (traceWith e sig b) j p ip)
    (saved : ChildSaved (traceWith e sig b) j q z)
    (lo : t < d) (hi : d ≤ l) (actual : traceWith e sig b d = y)
    (out : FastResult w z q ret (view z) y) (cpu : UserRun.AtUser w sig d q y)
    (clear : FetchClear y) (fr : Frame (UserState.Reads q) x.cpu.external y.cpu.external) :
    ChildLanding (traceWith e sig b) q j l x := by
  have eq : d = l := by
    apply (Nat.eq_or_lt_of_le hi).resolve_right
    intro early
    apply stop.away d lo early
    unfold User
    rw [actual]
    exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
  subst d
  subst y
  obtain ⟨regs,ax⟩ := saved.registers issue out
  exact ⟨regs,ax,clear,fr⟩

theorem ChildSaved.chosen (old : ChildSaved (traceWith e sig b) j q x)
    (issue : IssuedAt w e (traceWith e sig b) j p ip)
    (stop : ChildStop (traceWith e sig b) q t l) (lo : t ≤ k) (hi : k ≤ l)
    (facts : ParkFacts w e sig b u ret false k x) (pick : ParkChoice q ret (view x)) :
    ChildLanding (traceWith e sig b) q j l x := by
  have user := stop.user.1
  rcases facts.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,a,c,ka,al,path,inst⟩ :=
      installByUser facts kernel (allowed.imp_right And.right) pick old.state hi user
    have saved : ChildSaved (traceWith e sig b) j q c :=
      old.frame (inst.frame.mono fun _ hp => SlotModel.Schedule.ChangeBytes.held o hp.held)
    have answer := inst.landing.saved ⟨saved.mode,_,_,saved.words⟩
    have ok : CanResume q c.cpu.external := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨r,ar,rl,dead⟩ :=
        ProcessSwitch.rejected inst.landing answer bad (Nat.le_of_lt al) user
      exact dead (stop.live r (by omega) (by omega))
    obtain ⟨r,y,ar,rl,actual,steps,out,cpu,clear⟩ :=
      savedLanding answer ok (Nat.le_of_lt al) user
    have typed := steps.map (Q := SavedStep w e sig q (procWord q c.cpu.external 19))
      fun _ _ _ _ _ hit => .inr (.inr hit)
    exact childArrived stop issue saved (by omega) rl actual out cpu clear
      ((inst.reads path q).trans (savedReads facts.boot.1 typed out q))
  obtain ⟨m,z,a,c,km,ma,al,scan,run,point,kept⟩ :=
    trapInstallByUser facts allowed ctx pick old.state hi user
  have saved : ChildSaved (traceWith e sig b) j q c :=
    old.frame ((kept.peer q).held.mono fun _ hp => hp.held)
  have ok : CanResume q c.cpu.external := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨r,ar,rl,dead⟩ := trapRejected point scan allowed run saved.mode bad
      (Nat.le_of_lt al) user
    exact dead (stop.live r (by omega) (by omega))
  obtain ⟨r,y,ar,rl,path,actual,out,cpu⟩ := ProcessSwitch.byUser (childRestore saved point scan allowed ok)
    (fun hit => (SavedStep.guarded facts.boot.1 hit).priv) point.actual point.covered
    (Nat.le_of_lt al) user
  have clear := savedClear path point.reached.loaded.ctx.ready.core.priv cpu.ready.slot.user.cpl
  exact childArrived stop issue saved (by omega) rl actual out cpu clear
    ((kept.reads q).trans (savedReads facts.boot.1 path out q))

end Kernel.Proofs.Direct.ProcessFiles
