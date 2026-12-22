import Kernel.Proofs.ProcessFileRegularCountPark
import Kernel.Proofs.ProcessOutScheduleChoiceSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (WaitingScan ParkLanding)
open SlotModel.FaultDispatch (SavedStep RestorePoint)
open SlotModel.SysTransition (procWord FastResult CanResume)
open SlotModel.Schedule (stateWord Restored Popped flagsRam)
open Assembly.Slice (PeerReply PeerStatus)
open ProcessOutside.ScheduleProof (Away)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i : Fin 16} {k l m d : Nat} {ret ip sp : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem restoredBoth {u v : View} (r : Restored i ret u v) : both u.ram → both v.ram := by
  apply stableBoth
  apply r.frame.mono
  intro p hp
  have := inside hp
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Window Schedule.stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  rcases hp with (inode | ⟨t,row⟩ | ⟨t,cwd⟩) | ⟨t,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; by_cases h : t.val < i.val <;> omega
  unfold Window at state; by_cases h : t.val < i.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem iretBoth {c z : View} (r : Restored i ret (view x) c)
    (pop : Popped (flagsRam c.ram) z) (entered : Schedule.UserReturn.Entered i z ip sp y)
    (old : both x.cpu.external) : both y.cpu.external := by
  apply readBoth (entered.frame.mono fun _ hp => hp.input)
  refine readBoth ?_ (restoredBoth r old)
  rw [pop.ram]
  unfold flagsRam
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold FsRun.Records at hp
  omega

private theorem fastBoth (hw : valid w) (out : FastResult w x i ret (view x) y)
    (old : both x.cpu.external) : both y.cpu.external := by
  obtain ⟨_,rest,fr⟩ := out.copied hw
  exact readBoth (fr.mono fun _ hp => hp.input) (restoredBoth rest old)

omit [Kernel.Proofs.NetworkConfig] in
private theorem atNext (away : Away e sig b k l) (lo : k ≤ d) (hi : d ≤ l)
    (act : traceWith e sig b d = y) (user : y.cpu.CPL = 3) :
    traceWith e sig b l = y := by
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact act
  exact (away d lo lt (by rw [act]; exact user)).elim

theorem landingBoth (p : ParkLanding w e sig b i ret k x)
    (le : k ≤ l) (away : Away e sig b k l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    (both x.cpu.external → both (traceWith e sig b l).cpu.external) ∨ InvalidReply i x := by
  cases (p.peers i (.inl p.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans p.run) (by decide)
  | fresh run ctx lo hi =>
    obtain ⟨d,c,low,high,atC,out,entered,_⟩ := ProcessSwitch.freshLanding p ctx lo hi le user
    rw [atNext away (by omega : k ≤ d) high atC entered.ready.slot.user.cpl]
    obtain ⟨_,_,_,_,_,_,restore,pop,_,_,land,_⟩ := out
    exact .inl (iretBoth restore pop land.entered)
  | saved run reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,high,atC,_,out,entered,_⟩ :=
        ProcessSwitch.savedLanding (p.saved reply) ok le user
      rw [atNext away (by omega : k ≤ d) high atC entered.ready.slot.user.cpl]
      exact .inl (fastBoth p.boot.1 out)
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

theorem trapLandingBoth (p : RestorePoint w e sig b m a i ret k x)
    (h : WaitingScan w e sig b m a none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord x.cpu.external i = 1) (status : PeerStatus x.cpu.external i)
    (le : k ≤ l) (away : Away e sig b k l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    (both x.cpu.external → both (traceWith e sig b l).cpu.external) ∨ InvalidReply i x := by
  cases status with
  | blocked wait _ _ => exact absurd (wait.symm.trans run) (by decide)
  | fresh _ ctx lo hi =>
    obtain ⟨d,c,low,high,atC,out⟩ := ProcessSwitch.freshTrapLanding p h allowed ctx lo hi le user
    rw [atNext away (by omega : k ≤ d) high atC out.atUser.ready.slot.user.cpl]
    obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩ := out
    exact .inl (iretBoth restore pop entered)
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · obtain ⟨d,c,low,high,_,atC,out,entered⟩ := ProcessSwitch.byUser
        (savedPlan reply p h allowed ok) (fun hit => (SavedStep.guarded h.boot.1 hit).priv)
        p.actual p.covered le user
      rw [atNext away (by omega : k ≤ d) high atC entered.ready.slot.user.cpl]
      exact .inl (fastBoth h.boot.1 out)
    exact .inr ⟨reply,ok⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
