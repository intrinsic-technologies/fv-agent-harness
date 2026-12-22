import Kernel.Proofs.ProcessOutScheduleLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.FaultDispatch (RestorePoint)
open SlotModel.Schedule (TrapFrame stateWord)
open SlotModel.SysTransition (CanResume Reloaded)
open Assembly.Slice (PeerReply PeerStatus)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z x : PlatformState} {k t n m : Nat} {i : Fin 16} {ip sp ret : Addr}
  {R : Relation}

def TableStep : Check := fun _ a c _ => Frame PositionBytes a.cpu.external c.cpu.external

theorem trapReturn (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) {Q : View → Prop}
    (cert : Return.Cert n (view x) Q)
    (pt : ∀ {v}, Q v → Frame BootPT.area x.cpu.external v.ram)
    (finish : ∀ {j a v}, SlotModel.FaultDispatch.Context w e a → SlotModel.Trap.Selected w e i a →
      UserAccess.OrdinaryData a.cpu → FxState.ValidMXCSR a.cpu.MXCSR → UserRun.Prior sig j a →
      WordAt a.cpu.external 0x1200018 0x00cf13000000ffff → Q v → Matches v (view a) →
      Resume.PlanCost e sig TableStep 1 j a (fun _ c => c.cpu.CPL = 3)) :
    Resume.PlanCost e sig TableStep (n+1) k x (fun _ c => c.cpu.CPL = 3) := by
  have loaded := p.reached.loaded
  have ctx := loaded.ctx
  have stable : ∀ q, Return.kept q → Resume.StableByte w q := fun q hp =>
    Inputs.stable h.boot.1 (hp.elim Registry.PC.Journal.kept_input (Return.input q))
  have plan := ScanLog.followTrap (k := k) (sig := sig) (SlotModel.Trap.handler h.boot.2.1)
    ctx.ready ctx.back ctx.segments stable (Return.filtered cert) (.refl _)
  have frameTick {l a c o} (tick : ScanLog.TrapTick Return.kept w e sig l a c o) :
      TableStep l a c o := by
    rintro q (tab | pool)
    · exact tick.control.1.1.1.2.2 q (positionKept tab)
    exact trapPool h.boot.1 tick.control.1.1.1.1 q pool
  refine (plan.history.map (Q := TableStep) (fun _ _ _ _ _ tick => frameTick tick)).bind (m := 1) ?_
  rintro j a ⟨path,_,ready,back,seg,keep,data,cache,mxa,y,out,mt⟩
  have frame := (pt out).trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
  have ctxA := ctx.transfer ready back keep data (cache.cs ctx.cs) (cache.stack ctx.ss) frame
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig)
    fun _ _ _ _ _ hit => hit.control.1.1.1.1
  have mem := SlotModel.Trap.Checked.memory steps ctx.ready ready keep p.reached.memory back
  have sel : SlotModel.Trap.Selected w e i a :=
    ⟨ready,seg,ctxA.system,ctxA.image,keep.root.trans loaded.root,mem,ctxA.busOff⟩
  have mx : FxState.ValidMXCSR a.cpu.MXCSR := by rw [mxa]; exact p.reached.mxcsr
  exact finish ctxA sel (data.ordinary loaded.ordinary) mx
    (SlotModel.Trap.Checked.priorBlock steps p.prior)
    ((SlotModel.Trap.Checked.tables steps).gdt p.reached.gdt) out mt

theorem trapSaved (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (s : PeerReply x.cpu.external i) (ok : CanResume i x.cpu.external) :
    Resume.PlanCost e sig TableStep 153 k x (fun _ c => c.cpu.CPL = 3) := by
  have loaded := p.reached.loaded
  have cert : Return.Cert 152 (view x) (Reloaded i ret (view x)) := by
    rcases allowed with rfl | rfl
    · exact Return.Checked.SlotModel.SysTransition.FaultSelection.reload
        (loaded.selection p.word s.mode) ok
    exact Return.Checked.SlotModel.SysTransition.FastSelection.reload
      (loaded.fastSelection p.word s.mode) ok
  refine trapReturn p h cert (fun out => out.tables) ?_
  intro j a v ctx sel ordinary mx prior gdt out mt
  rcases ctx.ss with kss | ⟨_,null⟩
  · have ks : SlotModel.KernelState a := ⟨.inl ctx.cs,kss,ctx.data⟩
    have last := SlotModel.SysTransition.returnUser (sel.toSlot ks) h.boot.2.1 out.ready
      mt ordinary mx prior gdt
    exact (last.map (Q := TableStep) fun _ _ _ _ _ hit =>
      positionStable h.boot.1 hit.1.1.stable).weaken fun hit => hit.2.ready.slot.user.cpl
  have sctx := Direct.SysTransition.FromTrap.Context.ofRoles ctx.cs null ctx.ready.core.stack
    ctx.nonCode ctx.flatStack ctx.data
  have last := Direct.SysTransition.FromTrap.sysretUserPhys h.boot.2.1 sel sctx out.ready
    mt ordinary mx prior gdt
  exact (last.map (Q := TableStep) fun _ _ _ _ _ hit =>
    positionStable h.boot.1 (RunGuardCold.SysretTick.stable hit.1)).weaken
      fun hit => hit.2.ready.slot.user.cpl

theorem trapFresh (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ctx : RoleLoader.Context x.cpu.external i ip sp) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47) :
    Resume.PlanCost e sig TableStep 157 k x (fun _ c => c.cpu.CPL = 3) := by
  have r := p.reached.loaded.atRestore
  have cert : Return.Cert 156 (view x) (TrapFrame i ret ip sp (view x)) := by
    rcases allowed with rfl | rfl
    · exact Return.Checked.SlotModel.Schedule.fault_fresh_return r.pc r.saved.off
        r.saved.tf r.sp p.word ctx lo hi
    exact Return.Checked.SlotModel.Schedule.restart_return r.pc r.saved.off
      r.saved.tf r.sp p.word ctx lo hi
  refine trapReturn p h cert (fun out => out.tables) ?_
  intro j a v ctxA sel ordinary mx _ gdt out mt
  obtain ⟨_,_,pop,stack,_⟩ := out
  have state : Schedule.UserReturn.ExitState a :=
    ⟨ctxA.segments,ctxA.data,ctxA.nonCode,ctxA.flatStack⟩
  have last := KeyHandoff.iretReturn (sig := sig) (k := j) h.boot.2.1 ctxA.ready state sel.root
    sel.system sel.image sel.memory sel.off ordinary mx gdt pop mt stack lo
  exact (last.map (Q := TableStep) fun _ _ _ _ _ hit =>
    positionStable h.boot.1 (KeyHandoff.IretReturn.stable hit)).weaken
      fun hit => hit.2.2.1.slot.user.cpl

theorem faultLanding (rules : RowRelation R) (tables : PositionLaw R)
    (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (run : stateWord x.cpu.external i = 1) (status : PeerStatus x.cpu.external i)
    (le : k ≤ t) (away : Away e sig b k t) : R (traceWith e sig b) k t ∨ InvalidReply i x := by
  cases status with
  | blocked wait _ _ => exact absurd (wait.symm.trans run) (by decide)
  | fresh _ ctx lo hi =>
    exact .inl (throughUser rules tables (trapFresh p h allowed ctx lo hi)
      p.actual p.covered le away (fun step => step) (fun hit => hit))
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · exact .inl (throughUser rules tables (trapSaved p h allowed reply ok)
        p.actual p.covered le away (fun step => step) (fun hit => hit))
    exact .inr ⟨reply,ok⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
