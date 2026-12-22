import Kernel.Proofs.RunGuardPhysicalReturnFiltered
import Kernel.Proofs.UserCopyNoPlan
import Kernel.Proofs.UserCopyScanPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold (AnswerRestore)
open RunGuardCold.ReturnLog (Final Saved Fresh TransferFrame TransferVisit journal sysret iret)
open Registry.PC.ReturnJournal (Extra)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelChecked Selected)
open SlotModel.SysTransition (ReturnChecked ExitRecord Reloaded FastResult procWord returnUser)
open SlotModel.Schedule (FreshStep Restored Popped flagsRam)
open Schedule (Logged)
open Schedule.UserReturn (IretCheck UserStack UserEntry)
open RunGuardCold.ScanLog (KernelTick)
open LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {b x a c : PlatformState} {o : StepObs} {ret ip sp f : Addr} {i : Fin 16}
  {P : Addr → Prop} {Q : View → Prop}

copy_other_replay Kernel.Proofs.CopyChecked [] in
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FaultSelection.reload
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fault_fresh_return
  Kernel.Proofs.Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.bad_sysret
  Kernel.Proofs.Registry.PC.ReturnJournal.badSelection

theorem finalOther {addr : Addr} (step : Final w e sig addr k a c o)
    (other : NoEntry addr) : NoEntry a.cpu.RIP := by
  rcases step.site with pc | pc
  · exact pc.symm ▸ other
  rw [pc]; unfold NoEntry; decide

theorem followReturn (sel : Selected w e i x) (he : EnvValid c6iMetalLayout e)
    (inp : ∀ p, P p → Inputs p) (cert : AvoidCert (RunGuardCold.ReturnLog.Bytes P) ScanMark n (view x) Q)
    (pt : ∀ z, Q z → Frame BootPT.area x.cpu.external z.ram) :
    Resume.PlanCost e sig (WithNoEntry (KernelTick (RunGuardCold.ReturnLog.Bytes P) w e sig)) n k x (fun _ a =>
      Selected w e i a ∧ SlotModel.Kept x a ∧ SlotModel.DataKept x a ∧
      ∃ z, Q z ∧ Matches z (view a)) := by
  have inputs : ∀ p, RunGuardCold.ReturnLog.Bytes P p → Inputs p :=
    fun p h => h.elim Registry.PC.Journal.kept_input (inp p)
  apply (CopyGuard.followKernel (k := k) (sig := sig) (SlotModel.kernelHandler he) sel.ready
    sel.kernel inputs cert (.refl _)).history.weaken
  rintro _ a ⟨path,_,ready,kernel,kept,data,_,z,out,mt⟩
  have frames := (pt z out).trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
  have ticks := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.kernel
  exact ⟨⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image frames,
    kept.root.trans sel.root,KernelChecked.memory ticks sel.ready ready kept sel.memory,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,z,out,mt⟩

theorem savedAt (inp : ∀ p, P p → Inputs p) (sel : Selected w e i x) (he : EnvValid c6iMetalLayout e)
    (cert : AvoidCert (RunGuardCold.ReturnLog.Bytes P) ScanMark 152 (view x) (Reloaded i ret (view x)))
    (ordinary : UserAccess.OrdinaryData x.cpu) (mx : FxState.ValidMXCSR x.cpu.MXCSR)
    (prior : UserRun.Prior sig k x)
    (gdt : WordAt x.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (WithNoEntry (Saved P w e sig i (procWord i x.cpu.external 19)))
      153 k x (fun l c => FastResult w x i ret (view x) c ∧ UserRun.AtUser w sig l i c) := by
  have plan := followReturn (k := k) (sig := sig) (P := P) sel he inp cert fun _ h => h.tables
  refine (plan.history.map (Q := WithNoEntry (Saved P w e sig i (procWord i x.cpu.external 19)))
    (fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩)).bind (m := 1) ?_
  rintro j a ⟨log,_,selected,_,data,z,out,mt⟩
  have path := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.kernel
  have valid := Logged.mxcsr (P := KernelChecked w e sig)
    (log.map fun _ _ _ _ _ s => Logged.ordinary (journal s.1)) mx
  have last := returnUser selected he out.ready mt (data.ordinary ordinary) valid
    (prior.block path) ((UserRun.TableFrame.block path).gdt gdt)
  apply ((sysret last (mt.pc.trans out.ready.pc)).map
    (Q := WithNoEntry (Saved P w e sig i (procWord i x.cpu.external 19)))
    (fun _ _ _ _ _ s => ⟨.inr s,finalOther s.2 (by unfold NoEntry; decide)⟩)).weaken
  rintro _ _ ⟨done,user⟩
  exact ⟨⟨data.trans done.data,a,z,out,mt,done⟩,user⟩

theorem savedAtFiltered (sel : Selected w e i x) (he : EnvValid c6iMetalLayout e)
    (cert : OtherCert Registry.PC.ReturnJournal.kept 152 (view x) (Reloaded i ret (view x)))
    (ordinary : UserAccess.OrdinaryData x.cpu) (mx : FxState.ValidMXCSR x.cpu.MXCSR)
    (prior : UserRun.Prior sig k x)
    (gdt : WordAt x.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (WithNoEntry (Saved Extra w e sig i (procWord i x.cpu.external 19)))
      153 k x (fun l c => FastResult w x i ret (view x) c ∧ UserRun.AtUser w sig l i c) :=
  savedAt (P := Extra) (fun _ h => h.input) sel he (otherSites cert) ordinary mx prior gdt

theorem savedPlan (p : AnswerRestore w e sig b i ret k x)
    (inp : ∀ q, P q → Inputs q)
    (cert : AvoidCert (RunGuardCold.ReturnLog.Bytes P) ScanMark 152 (view x) (Reloaded i ret (view x))) :
    Resume.PlanCost e sig (WithNoEntry (Saved P w e sig i (procWord i x.cpu.external 19))) 153 k x (fun l c =>
      FastResult w x i ret (view x) c ∧ UserRun.AtUser w sig l i c) :=
  savedAt inp p.selected p.boot.2.1 cert p.data p.mxcsr p.prior
    (p.common.tables.gdt (UserInstr.placeholder_boot p.boot))

theorem freshPlan (he : EnvValid c6iMetalLayout e) (sel : Selected w e i x)
    (ordinary : UserAccess.OrdinaryData x.cpu) (lo : ip.toNat < 2^47)
    (inp : ∀ q, P q → Inputs q)
    (cert : AvoidCert (RunGuardCold.ReturnLog.Bytes P) ScanMark 156 (view x) (TransferFrame i ret ip sp (view x))) :
    Resume.PlanCost e sig (WithNoEntry (Fresh P w e sig)) 157 k x (TransferVisit w e sig i ret ip sp k x) := by
  have plan := followReturn (k := k) (sig := sig) sel he inp cert fun _ h => by
    obtain ⟨_,restore,pop,_⟩ := h
    exact (Registry.scheduler_return restore pop).mono fun _ hp => .inl hp
  refine (plan.history.map (Q := WithNoEntry (Fresh P w e sig)) (fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩)).bind (m := 1) ?_
  rintro j a ⟨log,_,after,_,data,z,⟨y,restore,pop,stack,zero⟩,mt⟩
  have path := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.kernel
  have last := Schedule.UserReturn.enter_selected_logged (k := j) (sig := sig)
    he after (data.ordinary ordinary) pop mt stack lo
  apply ((iret last (mt.pc.trans pop.pc)).history.map
    (Q := WithNoEntry (Fresh P w e sig)) (fun _ _ _ _ _ s => ⟨.inr s,finalOther s.2 (by unfold NoEntry; decide)⟩)).weaken
  rintro _ _ ⟨tail,_,out⟩
  have seen := tail.map (Q := IretCheck w e sig) fun _ _ _ _ _ s => s.1.1.1
  exact ⟨j,a,y,z,path,after,restore,pop,mt,seen,out,out.entered.rax.trans zero⟩

end Kernel.Proofs.Direct.CopyGuard
