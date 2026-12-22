import Kernel.Proofs.RunGuardPhysicalReturn
import Kernel.Proofs.RunGuardPhysicalScanPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ReturnLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelChecked Selected)
open SlotModel.SysTransition (ReturnChecked ExitRecord Reloaded FastResult procWord returnUser)
open SlotModel.Schedule (FreshStep Restored Popped flagsRam)
open Schedule (Logged)
open Schedule.UserReturn (IretCheck UserStack UserEntry)
open ScanLog (KernelTick Mark)
open LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {b x a c : PlatformState} {o : StepObs} {ret ip sp f : Addr} {i : Fin 16}
  {P : Addr → Prop} {Q : View → Prop}

def Bytes (P : Addr → Prop) (p : Addr) : Prop := Registry.PC.Journal.kept p ∨ P p

theorem journal (s : KernelTick (Bytes P) w e sig k a c o) :
    Registry.PC.Journal.Step w e sig k a c o :=
  ⟨⟨s.kernel,s.safe,s.frame.mono (fun _ hp => .inl (.inl hp)),
    s.frame.mono (fun _ hp => .inl (.inr hp)),s.mxcsr,s.control⟩,s.skip⟩

theorem follow (sel : Selected w e i x) (he : EnvValid c6iMetalLayout e)
    (inp : ∀ p, P p → Inputs p) (cert : AvoidCert (Bytes P) Mark n (view x) Q)
    (pt : ∀ z, Q z → Frame BootPT.area x.cpu.external z.ram) :
    Resume.PlanCost e sig (KernelTick (Bytes P) w e sig) n k x (fun _ a =>
      Selected w e i a ∧ SlotModel.Kept x a ∧ SlotModel.DataKept x a ∧
      ∃ z, Q z ∧ Matches z (view a)) := by
  have inputs : ∀ p, Bytes P p → Inputs p :=
    fun p h => h.elim Registry.PC.Journal.kept_input (inp p)
  apply (ScanLog.followKernel (k := k) (sig := sig) (SlotModel.kernelHandler he) sel.ready
    sel.kernel inputs cert (.refl _)).history.weaken
  rintro _ a ⟨path,_,ready,kernel,kept,data,_,z,out,mt⟩
  have frames := (pt z out).trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
  have ticks := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.kernel
  exact ⟨⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image frames,
    kept.root.trans sel.root,KernelChecked.memory ticks sel.ready ready kept sel.memory,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,z,out,mt⟩

def Saved (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check := fun t a c o =>
  KernelTick (Bytes P) w e sig t a c o ∨
    Tagged w e sig 0x207159 (Registry.PC.protect (ReturnChecked w e sig i f)) t a c o

theorem Saved.record (hw : valid w) (s : Saved P w e sig i f k a c o) :
    ExitRecord w e sig i f k a c o :=
  s.elim (fun h => ExitRecord.loading (Logged.ordinary (journal h)))
    (fun h => ExitRecord.returning hw h.1)

theorem savedPlan (p : AnswerRestore w e sig b i ret k x)
    (inp : ∀ q, P q → Inputs q)
    (cert : AvoidCert (Bytes P) Mark 152 (view x) (Reloaded i ret (view x))) :
    Resume.PlanCost e sig (Saved P w e sig i (procWord i x.cpu.external 19)) 153 k x (fun l c =>
      FastResult w x i ret (view x) c ∧ UserRun.AtUser w sig l i c) := by
  have plan := follow (k := k) (sig := sig) p.selected p.boot.2.1 inp cert fun _ h => h.tables
  refine (plan.history.map (Q := Saved P w e sig i (procWord i x.cpu.external 19))
    (fun _ _ _ _ _ h => .inl h)).bind (m := 1) ?_
  rintro j a ⟨log,_,sel,_,data,z,h,mt⟩
  have path := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.kernel
  have mx := Logged.mxcsr (P := KernelChecked w e sig)
    (log.map fun _ _ _ _ _ s => Logged.ordinary (journal s)) p.mxcsr
  have last := returnUser sel p.boot.2.1 h.ready mt (data.ordinary p.data) mx
    (p.prior.block path) ((UserRun.TableFrame.block path).gdt
      (p.common.tables.gdt (UserInstr.placeholder_boot p.boot)))
  apply ((sysret last (mt.pc.trans h.ready.pc)).map
    (Q := Saved P w e sig i (procWord i x.cpu.external 19)) (fun _ _ _ _ _ s => .inr s)).weaken
  rintro _ _ ⟨out,user⟩
  exact ⟨⟨data.trans out.data,a,z,h,mt,out⟩,user⟩

def Fresh (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun t a c o => KernelTick (Bytes P) w e sig t a c o ∨
      Tagged w e sig 0x2071c6 (Logged e sig (IretCheck w e sig)) t a c o

theorem Fresh.record (s : Fresh P w e sig k a c o) : Logged e sig (FreshStep w e sig) k a c o := by
  rcases s with kernel | ⟨last,_⟩
  · have h := Logged.ordinary (journal kernel)
    exact ⟨⟨.inl h.1.1,h.1.2⟩,h.2⟩
  exact ⟨⟨.inr last.1.1,last.1.2⟩,last.2⟩

def TransferFrame (i : Fin 16) (ret ip sp : Addr) (x z : View) : Prop :=
  ∃ y, Restored i ret x y ∧ Popped (flagsRam y.ram) z ∧
    UserStack z.ram ip sp (Direct.SysTransition.sanitize 2) ∧ z.regs[0] = 0

def TransferVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (ret ip sp : Addr) (k : Nat) (x : PlatformState) (l : Nat) (c : PlatformState) :
    Prop :=
  ∃ j a y z, Span e sig (KernelChecked w e sig) k x j a ∧ Selected w e i a ∧
    Restored i ret (view x) y ∧ Popped (flagsRam y.ram) z ∧ Matches z (view a) ∧
    Span e sig (IretCheck w e sig) j a l c ∧ UserEntry w i z ip sp a c ∧ c.cpu.GPR[0] = 0

theorem freshPlan (he : EnvValid c6iMetalLayout e) (sel : Selected w e i x)
    (ordinary : UserAccess.OrdinaryData x.cpu) (lo : ip.toNat < 2^47)
    (inp : ∀ q, P q → Inputs q)
    (cert : AvoidCert (Bytes P) Mark 156 (view x) (TransferFrame i ret ip sp (view x))) :
    Resume.PlanCost e sig (Fresh P w e sig) 157 k x (TransferVisit w e sig i ret ip sp k x) := by
  have plan := follow (k := k) (sig := sig) sel he inp cert fun _ h => by
    obtain ⟨_,restore,pop,_⟩ := h
    exact (Registry.scheduler_return restore pop).mono fun _ hp => .inl hp
  refine (plan.history.map (Q := Fresh P w e sig) (fun _ _ _ _ _ h => .inl h)).bind (m := 1) ?_
  rintro j a ⟨log,_,after,_,data,z,⟨y,restore,pop,stack,zero⟩,mt⟩
  have path := log.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.kernel
  have last := Schedule.UserReturn.enter_selected_logged (k := j) (sig := sig)
    he after (data.ordinary ordinary) pop mt stack lo
  apply ((iret last (mt.pc.trans pop.pc)).history.map
    (Q := Fresh P w e sig) (fun _ _ _ _ _ s => .inr s)).weaken
  rintro _ _ ⟨tail,_,out⟩
  have seen := tail.map (Q := IretCheck w e sig) fun _ _ _ _ _ s => s.1.1.1
  exact ⟨j,a,y,z,path,after,restore,pop,mt,seen,out,out.entered.rax.trans zero⟩

end Kernel.Proofs.Direct.RunGuardCold.ReturnLog
