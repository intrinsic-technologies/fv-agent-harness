import Kernel.Proofs.NetRunPickStores
import Kernel.Proofs.NetRunProtection
import Kernel.Proofs.ScheduleRunJournalFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Pick
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k l n : Nat} {o : StepObs} {x : View} {Q : View → Prop}

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  logged : Schedule.Logged e sig (SlotModel.KernelChecked w e sig) k a c o
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  budget : Frame BudgetBytes a.cpu.external c.cpu.external

theorem Step.interrupt (pause : SlotModel.KernelInterruption w e sig k a c o)
    (hw : valid w) (skip : Registry.PC.skip a) (ctrl : RunControl a)
    (other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : Step w e sig k a c o :=
  ⟨Schedule.Logged.ordinary ⟨Registry.PC.Journal.pause pause ctrl,skip⟩,
    other,pause.stable.mono fun _ hp => Inputs.stable hw (BudgetBytes.input hp)⟩

def Cursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧ ∃ x, Proof n x Q ∧ Matches x (view b)

theorem normal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,save,data,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.1.original) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.original,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have log := safe (reading e sig op k b)
    have fr := SlotModel.SysTransition.issueFrame (P := kept) issue h.world svc keptInput log.2
    have reg := Registry.PC.Journal.logged ret issue svc
      (log.mono fun _ hp => .inl hp) site.1.mxcsr
    have step := Schedule.Logged.ordinary ⟨reg,fun hit => site.1.skip (atSite.symm.trans hit)⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨step,fun hit => site.2 (atSite.symm.trans hit),fr.mono fun _ hp => .inr hp⟩,
      ⟨post,ret.kernel seg,save.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,
      carry⟩

theorem pauses (handler : SlotModel.KernelHandler w e sig) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,save,data,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      rw [eq]
      exact ⟨site.1.original.bytes.1,site.1.skip,site.2⟩
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip.1 go
  obtain ⟨same,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  exact ⟨_,c,p.trip.detour
    (Step.interrupt (.enter p) h.world ip.2.1 ⟨fun _ => ip.1,h.masked⟩ ip.2.2)
    (Step.interrupt (.leave p) h.world no.1 (Registry.PC.Journal.entered p) no.2),
    ⟨p.ready,p.kernel seg,save.trans same,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e a) (s : SlotModel.KernelState a)
    (proof : Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
      SlotModel.DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have init : Cursor w e a Q n k a := ⟨h,s,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := Cursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) init normal (pauses handler)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,save,data,y,fin,my⟩
  cases fin with
  | done out => exact ⟨post,sc,save,data,y,out,my⟩

end Kernel.Proofs.Direct.NetRun.Pick
