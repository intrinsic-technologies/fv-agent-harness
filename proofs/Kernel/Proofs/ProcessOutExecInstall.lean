import Kernel.Proofs.ProcessOutExecLeaf
import Kernel.Proofs.ProcessOutExecMarked
import Kernel.Proofs.ScheduleRunParkInstallLog

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec.Install
open RunGuardCold.ScanLog (KernelTick)
open ProcessFiles.Ordinary (OtherSite)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel (Ready DataKept KernelHandler KernelState KernelChecked KernelInterruption)
open RunGuardCold (ParkInstallTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {o : StepObs} {P : Addr → Prop} {x : View} {Q : View → Prop}

def Checked (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => KernelTick P w e sig k b c o ∧ b.cpu.RIP ≠ 0x200cae

def KernelCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ KernelState b ∧ SlotModel.Kept a b ∧ DataKept a b ∧
    b.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ x, AvoidCert P OtherSite n x Q ∧ Direct.Matches x (view b)

theorem kernelNormal (inputs : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (Checked P w e sig) (Resume.Eligible sig) (KernelCursor P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.1.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ mark.1.original.site) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ mark.1.original.site,guard',tracked,t,issue,svc⟩
    have same := ret.mxcsrOf mark.1.original.stable
    rw [eq] at issue res
    have log : Avoids P (storesAt e (raiseSignal (sig k) b)) := by rw [issue.log]; exact safe _
    have fr := SlotModel.SysTransition.issueFrame issue h.world svc inputs (safe _).2
    exact ⟨n,c,o,rfl,edge,⟨⟨.inr ⟨op,ret⟩,⟨fun _ => ret.site.bytes.1,h.masked⟩,
      fun hit => mark.1.skip (atSite.symm.trans hit),fun hit => mark.2.1 (atSite.symm.trans hit),
      same,fr,.inr log⟩,fun hit => mark.2.2 (atSite.symm.trans hit)⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,same.trans mx,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) (inputs : ∀ p, P p → Inputs p) :
    Resume.Pauses e sig (Checked P w e sig) (Resume.Eligible sig) (KernelCursor P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,rx⟩ := Marked.atCursor proof mt more
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨save,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have enter := KernelInterruption.enter p
  have leave := KernelInterruption.leave p
  have stable : ∀ q, P q → Resume.StableByte w q := fun q hp => Inputs.stable h.world (inputs q hp)
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.kernel seg,keep.trans save,data.trans p.data,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans res⟩,p.consumes⟩
  · exact ⟨⟨.inl enter,⟨fun _ => ip,h.masked⟩,skip,rx.1,enter.mxcsr,enter.stable.mono stable,.inl enter⟩,rx.2⟩
  · refine ⟨⟨.inl leave,Registry.PC.Journal.entered p,?_,?_,leave.mxcsr,leave.stable.mono stable,.inl leave⟩,?_⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followKernel (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (inputs : ∀ p, P p → Inputs p)
    (proof : AvoidCert P OtherSite n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (Checked P w e sig) n k a
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ DataKept a c ∧
      c.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : KernelCursor P w e a Q n k a := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor P w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (kernelNormal inputs)
    (kernelPauses handler inputs) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,keep,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,keep,data,mx,y,result,my⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stamp (pc : Addr) (op : Form) (site : Registry.PC.Site Registry.PC.Mx.Fixed pc op)
    (miss : (pc == 0x205b90 || pc == 0x200cae) = false) : OtherSite pc op := by
  refine ⟨site,?_,?_⟩ <;> intro hit <;> subst pc <;> revert miss <;> decide

theorem ofKernel (step : Checked Leaf.kept w e sig k a c o) :
    BeforeMeta (ParkInstallTick e sig (KernelChecked w e sig)) k a c o := by
  obtain ⟨t,pc⟩ := step
  refine ⟨⟨RunGuardCold.ParkInstallTick.ofKernel (w := w) ?_,
    t.frame.mono fun _ hp => .inr hp⟩,pc⟩
  exact ⟨t.kernel,t.control,t.skip,t.rx,t.mxcsr,t.frame.mono (fun _ hp => .inl hp),
    t.stores.imp id (fun log => log.mono fun _ hp => .inl hp)⟩

theorem followScan (handler : KernelHandler w e sig)
    (h : Ready w e a) (s : KernelState a)
    (proof : Leaf.Cert n x Q) (mt : Matches x (view a)) :
    Cost e sig (ParkInstallTick e sig (KernelChecked w e sig)) n k a
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧
        DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := followKernel (k := k) handler h s Leaf.input proof mt
  apply (plan.map (Q := BeforeMeta (ParkInstallTick e sig (KernelChecked w e sig)))
    fun _ _ _ _ _ t => ofKernel t).weaken
  rintro _ _ ⟨ready,kernel,keep,data,_,out⟩
  exact ⟨ready,kernel,keep,data,out⟩

end Kernel.Proofs.Direct.ProcessOutside.Exec.Install
