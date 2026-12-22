import Kernel.Proofs.FamilyExecCommitLoadFrame
import Kernel.Proofs.FamilyForkRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.UserMap (ReloadEvent)
open SlotModel.UserAlloc.Vm (VmLog)
open Kernel.Proofs.Registry (ChannelState)
open Assembly.Slice (CheckedTick StrongTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

structure ExecKernelVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState)
    (t : Nat) (d : PlatformState) : Prop where
  checked : Span e sig (CheckedTick w e sig b) j a t d
  covered : CoveredPrefix e sig b t
  state : traceWith e sig b t = d
  seen : ∃ u ≤ t, (traceWith e sig b u).cpu.CPL = 3
  selected : Selected w e i d
  data : UserAccess.OrdinaryData d.cpu
  conditions : UserRun.Conditions w sig t d
  common : Assembly.Commons w e sig b t d
  registered : RunService.Registration e sig b t d
  resources : UserResources w d

theorem ExecKernelVisit.history (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    ∃ q y cost, Assembly.Here w e sig b q y ∧ 0 < cost ∧
      Span e sig (CheckedTick w e sig b) q y t d ∧ q + cost ≤ t := by
  obtain ⟨q,y,cost,here,pos,path,lo⟩ := cut.history
  have le := v.checked.fold (fun u _ => j ≤ u) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev
  exact ⟨q,y,cost,here,pos,path.trans v.checked,Nat.le_trans lo le⟩

theorem ExecKernelVisit.available (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitEntry w e sig b k i ip j a) : restricted w d.cpu.external := by
  obtain ⟨_,_,_,here,_,path,_⟩ := v.history cut
  exact ticks_restricted path
    ((boot_restricted here.boot).frame (here.intact.frame.mono fun _ hp => .inr (.inr hp)))

theorem ExecUnmapped.visit (h : ExecUnmapped w e sig b i l c t d)
    (v : ExecImageVisit w e sig b k i j a n l c) (hb : Booted pin w e b) :
    ExecKernelVisit w e sig b i j a t d := by
  have trace := h.path.map (Q := ReloadEvent w e sig) fun _ _ _ _ _ s => s.step.1
  have earlier := v.path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ s =>
    (ExecImageTick.strong s b).1.1
  have checked := earlier.trans (h.path.map fun _ _ _ _ _ s => s.step.2)
  obtain ⟨cov,eq,_⟩ := h.path.traced v.state v.covered
  have sel := h.selected v.selected
  have tab := ReloadEvent.tables trace
  have mx : d.cpu.MXCSR = c.cpu.MXCSR :=
    h.path.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl
      fun _ _ _ _ prev _ s => s.mxcsr.trans prev
  have cond : UserRun.Conditions w sig t d :=
    ⟨⟨h.ready.present,h.ready.precise⟩,⟨by rw [h.kernel.ss]; rfl,by rw [h.kernel.ss]; rfl,
      by rw [mx]; exact v.conditions.mxcsr⟩,ReloadEvent.priorBlock trace v.conditions.prior,
      tab.gdt v.conditions.gdt⟩
  have guarded := h.path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s =>
    RunService.GuardedCpu.cleanup hb.1 (.inl s.step.1) (RunService.FlagSkip.ofSafe s.safe)
  obtain ⟨dev,reg⟩ := v.common.device.guarded hb v.covered guarded
    (h.header.mono fun _ hp => .inr (.inr hp)) v.registered
  obtain ⟨owner,ch⟩ := v.common.channels
  have ch0 : ChannelState (traceWith e sig b) l owner := ⟨v.seen,v.common.roles,ch⟩
  have ch1 := ch0.framed v.state v.covered
    (h.path.map (Q := Registry.PC.protect (VmLog w e sig b)) fun _ _ _ _ _ s => ⟨s,s.skip⟩)
    (fun s => ⟨s.roles,s.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed v.common.fixed v.seen v.state v.covered
    (h.path.map (Q := Registry.PC.protect (VmLog w e sig b)) fun _ _ _ _ _ s => ⟨s,s.skip⟩)
    (fun s => ⟨s.roles,s.files⟩)
  have rt := h.tables v.resources.tables
  have res := v.resources.keep (y := d) rt
    (SlotModel.Schedule.resourceCleanup hb.1 v.resources.io v.resources.dma
      (h.path.map fun _ _ _ _ _ s => .inl s.step.1))
    (h.header.mono fun _ hp => ExecHeader.resource hp)
  exact ⟨checked,cov,eq,ch1.seen,sel,h.data.ordinary v.data,cond,
    ⟨ch1.roles,⟨owner,ch1.channels⟩,rt.files,rt.balanced,rt.ends,v.common.tables.trans tab,
      sel.memory,dev,fixV⟩,reg,res⟩

structure ExecLoadVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (a : PlatformState)
    (n t : Nat) (d : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a t d where
  route : ∃ l c, ExecImageVisit w e sig b k i j a n l c ∧ ExecUnmapped w e sig b i l c t d ∧
    ExecLoadFrame i (view c) (view d)
  header : Frame ExecHeader a.cpu.external d.cpu.external
  saved : ∃ rs m, ExecSaved rs m d.cpu.external
  src : ExecLoadData d.cpu.external n
  caller : Direct.ProcRecovery.Load.Caller i 0x123fe40 0x123fec0 0x123fea8 (view d)

theorem ExecLoadVisit.readSource (h : ExecLoadVisit w e sig b k i j a n t d) :
    ∀ y : View, y.ram = d.cpu.external → SlotModel.FsRun.Read.Source w y n :=
  h.src.readSource h.resources.tables h.resources.io

theorem ExecUnmapped.atLoad (h : ExecUnmapped w e sig b i l c t d)
    (v : ExecImageVisit w e sig b k i j a n l c) (hb : Booted pin w e b) :
    ExecLoadVisit w e sig b k i j a n t d := by
  have visit := h.visit v hb
  obtain ⟨saved,src⟩ := h.payload v
  exact ⟨visit,⟨l,c,v,h,h.loadFrame v.call⟩,
    (v.frame.mono fun _ hp => ExecHeader.caller hp).trans h.header,saved,src,
    h.actualCaller v.call src visit.resources.io⟩

def ExecLoadTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k a c o =>
  ExecImageTick i w e sig k a c o ∨ VmLog w e sig b k a c o

theorem ExecLoadTick.strong (h : ExecLoadTick w e sig b i k a c o) :
    StrongTick w e sig b k a c o :=
  h.elim (fun s => ExecImageTick.strong s b)
    fun s => ⟨Direct.NicAdmin.Mac.checkedVm s,Direct.NicAdmin.Mac.pairedVm s⟩

theorem CommitEntry.loadPlan (cut : CommitEntry w e sig b k i ip j a) (other : i ≠ 0)
    (src : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (ExecLoadTick w e sig b i) (execImageCost i (view a) + 131115)
      j a (ExecLoadVisit w e sig b k i j a n) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  refine ((cut.imagePlan other src ordinary).map (Q := ExecLoadTick w e sig b i)
    (fun _ _ _ _ _ s => .inl s)).bind ?_
  intro l c v
  exact ((v.unmapPlan cut).map (Q := ExecLoadTick w e sig b i)
    fun _ _ _ _ _ s => .inr s).weaken fun h => h.atLoad v here.boot

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
