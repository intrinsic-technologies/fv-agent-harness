import Kernel.Proofs.FileExecProgress
import Kernel.Proofs.FamilyExecQueueRefusalSpan

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

copy_replay Kernel.Proofs.FileExecRefuse [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Proof
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFramed.refuse

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Direct.ProcessRun (execStack)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.SysTransition.Driver
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (ExecSpan AtRefusal PreKept outsideFromStack PreCheckS preCheckSpan)
open Assembly.Slice (ExecClosed)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t n : Nat} {ip : Addr} {claim : Prop}

structure Returned (rs : Direct.ProcessRun.Regs) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = v
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]

def ReplyAt (claim : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  ∃ k a u, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ j+1+1 ≤ t ∧ ExecSpan w e sig b k a t c ∧
    ExecRoute i (view a) u ∧
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external c.cpu.external ∧
    SlotModel.Selected w e i c ∧
    ∃ z v, Matches z (view c) ∧ Returned u.regs v z ∧ v ≠ KernelObjects.Dispatch.kBlock ∧
      (claim → v.msb = true) ∧ Frame PreKept (execStack u.regs u.ram) z.ram

theorem ReplyAt.result (h : ReplyAt claim w e sig b j i ip t c) :
    c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧ (claim → c.cpu.GPR[0].msb = true) ∧
      Unmodified w e sig b j i ip t c := by
  obtain ⟨_,_,_,_,ent,_,_,route,pool,sel,z,v,mt,out,_,neg,kept⟩ := h
  refine ⟨sel.ready.core.priv,mt.pc.trans out.pc,?_,readFrame i ?_,pool⟩
  · change claim → (view c).regs[0].msb = true
    rw [mt.regs,out.value]
    exact neg
  exact (outsideFromStack ent route kept).trans (mt.mem.mono fun _ hp => hp.1)

theorem deniedAtReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (h : DeniedAt w e sig b j i ip t c) : ReplyAt claim w e sig b j i ip t c := by
  have hw := entry.here.boot.1
  have pool : Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external
      c.cpu.external :=
    (entry.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))).trans (poolSpan hw (frontSpan h))
  obtain ⟨k,a,pre,ent,lo,len,body,sel,_,_,z,⟨u,route,rej⟩,mt⟩ := h
  have hist := pre.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => .inl hit
  have steps := body.map (Q := PreCheckS i w e sig) fun _ _ _ _ _ hit => .inl (.inl hit)
  have span := (preCheckSpan b hw (dispatchMemory entry hist)
    (steps.map fun _ _ _ _ _ hit => hit.old)).1
  refine ⟨k,a,u,hist,ent,by omega,span,route,pool,sel,z,0xfffffffffffffff3,mt,
    ⟨rej.pc,rej.sp,rej.value,rej.bx,rej.stride⟩,by decide,fun _ => by decide,?_⟩
  rw [rej.mem]
  exact .refl _

theorem refusePlan (he : EnvValid c6iMetalLayout e)
    (h : RefusalAt claim w e sig b j i ip t c) :
    Resume.PrefixPlan e sig (CheckFor claim (Body w e sig i)) t c (ReplyAt claim w e sig b j i ip) := by
  obtain ⟨k,a,u,pre,ent,len,span,route,pool,sel,dma,z,v,mt,fail,nb,neg,kept⟩ := h
  have actual : AtRefusal u.regs v (view c) :=
    ⟨mt.pc.trans fail.pc,by rw [mt.regs,fail.sp],by rw [mt.regs,fail.value],
      (mt.mem.load (by direct_bounds)).trans fail.bxWord,
      (mt.mem.load (by direct_bounds)).trans fail.r12Word,
      (mt.mem.load (by direct_bounds)).trans fail.r13Word,
      (mt.mem.load (by direct_bounds)).trans fail.r14Word,
      (mt.mem.load (by direct_bounds)).trans fail.r15Word,
      (mt.mem.load (by direct_bounds)).trans fail.bpWord,
      (mt.mem.load (by direct_bounds)).trans fail.retWord⟩
  have proof := Kernel.Proofs.FileExecRefuse.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecFramed.refuse actual
  have run := Framed.ExecValidation.followStable (sig := sig) (k := t) he sel dma proof (.refl _) (.refl _)
  apply ((Ordinary.Cost.history run).toPrefix.map (Q := CheckFor claim (Body w e sig i))
    (fun _ _ _ _ _ hit => ⟨.inl (.inr hit.1.1),fun _ => hit.2,fun _ => hit.1.2.1⟩)).weaken
  rintro l d ⟨ticks,hi,next,_,_,_,y,out,my,_⟩
  have all := span.refusal sel.ready.world (ticks.map fun _ _ _ _ _ hit => hit.1)
  have rest := ticks.fold (fun _ x => Frame c6iMetalLayout.ramfsPool.contains
    (traceWith e sig b j).cpu.external x.cpu.external) pool
    (fun _ _ _ _ old _ hit => old.trans hit.2.2)
  refine ⟨k,a,u,pre,ent,by omega,all,route,rest,next,y,v,my,
    ⟨out.pc,out.sp,out.value,out.bx,out.stride⟩,nb,neg,?_⟩
  rw [out.ram]
  exact kept.trans (mt.mem.mono fun _ hp => hp.1)

theorem endPlan (resolve : Resolver claim) (validate : Validate)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23) :
    Resume.PrefixPlan e sig (CheckFor claim (Body w e sig i)) (j+1) (traceWith e sig b (j+1))
      (fun t c => ReplyAt claim w e sig b j i ip t c ∨ AcceptedAt claim w e sig b j i ip t c) := by
  have raw : regRax (traceWith e sig b j).cpu = 23 := BitVec.eq_of_toNat_eq nr
  by_cases cap : ExecClosed i (traceWith e sig b) j
  · exact ((front entry call (fun h => reject h raw cap)).map (Q := CheckFor claim (Body w e sig i))
      (fun _ _ _ _ _ hit => ⟨.inl hit.1.1,fun _ => hit.2.2,fun _ => hit.1.2.1⟩)).weaken
      fun h => .inl (deniedAtReply entry h)
  apply (checkedPlan resolve validate entry call raw cap).history.bind
  rintro t c ⟨path,result⟩
  rcases endpoint entry call nr (path.map fun _ _ _ _ _ hit => hit.1) result with refused | ready
  · exact (refusePlan call.env refused).weaken fun out => .inl out
  exact .here (.inr ready)

end Kernel.Proofs.Direct.ProcessFiles.Exec
