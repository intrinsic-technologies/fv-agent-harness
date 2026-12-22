import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessFilesCloseReady
import Kernel.Proofs.ProcessFilesDupReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open SlotModel SlotModel.FsRun.Dup2 SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records TableBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AnswerAt IssuedCall ScheduledAnswer GuardBytes)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose (CloseRun closedRam write_frame)
open Kernel.Proofs.Direct.NetRun.DenialVisit
open ProcessFiles (closeResult dupResult)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {i : Fin 16} {ip r : Addr} {j t l n m : Nat} {x y : View}

private def ReleaseCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ t m, ∃ a : PlatformState, t < m ∧ m ≤ l ∧ ProcessView.Files.Applied s j t ∧
    Frame TableBytes (s t).cpu.external a.cpu.external ∧
    Frame GuardBytes (s j).cpu.external a.cpu.external ∧ ProcessSwitch.Approach w e sig b m a

private theorem releaseReply (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (after : t < m) (le : m ≤ l)
    (post : RunGuardCold.Altered.Post w e sig b j i ip r 1 m d)
    (res : Assembly.Slice.UserResources w d)
    (mt : Matches x (view (traceWith e sig b t))) (done : Matches y (view d))
    (ram : y.ram = memStore x.ram (SlotModel.SysTransition.raxCell i) x.regs[0]) :
    ReleaseCut w e sig b j l := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 m d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  refine ⟨t,m,d,after,le,app,?_,post.answer.answer.guards,
    ProcessSwitch.approachAnswer (pick.ready (by decide) res)⟩
  have change : Frame TableBytes x.ram y.ram := by
    rw [ram]
    exact write_frame _ _ _
  intro p hp
  exact (done.mem p hp.records.input).trans ((change p hp).trans (mt.mem p hp.records.input).symm)

private theorem peerCloseCut (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 5)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ReleaseCut w e sig b j l := by
  obtain ⟨t,le,app,k,a,pre,src,m,h,x,y,hist,avoid,fresh,hd,mt,sel,kp,dk,rd,kc,kp2,dk2,
    v,ex,reply,vm⟩ := closeResult ent call nr lt (.inl user)
  have cov : CoveredPrefix e sig b t :=
    (avoid.traced (hist.traced src.state src.covered).2.1 (hist.traced src.state src.covered).1).1
  have plan := Registry.PC.Avoid.followOther (i := t) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd kc reply vm
  obtain ⟨u,d,span,bound,_,elapsed,rd',kc',kp',dk',_,z,⟨sch,tables,ram⟩,zm⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step (ReleaseP (UsedAt (closedRam x i))) w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have run : CloseRun w e sig b j i ip k a u d :=
    ⟨src,m,h,x,y,hist,avoid.trans tail,fresh,hd,mt,sel,kp,dk,rd',kc',kp2.trans kp',
      dk2.trans dk',z,v,sch,tables,ex,ram,zm⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a u d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      ((avoid.trans tail).map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have order := app.order
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega) (BitVec.eq_of_toNat_eq nr)
  exact releaseReply ent call app (by omega) bound post
    (run.resources call ent.src pre body post.tables) vm zm (by rw [ex.ax]; exact ram)

private theorem peerDupCut (entryAt : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 28)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ReleaseCut w e sig b j l := by
  obtain ⟨r,le,app,k,a,pre,ent,idx,c,x,y,rtc,hist,avoid,fresh,hd,mt,sel,kp,dk,rd0,kd0,
    kp0,dk0,z,_,ex,reply,vm⟩ := dupResult entryAt call nr lt (.inl user)
  have cov : CoveredPrefix e sig b r :=
    (avoid.traced (hist.traced ent.state ent.covered).2.1 (hist.traced ent.state ent.covered).1).1
  have plan := Registry.PC.Avoid.followOther (i := r) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd0 kd0 reply vm
  obtain ⟨m,d,span,bound,_,elapsed,rd,kd,kp1,dk1,_,t,⟨atS,ram⟩,mt'⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step (ReleaseP (UseSet (view c) i rtc.files)) w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have src := entryAt.src
  have body := avoid.trans tail
  have kp2 := kp0.trans kp1
  have dk2 := dk0.trans dk1
  have full : Span e sig (RunGuardCold.Altered.Step w e sig) k a m d :=
    (hist.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofHistory h).trans
      (body.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofAvoid h fun _ hp => .inl hp)
  have kept := replyKeep ent fresh hd mt ex ram mt'
  have words := replyWords fresh hd mt ex ram
  have ans : AnswerAt (traceWith e sig b) j i (view (traceWith e sig b (j+1))) z.regs[0] (view d) := by
    refine ⟨⟨mt'.pc.trans atS.pc,by rw [mt'.regs,atS.sp],by rw [mt'.regs,atS.tf],
      (mt'.mem.load (by direct_bounds)).trans atS.ret⟩,?_,Dup2Keep.guards kept⟩
    intro q hq
    have word := (words.transfer mt'.mem) q hq
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  have keep := kp.trans kp2
  have data := dk.trans dk2
  have steps := full.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  have pt : Frame BootPT.area a.cpu.external d.cpu.external := fun q hq =>
    ((Dup2Keep.tables kept) q hq).trans (ent.frame q (Direct.Inputs.tables hq)).symm
  have init := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kd,init.system.transfer keep.regs,rd.image init.image pt,keep.root.trans init.root,
      SlotModel.KernelChecked.memory steps init.ready rd keep init.memory,
      by rw [data.debugctl]; exact init.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i z.regs[0] d :=
    ⟨seld,data.ordinary ent.data,ans⟩
  have rtd : RuntimeTables w d.cpu.external := by
    have rt' : RuntimeTables w t.ram := by
      rw [ram]
      exact SlotModel.FsRecovery.SysClose.returned_tables ex.runtime i _
    exact rt'.frame (mt'.mem.mono fun _ hp => Records.input hp)
  have channels := dup2VisitChannels src call pre hist body ex (replyFiles ram mt') rtd
  have fixL := dup2Fixed src call pre hist body ex (replyFiles ram mt') rtd (BitVec.eq_of_toNat_eq nr)
  have hw := init.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have resources : Assembly.Slice.UserResources w d :=
    res.keep rtd fin (kept.mono fun _ hp => resource_dup2Keep hp)

  have order := app.order
  have post : RunGuardCold.Altered.Post w e sig b j i ip z.regs[0] 1 m d := by
    refine ⟨⟨k,a,pre,ent,full⟩,by omega,sa,(sa.state i).trans ent.origin.runnable,
      (SlotModel.SysTransition.same_current (Dup2Keep.guards kept)).trans ent.origin.current,
      channels,rtd,?_,Dup2Keep.peers kept src.peers,fixL⟩
    intro q hq
    exact ((Dup2Keep.driver kept) q hq).trans (call.call.frame q hq.input).symm
  exact releaseReply entryAt call app (by omega) bound post resources
    vm mt' ram

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.releaseVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat ∈ [5,28])
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nr
  have route : ReleaseCut w e sig b d j := by
    rcases nr with c | dup
    · exact peerCloseCut ent issued (by rw [← pre]; exact c) lt stop
    exact peerDupCut ent issued (by rw [← pre]; exact dup) lt stop
  have member : (traceWith e sig b d).cpu.GPR[0].toNat ∈ [5,22,28] :=
    nr.elim (fun eq => by simp [eq]) (fun eq => by simp [eq])
  obtain ⟨_,_,_,after,hi,app,tables,guards,step⟩ := route
  rw [pre] at run
  exact Exclusive.peerAnswer keep hb cov call other member app after hi tables step
    ((workerGuard guards).trans run) user gap live old

end Kernel.Proofs.Direct.ChildCreate
