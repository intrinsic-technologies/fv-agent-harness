import Kernel.Proofs.ChildCreateApply
import Kernel.Proofs.ChildCreateReturn
import Kernel.Proofs.ChildCreatePreserve
import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer
import Kernel.Proofs.ProcessRunForkErrors

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (Leaf PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
open ProcessSwitch (AnswerReturns Waiting byUser unchanged bytesAt)
open ProcessView (User Next pid)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j t n l : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem physicalNext (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l)
    (next : Next (traceWith e sig b) 1 j l) :
    Next (Kernel.Spec.Execution.traceWith e sig b) 1 j l := by
  have bound := sim.covered.mpr cov
  have start := sim.state (bound.mono (Nat.le_of_lt next.order))
  have stop := sim.state bound
  refine ⟨?_,next.order,?_,?_,?_⟩
  · unfold User
    rw [start]
    exact next.start
  · intro u lo hi
    unfold User
    rw [sim.state (bound.mono (Nat.le_of_lt hi))]
    exact next.away u lo hi
  · unfold User
    rw [stop]
    exact next.stop
  · unfold pid
    rw [start,stop]
    exact next.same

theorem saveAnswer (tail : AnswerReturns w e sig b)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (call : IssuedCall w e sig b j 1 n ip)
    (next : Next (traceWith e sig b) 1 j l) (cov : CoveredPrefix e sig b l)
    (lo : j+2 ≤ t) (hi : t ≤ l) (bound : CoveredPrefix e sig b t)
    (rp : RepliedW w e sig b j 1 ip t (traceWith e sig b t))
    (nb : (traceWith e sig b t).cpu.GPR[0] ≠ KernelObjects.Dispatch.kBlock) :
    let s := traceWith e sig b
    (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧ ProcessView.Unchanged 1 (s t) (s l) ∧
      ∃ m d, j < m ∧ m ≤ l ∧
        Waiting w e sig b j 1 ip (s t).cpu.GPR[0] 1 t d ∧
        RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) 1 (s t).cpu.GPR[0] m d ∧
        Frame Registry.fileBytes (s t).cpu.external d.cpu.external := by
  have hw := entry.here.boot.1
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.DescriptorPhysical.answerPhysF (cost := 1)
    call.env entry.here entry.src chk call rp lo nb
  obtain ⟨m,d,len,upper,path,_,⟨pick,res⟩,_⟩ := byUser ans
    (fun s => (Leaf.checked (b := b) hw s).2.priv) rfl bound hi next.stop.1
  have steps : Span e sig (SlotModel.KernelChecked w e sig) t (traceWith e sig b t) m d :=
    path.map fun _ _ _ _ _ s => s.1.1.kernel
  have pages : Frame BootPT.area (traceWith e sig b t).cpu.external d.cpu.external :=
    path.fold (fun _ z => Frame BootPT.area (traceWith e sig b t).cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ fr _ s =>
        fr.trans (s.1.1.frame.mono fun _ hp => .inl (.inl (.inl (.inr hp))))
  have files : Frame Registry.fileBytes (traceWith e sig b t).cpu.external d.cpu.external :=
    path.fold (fun _ z => Frame Registry.fileBytes (traceWith e sig b t).cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ fr _ s =>
        fr.trans (s.1.1.frame.mono fun _ hp => .inl (.inl (.inr hp)))
  have reads := SlotModel.ProcessRun.fork_low_reads call.env hw steps pages 1
  have ready := pick.ready (by decide) res
  have wait := Waiting.answerReady (t := t) call.start pick.post.answer ready reads
  have sim : Refinement.Match e sig b := ProcessBoundary.replay entry.here.boot
  have physical := physicalNext sim cov next
  have early : j < m := by omega
  obtain ⟨c,done,keep,_⟩ := tail wait ready early upper (sim.covered.mpr cov) physical
  have frame := unchanged (x := traceWith e sig b t) (y := c)
    (done.user.ready.slot.focus.frame fun p hp => (keep p hp).symm) keep
  refine ⟨?_,?_,m,d,early,upper,wait,ready,files⟩
  · rw [done.actual]
    exact (done.regs 0 (by decide)).trans (ite_eq_left rfl)
  · rw [done.actual]
    exact frame

private theorem saved (tail : AnswerReturns w e sig b) (peers : PeerTables)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (call : IssuedCall w e sig b j 1 n ip)
    (next : Next (traceWith e sig b) 1 j l) (cov : CoveredPrefix e sig b l)
    (lo : j+2 ≤ t) (hi : t ≤ l) (bound : CoveredPrefix e sig b t)
    (rp : RepliedW w e sig b j 1 ip t (traceWith e sig b t))
    (nb : (traceWith e sig b t).cpu.GPR[0] ≠ KernelObjects.Dispatch.kBlock) :
    let s := traceWith e sig b
    (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧ ProcessView.Unchanged 1 (s t) (s l) ∧
      PreservedTables (s t) (s l) := by
  obtain ⟨reg,frame,m,d,early,upper,wait,ready,files⟩ :=
    saveAnswer tail entry call next cov lo hi bound rp nb
  have sim : Refinement.Match e sig b := ProcessBoundary.replay entry.here.boot
  have tables := peers wait ready early upper (sim.covered.mpr cov) (physicalNext sim cov next)
  exact ⟨reg,frame,(PreservedTables.files (x := traceWith e sig b t) (y := d) files).trans tables⟩

theorem resume (tail : ∀ {w e sig b}, Booted pin w e b → AnswerReturns w e sig b)
    (peers : PeerTables) : PipeResume := by
  dsimp only [PipeResume]
  intro w e sig b j n ip t l entry call _nr _flags _free next cov lo hi bound rp nb out ok
  obtain ⟨reg,frame,tables⟩ := saved (tail entry.here.boot) peers entry call next cov lo hi bound rp nb
  rw [reg] at ok
  obtain ⟨q,alloc⟩ := out ok
  have ex := tables.2 q alloc.exclusive
  exact ⟨q,reg.trans alloc.returned,bytesAt frame alloc.copied,alloc.fresh,
    ex.live,ex.head,ex.count,ex.reader,ex.writer,ex.only⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem failedAvailable {x y z : PlatformState}
    (free : Available x.cpu.external) (result : Outcome x y)
    (reg : z.cpu.GPR[0] = y.cpu.GPR[0]) (tables : PreservedTables y z)
    (neg : z.cpu.GPR[0].toInt < 0) : Available z.cpu.external := by
  rcases result with ⟨_,fr⟩ | ⟨_,alloc⟩
  · exact tables.1 (free.frame fr)
  rw [reg,alloc.returned] at neg
  exact False.elim ((by decide : ¬ (0 : Addr).toInt < 0) neg)

private theorem failedChecked (tail : AnswerReturns w e sig b)
    (peers : PeerTables) (out : PipeOutcome)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (issued : IssuedCall w e sig b j 1 n ip)
    (visit : Next (traceWith e sig b) 1 j l) (cov : CoveredPrefix e sig b l)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 27)
    (flags : (traceWith e sig b j).cpu.GPR[6].toNat = 0)
    (free : Available (traceWith e sig b j).cpu.external)
    (neg : (traceWith e sig b l).cpu.GPR[0].toInt < 0) :
    Available (traceWith e sig b l).cpu.external := by
  obtain ⟨t,lo,hi,bound,rp,nb,result⟩ := out ent issued nr flags free visit.order visit.stop.1
  obtain ⟨reg,_,tables⟩ := saved tail peers ent issued visit cov lo hi bound rp nb
  exact failedAvailable free result reg tables neg

omit [Kernel.Proofs.NetworkConfig] in
private theorem failureTransfer {x y a c : PlatformState} (first : x = a) (last : y = c)
    (checked : a.cpu.GPR[0].toNat = 27 → a.cpu.GPR[6].toNat = 0 →
      Available a.cpu.external → c.cpu.GPR[0].toInt < 0 → Available c.cpu.external) :
    x.cpu.GPR[0].toNat = 27 → x.cpu.GPR[6].toNat = 0 →
      Available x.cpu.external → y.cpu.GPR[0].toInt < 0 → Available y.cpu.external := by
  subst a c
  exact checked

set_option backward.isDefEq.lazyWhnfCore true in
theorem failedPipe (tail : ∀ {w e sig b}, Booted pin w e b → AnswerReturns w e sig b)
    (peers : PeerTables) (out : PipeOutcome) : FailedPipe :=
  fun {w e sig b j l} hb checked call next => by
    have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
    have cov : Kernel.Spec.Execution.CoveredPrefix e sig b l := sim.covered.mpr checked
    obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono next.order) call
    have visit := checkedNext sim cov next
    have start := sim.state (cov.mono (Nat.le_of_lt next.order))
    exact failureTransfer start (sim.state cov)
      (failedChecked (tail hb) peers out ent issued visit checked)

end Kernel.Proofs.Direct.ChildCreate
