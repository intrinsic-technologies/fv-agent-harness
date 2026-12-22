import Kernel.Proofs.ChildCreateWorker
import Kernel.Proofs.ProcessFilesCloseReady
import Kernel.Proofs.ProcessDescriptorsClose

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRecovery.SysClose (CloseRun closedRam Dispatched saved_words)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen Leaf)
open FsRun (TableBytes number)
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {j k l n : Nat} {ip : Addr}

private theorem scheduledClose (run : CloseRun w e sig b j 1 ip k a l d) :
    SlotModel.FsRecovery.SysClose.Scheduled w (traceWith e sig b) j 1 ip (view a) d := by
  obtain ⟨_,_,x,y,_,_,fresh,hd,_,_,_,_,_,_,_,_,z,v,sch,tz,ex,ram,mz⟩ := run.route
  have fd : x.regs[6] = SlotModel.SysTransition.saved y 0x248 := (hd.args 0).2.1
  have done : Dispatched w 1 (view a) y z :=
    ⟨sch,tz,by rw [ram]; exact SlotModel.FsRecovery.SysClose.guards fresh hd ex,
      x,v,hd,fd.trans fresh.arguments.2.1,ex,ram,by rw [ram]; exact saved_words fresh hd ex⟩
  exact SlotModel.FsRecovery.SysClose.scheduled run.entry.origin fresh done mz

private theorem surviving (run : CloseRun w e sig b j 1 ip k a l d)
    (f : Fin 32) (row : Fin 16) (write : Bool)
    (miss : f.val ≠ (traceWith e sig b j).cpu.GPR[7].toNat)
    (old : Binding (traceWith e sig b j) 1 f.val row write) :
    Binding d 1 f.val row write := by
  have s := scheduledClose run
  have pre : Frame TableBytes (traceWith e sig b j).cpu.external (view a).ram :=
    run.entry.frame.mono fun _ hp => FsRun.Records.input hp.records
  have fr := (Retains.of_frame pre).trans s.retains
  have eq : number d.cpu.external 1 f = number (traceWith e sig b j).cpu.external 1 f := by
    have other := s.others (q := 1) (f := f) (.inr miss)
    rw [number,number,FsRun.fd_low,other,← FsRun.fd_low]
    exact table_number pre 1 f
  obtain ⟨o,slot,kind,obj⟩ := old.slot
  have idx := eq.trans slot
  have fields := fr.description s.tables (q := 1) (f := f)
    (by rw [idx]; exact Nat.succ_ne_zero _)
  rw [idx] at fields
  exact Cell.binding (f := f) s.tables.balanced
    ⟨o,idx,fields.1.symm.trans kind,fields.2.symm.trans obj⟩

private theorem closeCut (ent : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (call : IssuedCall w e sig b j 1 n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 5)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d r, j < m ∧ m ≤ l ∧ AnswerReady w e sig b (UserResources w) 1 r m d ∧
      ∀ (f : Fin 32) row write, f.val ≠ (traceWith e sig b j).cpu.GPR[7].toNat →
        Binding (traceWith e sig b j) 1 f.val row write → Binding d 1 f.val row write := by
  obtain ⟨t,le,app,k,a,pre,src,m,h,x,y,hist,avoid,fresh,hd,mt,sel,kp,dk,rd,kc,kp2,dk2,
    v,ex,reply,vm⟩ := ProcessFiles.closeResult ent call nr lt (.inl user)
  have cov : CoveredPrefix e sig b t :=
    (avoid.traced (hist.traced src.state src.covered).2.1 (hist.traced src.state src.covered).1).1
  have plan := Registry.PC.Avoid.followOther (i := t) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd kc reply vm
  obtain ⟨u,d,span,bound,_,elapsed,rd',kc',kp',dk',_,z,⟨sch,tables,ram⟩,zm⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step (ReleaseP (UsedAt (closedRam x 1))) w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have run : CloseRun w e sig b j 1 ip k a u d :=
    ⟨src,m,h,x,y,hist,avoid.trans tail,fresh,hd,mt,sel,kp,dk,rd',kc',kp2.trans kp',
      dk2.trans dk',z,v,sch,tables,ex,ram,zm⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a u d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      ((avoid.trans tail).map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have order := app.order
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega) (BitVec.eq_of_toNat_eq nr)
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n 1 ip r 1 u d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  exact ⟨u,d,r,by omega,bound,pick.ready (by decide) (run.resources call ent.src pre body post.tables),
    surviving run⟩

theorem closeOther (saved : SavedWorker) : CloseOther := by
  dsimp only [CloseOther]
  intro w e sig b j l hb cov call nr lt away stop f row write miss old
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have start := sim.state (cov.mono (Nat.le_of_lt lt))
  have user := stop.1
  unfold ProcessView.nr at nr
  rw [start] at nr miss old
  rw [sim.state cov] at user
  obtain ⟨m,d,r,early,le,ready,mid⟩ := closeCut ent issued nr lt user
  have fr := saved ready le cov stop (fun h lo => away h (Nat.lt_of_lt_of_le early lo))
  exact fr.binding (userBalanced hb cov stop) (mid f row write miss old)

end Kernel.Proofs.Direct.ChildCreate
