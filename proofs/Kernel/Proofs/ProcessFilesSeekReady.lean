import Kernel.Proofs.ProcessFilesSaved
import Kernel.Proofs.ProcessFilesSeek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.SysSeek (SeekRun replyCost)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

theorem seekReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 6)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    FileAnswer w e sig b i j l := by
  obtain ⟨t,le,app,k,a,pre,src,m,h,x,hist,avoid,start,mt,rx,sel,kp,dk,rd,kc,kp2,dk2,
    v,ex,vm⟩ := seekResult ent call nr lt (.inl user)
  have cov : CoveredPrefix e sig b t :=
    (avoid.traced (hist.traced src.state src.covered).2.1 (hist.traced src.state src.covered).1).1
  have reply := SlotModel.SysSeek.Replay.seekReply start ex
  have plan := Registry.PC.Avoid.followOther (i := t) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd kc reply vm
  obtain ⟨u,d,span,bound,_,elapsed,rd',kc',kp',dk',_,z,⟨sch,ram⟩,zm⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step ReleaseAll w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have run : SeekRun w e sig b j i ip k a u d :=
    ⟨src,m,h,x,hist,avoid.trans tail,start,mt,rx,sel,kp,dk,rd',kc',kp2.trans kp',
      dk2.trans dk',(ex.stored start sch (by rw [← ex.ax]; exact ram)).transfer zm⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a u d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      ((avoid.trans tail).map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have order := app.order
  have pos : 0 < replyCost v.regs[0] := by unfold replyCost; split <;> decide
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega)
  exact alteredReady ent call app (by omega) bound post
    (run.resources call ent.src pre body post.tables)
    (tail.map fun _ _ _ _ _ s => s.1.kernel) vm zm ram

end Kernel.Proofs.Direct.ProcessFiles
