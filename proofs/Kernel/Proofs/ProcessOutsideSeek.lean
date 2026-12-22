import Kernel.Proofs.ProcessOutsidePeers
import Kernel.Proofs.ProcessOutsideSeekCert
import Kernel.Proofs.ProcessOutsideSelected
import Kernel.Proofs.ProcessOutsideFileTick
import Kernel.Proofs.ProcessFilesSeekReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open SlotModel.SysSeek (SeekRun replyCost)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Seek

omit [Kernel.Proofs.NetworkConfig] in
theorem input (p : Addr) (h : Bytes p) : Inputs p :=
  h.elim (fun hp => ReleaseP.input hp)
    (fun hp => FsRun.Records.input (FsRun.TableBytes.records hp))

theorem original {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {o : StepObs} {k : Nat} (hit : Leaf Bytes w e sig k a c o) :
    Registry.PC.Avoid.Step ReleaseAll w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,_⟩ := hit
  exact ⟨log.mono (fun _ h => .inl (.inl h)),skip⟩

theorem withPeers {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j n : Nat} {i : Fin 16} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 6) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Stopped w e sig b j i) := by
  apply ((route call nr (by decide)).map (Q := FileTick) (fun _ _ _ _ _ s =>
    fileTickOfPid ent.here.boot.1
      (s.1.1.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)) s.2)).bind
  rintro m h ⟨k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    ent.src.resources.tables.frame (src.frame.mono fun _ hp => FsRun.Records.input hp)
  have rx := SlotModel.SysSeek.seek_tables fresh hd rt sel.ready mt
  have raw : regRax (traceWith e sig b j).cpu = 6 := BitVec.eq_of_toNat_eq nr
  have start := SlotModel.SysSeek.enter src.origin raw fresh hd
  have cert := Kernel.Proofs.OutsideSeek.Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.handlerAvoid
    start rx.files rx.balanced
  have path := Registry.PC.Avoid.followOther (i := m) (sig := sig) (Widen.input input)
    (SlotModel.kernelHandler call.env) sel.ready sel.kernel cert mt
  apply (path.history.toPrefix.map (Q := FileTick) (fun _ _ _ _ _ s =>
    ⟨s.1.1.kernel.priv.1,s.1.1.frame.mono fun _ hp => .inl (.inr hp),
      (SlotModel.ClockRow.checkedOutside s.1.1.kernel).mono fun _ hp =>
        ProcessFiles.poolOutside ent.here.boot.1 hp⟩)).weaken
  rintro l d ⟨wide,len,rd,kd,kp2,dk2,_,v,⟨z,ret,sched,ram⟩,mv⟩
  have avoid := wide.map (Q := Registry.PC.Avoid.Step ReleaseAll w e sig)
    fun _ _ _ _ _ s => original s
  have run : SeekRun w e sig b j i ip k a l d :=
    ⟨src,m,h,x,hist,avoid,start,mt,rx,sel,kp,dk,rd,kd,kp2,dk2,
      (ret.stored start sched ram).transfer mv⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      (avoid.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have lo := SlotModel.FaultDispatch.RolesCut.span_le pre
  have mid := SlotModel.FaultDispatch.RolesCut.span_le hist
  have pos : 0 < replyCost (SlotModel.SysSeek.choose x.ram i x.regs[6] x.regs[2] x.regs[1]).result := by
    unfold replyCost
    split <;> decide
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega)
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 l d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  exact ⟨⟨r,pick.ready (by decide) (run.resources call ent.src pre body post.tables)⟩,
    fun _ ne => (run.held ne).mono fun _ hp => hp.held⟩

theorem plan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j n : Nat} {i : Fin 16} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 6) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Assembly.Slice.AnswerStop w e sig b j i) := by
  exact (withPeers ent call nr).weaken fun stop => stop.1

end Seek

theorem seekWithPeers : NumberWithPeers 6 := by
  intro _ _ _ _ _ _ _ _ ent call nr
  exact Seek.withPeers ent call nr

theorem seekFilePlan : SeekFilePlan := by
  intro _ _ _ _ _ _ _ _ ent call nr
  exact Seek.plan ent call nr

theorem seekPlan : SeekPlan := by
  intro _ _ _ _ _ _ _ _ ent call nr
  exact (seekFilePlan ent call nr).map fun _ _ _ _ _ h => inodeTick h

theorem seekRow : Row (fun nr => nr = 6) := by
  intro _ _ _ _ _ _ _ _ _ ent call nr _ lt
  exact ofInodePlan ent lt (seekPlan ent call nr)

end Kernel.Proofs.Direct.ProcessOutside
