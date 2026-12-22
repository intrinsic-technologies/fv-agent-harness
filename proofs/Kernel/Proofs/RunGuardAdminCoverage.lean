import Kernel.Proofs.NicAdminSubmitArmed
import Kernel.Proofs.NicExecPrePostSpan
import Kernel.Proofs.NicExecPrePostGuards

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j h : Nat} {s a ret : Addr} {cmd : ByteArray}
  {o : StepObs}

theorem NicExec.Quiet.commandEdge (q : NicExec.Quiet w e sig i b c o) :
    NicExec.CommandEdge e sig i b c o := by
  obtain ⟨m,mem,fr⟩ := q.retired
  exact .quiet q.tracked.quiet.2.2 ⟨m,mem,fr.mono fun _ hp => .inr hp⟩

theorem FlowCert.PreAq.commandEdge (q : FlowCert.PreAq w e sig i b c o) :
    NicExec.CommandEdge e sig i b c o :=
  .quiet q.live.quiet.2.2 q.retiredBar

omit [Kernel.Proofs.NetworkConfig] in
theorem NicExec.BeforePost.extendCoverage {z d : PlatformState} {l : Nat}
    (pre : NicExec.BeforePost e sig b j z)
    (prior : RunIngress.BootCoverage e sig b j)
    (checks : Span e sig (RunIngress.BootCheck e sig) j z l d) :
    RunIngress.BootCoverage e sig b l := by
  obtain ⟨cov,atJ,_⟩ := pre.history.path.traced (b₀ := b) rfl covered_zero
  exact prior.extend atJ cov checks

namespace NicAdmin.Submit

theorem Sent.commands (out : Sent w e sig h cmd i b j c) :
    Span e sig (NicExec.CommandEdge e sig) i b j c := by
  obtain ⟨k,x,obs,rfl,f⟩ := out.last
  have path := f.pauses.map (Q := NicExec.CommandEdge e sig) fun _ _ _ _ _ q => q.1.commandEdge
  exact path.snoc f.issued.edge (.door (.inl rfl) f.event f.retired)

theorem Signalled.commands (out : Signalled w e sig s a ret h cmd i b j c) :
    Span e sig (NicExec.CommandEdge e sig) i b j c := by
  obtain ⟨_,_,_,path,_,_,_,sent⟩ := out.atBell
  exact (path.map (Q := NicExec.CommandEdge e sig)
    fun _ _ _ _ _ q => q.1.commandEdge).trans sent.commands

open Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals

omit [Kernel.Proofs.NetworkConfig] in
private theorem captureAdmin {cfg : Ena.Config} {d : Ena.Device} {m : Ram}
    (bar : barEvents cfg m = [⟨Reg.aqDb,(h+1).toUInt32⟩])
    (free : d.ctrl.adminTail = none) (head : d.adminHead = h) (small : h < 13)
    (bytes : AqBytes m h (wire h cmd)) (safe : DmaRun.SafeCommand (wire h cmd)) :
    DmaRun.SafeAdmin (DmaRun.captureStep cfg d m).nic (DmaRun.captureStep cfg d m).ram := by
  let v := (h+1).toUInt32
  let a := setReg (beginStep cfg d m) Reg.aqDb sentinel.toNat
  have same : a.nic = d := (Service.Shadow.write (beginStep cfg d m) (off := Reg.aqDb) (by decide) _).1
  have captured : DmaRun.captureStep cfg d m = a ∨
      DmaRun.captureStep cfg d m = withCtrl a {a.nic.ctrl with adminTail := some v.toNat} := by
    simp only [DmaRun.captureStep,bar,List.foldl_cons,List.foldl_nil,handle,
      show (Reg.aqDb == Reg.devCtl) = false by decide,
      show (Reg.aqDb == Reg.mmioRead) = false by decide,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl
  intro tail hit
  have pos : (DmaRun.captureStep cfg d m).nic.adminHead = h ∧ tail = h+1 := by
    rcases captured with eq | eq <;> rw [eq] at hit
    · rw [same,free] at hit
      contradiction
    · have val : v.toNat = h+1 := Nat.mod_eq_of_lt (by omega : h+1 < 4294967296)
      rw [eq]
      exact ⟨(congrArg Ena.Device.adminHead same).trans head,(Option.some.inj hit).symm.trans val⟩
  have keep : Frame (Window enaAqBase 2048) m (DmaRun.captureStep cfg d m).ram :=
    (DmaRun.capture_inputs cfg d m).2.mono fun _ hp => .inl hp
  rw [pos.1,pos.2]
  refine ⟨?_,_,(bytes.frame (by omega) keep).read (by omega),safe⟩
  have bound : h+1 < 65536 := by omega
  have delta : (h+1+65536-h%65536)%65536 = 1 := by omega
  simp [advance,guard,bound,delta]

theorem Signalled.cover (out : Signalled w e sig s a ret h cmd i b j c)
    (start : NicExec.BeforePost e sig model i b) (free : b.nic.dev.ctrl.adminTail = none)
    (head : b.nic.dev.adminHead = h) (small : h < 13)
    (safe : DmaRun.SafeCommand (wire h cmd)) :
    Span e sig (RunIngress.BootCheck e sig) i b j c := by
  obtain ⟨_,_,_,path,_,_,_,sent⟩ := out.atBell
  obtain ⟨k,x,obs,rfl,f⟩ := sent.last
  obtain ⟨bell,empty,old,prep⟩ := start.noBuffers.coverFree free path
    fun q => ⟨q.1.live.quiet.2.2,q.1.commandEdge⟩
  obtain ⟨pre,idle,now,pauses⟩ := bell.coverFree empty f.pauses
    fun q => ⟨q.1.tracked.quiet.2.2,q.1.commandEdge⟩
  have bar := (DmaRun.poll_result f.issued.edge f.retired).1.trans f.event
  have admin := captureAdmin bar idle (now.trans (old.trans head)) small f.wireBytes safe
  exact (prep.trans pauses).snoc f.issued.edge
    (pre.guards f.issued.edge (.door (.inl rfl) f.event f.retired) f.retired (fun _ => admin))

end NicAdmin.Submit

end Kernel.Proofs.Direct
