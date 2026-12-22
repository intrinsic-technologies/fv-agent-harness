import Harness.Proofs.ProcessWorkRunChildCalls
import Kernel.Proofs.FileExecResult

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.Harness
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open ProcessView (Call Next User link)
open ProcessTools (Issued CallReturn)
open ChildCreate (Binding)
open ToolsShared Harness.Spec.Runtime Harness.Spec.Headline
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {q row : Fin 16} {j l k n b h : Nat} {s : CPU}

private theorem execNonzero (w : Trace r q k n b h) (image : ToolIO.ToolsImage r k h q)
    (big : 3 ≤ q.val) (v : Visit r q b h j s) (issued : Issued r q j s)
    (number : gpr s 0 = 23) {t : Nat} (before : t < h)
    (pub : ProcessView.Files.Applied r.state j t) : (r.state t).cpu.GPR[0] ≠ 0 := by
  have other : q ≠ 1 := by intro eq; subst q; exact (by decide : ¬ 3 ≤ (1 : Fin 16).val) big
  intro zero
  exact (image.resolve_left other).2.2 ⟨j,t,Nat.le_trans w.low v.lo,before,issued.call,
    w.stays j v.lo v.hi,v.active.rax.trans number,pub,zero⟩

private theorem execReturn (w : Trace r q k n b h) (image : ToolIO.ToolsImage r k h q)
    (big : 3 ≤ q.val) (v : Visit r q b h j s) (issued : Issued r q j s)
    (number : gpr s 0 = 23) (files : ProcessView.Files.History large r.state k (k+n))
    (le : l ≤ h) (next : Next r.state q j l) :
    CallReturn r q j l ∧ (r.state l).cpu.GPR[0].toInt < 0 := by
  have lo := Nat.le_trans w.low v.lo
  have hi := Nat.le_trans le (Nat.le_of_lt w.high)
  have num := v.active.rax.trans number
  have isFile : ProcessView.Files.Number (r.state j) q := by
    left
    rw [num]
    decide
  obtain ⟨t,lt,pub,same,_⟩ := files.returned q j l lo hi issued.call isFile next
  have nz := execNonzero w image big v issued number (Nat.lt_of_lt_of_le lt le) pub
  have result := (files.applied q j t lo (Nat.le_trans (Nat.le_of_lt lt) hi)
    issued.call isFile pub).result
  have neg : (r.state l).cpu.GPR[0].toInt < 0 := by
    rw [same]
    rcases result with neg | ok
    · exact neg
    rw [ProcessView.Files.Success,num] at ok
    exact (nz (BitVec.eq_of_toNat_eq ok.1)).elim
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : Call pin r.state q j := by rw [pin_eq_pinned]; exact issued.call
  have fetch := ProcessSwitch.callClear boot (w.cov.mono hi) next call
  rcases ProcessTools.next_call w.kernel w.cov w.pv lo hi next issued.call with
    ⟨regs,frame⟩ | ⟨_,zero⟩
  · have failed : ProcessView.nr r.state j = 23 ∧ (r.state l).cpu.GPR[0] ≠ 0 :=
      ⟨congrArg BitVec.toNat num,fun zero => nz (same.symm.trans zero)⟩
    exact ⟨⟨next,issued.call,regs,frame (.inr failed),ProcessTools.returned_clear regs fetch⟩,neg⟩
  exact (nz (same.symm.trans zero)).elim

private theorem execWriter (resolve : ProcessPath.Plan) (validate : ProcessFiles.Exec.Validate)
    (commit : ProcessFiles.Exec.Commit) (safe : ProcessFilePool.SafeReply)
    (cov : r.Covered l) (issued : Issued r q j s)
    (number : (r.state j).cpu.GPR[0] = 23) (next : Next r.state q j l)
    (live : ∀ u, j ≤ u → u ≤ l → Transport.live link (r.state u) q)
    (nonzero : ∀ t, t < l → ProcessView.Files.Applied r.state j t → (r.state t).cpu.GPR[0] ≠ 0)
    (writer : Binding (r.state j) q 1 row true) : Binding (r.state l) q 1 row true := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : Call pin r.state q j := by rw [pin_eq_pinned]; exact issued.call
  have sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay boot
  obtain ⟨entry,_,_,sys⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt next.order))
  have user := next.stop.1
  unfold Harness.Spec.Runtime.Run.state at user
  rw [sim.state cov] at user
  have covered := sim.covered.mp cov
  obtain ⟨t,le,pub,out⟩ := ProcessFiles.Exec.applied resolve validate commit entry sys
    (by rw [← pre]; exact congrArg BitVec.toNat number) covered next.order (.inl user)
  rcases out with refused | success
  · obtain ⟨m,x,bound,long,_,answer,_,kept,_⟩ :=
      ProcessFiles.Exec.savedBeforeUser safe entry sys refused (covered.mono le) le user
    have jt := pub.order
    have rest := answerSlots childApproach BlockFrame.atUser cov next.stop live next
      Quiet.refl (by omega) bound answer
    apply (rest.binding 1 row true).mpr
    have tables : Kernel.Proofs.Direct.Frame FsRun.TableBytes
        (Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial j).cpu.external
        x.cpu.external := kept.mono fun _ hp => .inl hp
    apply (ChildCreate.binding_iff (x := Kernel.Proofs.Checked.Execution.traceWith
      r.env r.signals r.initial j) (y := x) (FsRun.TableBytes.channels tables) q 1 row true).mpr
    rw [← pre]
    exact writer
  have lt : t < l := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    subst t
    exact absurd ((pub.kernel l pub.order (Nat.le_refl _)).symm.trans user) (by decide)
  apply False.elim
  apply nonzero t lt (ProcessFiles.physicalApplied sim (cov.mono le) pub)
  unfold Harness.Spec.Runtime.Run.state
  rw [sim.state (cov.mono le)]
  exact success.1

theorem Visit.refused (v : Visit r q b h j s) (w : Trace r q k n b h)
    (resolve : ProcessPath.Plan) (validate : ProcessFiles.Exec.Validate)
    (commit : ProcessFiles.Exec.Commit) (safe : ProcessFilePool.SafeReply)
    (files : ProcessView.Files.History large r.state k (k+n))
    (image : ToolIO.ToolsImage r k h q) (big : 3 ≤ q.val)
    (issued : Issued r q j s) (number : gpr s 0 = 23)
    (ip : s.RIP = pcAt 0x2141) (earlier : j < h)
    (live : ∀ u, b ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (writer : Binding (r.state j) q 1 row true) :
    ∃ l t, Next r.state q j l ∧ Visit r q b h l t ∧ t.RIP = pcAt 0x2143 ∧
      t.external = s.external ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 ∧
      (gpr t 0).toInt < 0 ∧ Binding (r.state l) q 1 row true := by
  obtain ⟨l,le,next⟩ := w.next v earlier
  obtain ⟨ret,neg⟩ := execReturn w image big v issued number files le next
  have hi := Nat.le_trans le (Nat.le_of_lt w.high)
  have out := execWriter resolve validate commit safe (w.cov.mono hi) issued
    (v.active.rax.trans number) next
    (fun u lo upper => live u (Nat.le_trans v.lo lo) (Nat.le_trans upper le))
    (fun _ lt => execNonzero w image big v issued number (Nat.lt_of_lt_of_le lt le)) writer
  have noOut : ∀ x, ¬ ProcessView.output (r.state j) q x := by
    intro x
    rw [ProcessView.output,v.active.rax,number]
    exact id
  obtain ⟨pc,zero⟩ := issued.returned ret.regs
  have active := ret.resume w.pv (Nat.le_trans w.low v.lo) hi v.active.toSample noOut zero
  rw [ip] at pc
  refine ⟨l,_,next,v.later next le active,pc,rfl,?_,?_,neg,out⟩
  · change (r.state l).cpu.GPR[4] = gpr s 4
    rw [ret.regs.gpr 4 (by decide) (by decide)]
    exact (v.active.equal.regs.gpr 4).symm
  · change (r.state l).cpu.GPR[5] = gpr s 5
    rw [ret.regs.gpr 5 (by decide) (by decide)]
    exact (v.active.equal.regs.gpr 5).symm

end Harness.Proofs.ProcessWorkRun.Child
