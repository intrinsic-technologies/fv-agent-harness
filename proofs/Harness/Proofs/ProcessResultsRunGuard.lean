import Harness.Proofs.ProcessResultsRunReport
import Harness.Proofs.ProcessResultsDecimalGuardSpec
import Harness.Proofs.ResultErrorGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

private theorem guardedSigning (signed : Decimal.GuardedSigned) : Signing True := by
  intro s a xs ret buf room dst call low
  obtain ⟨t,done,path⟩ := signed buf room dst call low
  exact ⟨t,done,fun _ => path⟩

private theorem guardedDiagnostics (errors : GuardedErrorCall) : Diagnostics True := by
  intro s a ret xs path name v call low room space buf tag val str len
  obtain ⟨t,done,steps⟩ := errors call low room space buf tag val str len
  exact ⟨t,done,fun _ => steps⟩

theorem guardedTails (errors : GuardedErrorCall) (signed : Decimal.GuardedSigned)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20) :
    GuardedTails where
  pipe entry parent code bad zero := by
    obtain ⟨u,path,out⟩ := pipeError (guardedDiagnostics errors) entry parent code bad zero
    exact ⟨u,path.guarded trivial,out⟩
  fork entry parent code := by
    obtain ⟨u,path,out⟩ := forkError (guardedDiagnostics errors) entry parent code
    exact ⟨u,path.guarded trivial,out⟩
  wait := by
    intro s t f a pid v out entry parent result last child positive count bound data
    obtain ⟨u,cursor,regs⟩ := lastCursor parent result child last
    have start : Steps True t u := .late cursor.route
    have branch := parent.after cursor regs
    unfold waitResult
    by_cases same : v = pid
    · rw [ite_eq_left same] at branch ⊢
      let status := memLoad t.external (gpr t 5 + (-128#64)) 32
      have val : (gpr u 14).toInt = Int.ofNat pid.toNat := by
        rw [regs,child]
        exact (Int.toNat_of_nonneg (Int.le_of_lt positive)).symm
      have copy : memLoad u.external (gpr u 5 + (-128#64)) 32 =
          BitVec.ofNat 32 status.toNat := by
        rw [cursor.mem,regs,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      obtain ⟨z,tail,output⟩ := reportSteps (out := out) (guardedSigning signed) signedLength
        entry branch val status.isLt copy (by rw [regs]; exact count) bound
        (by rw [cursor.mem]; exact data)
      exact ⟨z,(start.join tail).guarded trivial,output⟩
    · rw [ite_eq_right same] at branch ⊢
      obtain ⟨z,tail,output⟩ := waitError (guardedDiagnostics errors) entry branch
        ((congrArg BitVec.toInt (congrFun regs 0)).trans result)
      exact ⟨z,(start.join tail).guarded trivial,output⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run
