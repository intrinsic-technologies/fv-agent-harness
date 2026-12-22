import Harness.Proofs.ProcessResultsEditBranches
import Harness.Proofs.ProcessResultsEditCommands
import Harness.Proofs.ProcessResultsEditChmod
import Harness.Proofs.ProcessResultsEditRename
import Harness.Proofs.ProcessResultsEditReject

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

open ToolsEffects (body19ceFound body1e7fFound)

private theorem modeSize {xs : Bytes} {m : Nat} (mode : Workspace.mode xs = some m) :
    xs.length ≤ 4 := by
  by_cases bad : xs.length > 4
  · simp [Workspace.mode,bad] at mode
  · omega

theorem chmodReply :
    ∀ {r k e s t f a m}, Entry s f a → a.tool = .chmod → Workspace.mode a.value = some m →
    Returned r k e (.chmod (Workspace.work a.first) m) s t 0x1f97 a →
    Resident t.external 0x100030210 (ToolsArgs.outputs a).value →
    EditReply s t (ResultIO.formatted a (observation .chmod (e.code r))) := by
  intro r k e s t f a m entry tool mode ret bytes
  have valid := Tools.prepare_safe entry.prepared
  obtain ⟨u,branch,regs⟩ := chmodBranch
    ⟨ret.ready,ret.ip,wide,ret.buf.image.code body1e7fFound⟩
  have sp : stackPtr u = stackPtr t := by change gpr u 4 = _; rw [regs]; rfl
  have room : ToolsShared.Room u := by
    rw [ToolsShared.Room,sp]
    exact ret.toAtReply.room entry
  have low : 0x103ef0120 ≤ (stackPtr u).toNat := by
    rw [sp,ret.sp]
    exact Nat.le_trans (by decide) entry.low
  have buf := ret.buf.same branch.mem
  have path : Source u 0x10002c0d0 a.first.bytes :=
    .path valid.first.2 (by rw [branch.mem]; exact ret.first)
  have len := valid.first.2.1
  simp only [BitVec.msb_eq_toInt,ret.code,decide_eq_true_eq] at branch
  by_cases neg : e.code r < 0
  · rw [ite_eq_left neg] at branch
    have out := chmodFailure branch.toSite buf room low path.data path.clean len
    rw [regs,ret.code] at out
    rw [observation,ite_eq_left neg]
    exact out.before (chain ret.toAtReply.toSavedSlots (stable branch.mem sp))
      (away branch.route (by decide))
  · rw [ite_eq_right neg] at branch
    have parsed : ToolsArgs.toolArgs f = some a := by
      rw [ToolsArgs.toolArgs_model_matches_prepare,entry.prepared]
    have size := modeSize mode
    have src : Source u 0x100030210 a.value :=
      ⟨by change 0x100003000 ≤ 0x100030210 ∧ 0x100030210 + _ + 1 ≤ _; omega,
        .inl (by decide),.inl (by decide),by rw [branch.mem]; exact bytes,
        (ToolsArgs.toolArgs_value_safe parsed).2.1⟩
    obtain ⟨v,route,out⟩ := chmodSuccess guardedTail branch.toSite buf room path src len (by omega)
    simp only [observation,ite_eq_right neg,ResultIO.formatted,tool]
    exact .done ((away branch.route (by decide)).join route)
      (prepend ret.toAtReply.toSavedSlots (prepend (stable branch.mem sp) out))

theorem chmodReturned (error : Stat.FailureAt207a) : ChmodReturned := by
  intro r k e s t f a m entry tool arg ret bytes
  exact (chmodReply entry tool arg ret bytes).finish error

theorem renameReply :
    ∀ {r k e s t f a dst}, Entry s f a → a.tool = .rename → a.second = some dst →
    Returned r k e (.rename (Workspace.work a.first) (Workspace.work dst)) s t 0x19e6 a →
    Resident t.external 0x100040220 (ToolsArgs.outputs a).second →
    EditReply s t (ResultIO.formatted a (observation .rename (e.code r))) := by
  intro r k e s t f a dst entry tool second ret bytes
  have valid := Tools.prepare_safe entry.prepared
  obtain ⟨u,branch,regs⟩ := renameBranch
    ⟨ret.ready,ret.ip,wide,ret.buf.image.code body19ceFound⟩
  have sp : stackPtr u = stackPtr t := by change gpr u 4 = _; rw [regs]; rfl
  have room : ToolsShared.Room u := by
    rw [ToolsShared.Room,sp]
    exact ret.toAtReply.room entry
  have low : 0x103ef0120 ≤ (stackPtr u).toNat := by
    rw [sp,ret.sp]
    exact Nat.le_trans (by decide) entry.low
  have buf := ret.buf.same branch.mem
  have path : Source u 0x10002c0d0 a.first.bytes :=
    .path valid.first.2 (by rw [branch.mem]; exact ret.first)
  have len := valid.first.2.1
  simp only [BitVec.msb_eq_toInt,ret.code,decide_eq_true_eq] at branch
  by_cases neg : e.code r < 0
  · rw [ite_eq_left neg] at branch
    have out := renameFailure branch.toSite buf room low path.data path.clean len
    rw [regs,ret.code] at out
    rw [observation,ite_eq_left neg]
    exact out.before (chain ret.toAtReply.toSavedSlots (stable branch.mem sp))
      (away branch.route (by decide))
  · rw [ite_eq_right neg] at branch
    have right := valid.second
    rw [ite_eq_left tool] at right
    obtain ⟨p,eq,_,good⟩ := right
    have same : p = dst := Option.some.inj (eq.symm.trans second)
    subst p
    have size := good.1
    have data : Resident u.external 0x100040220 (dst.bytes ++ [0]) := by
      rw [branch.mem]
      simp only [ToolsArgs.outputs,second,Option.map_some,Option.getD_some] at bytes
      exact bytes
    have src : Source u 0x100040220 dst.bytes :=
      ⟨by change 0x100003000 ≤ 0x100040220 ∧ 0x100040220 + _ + 1 ≤ _; omega,
        .inl (by decide),.inl (by decide),data,pathClean good⟩
    obtain ⟨v,route,out⟩ := renameSuccess guardedTail branch.toSite buf room path src len size
    simp only [observation,ite_eq_right neg,ResultIO.formatted,tool,second,Option.map_some,Option.getD_some]
    exact .done ((away branch.route (by decide)).join route)
      (prepend ret.toAtReply.toSavedSlots (prepend (stable branch.mem sp) out))

theorem renameReturned (error : Stat.FailureAt207a) : RenameReturned := by
  intro r k e s t f a dst entry tool arg ret bytes
  exact (renameReply entry tool arg ret bytes).finish error

theorem commands {r : KernelRun} {k n : Nat} (chmod : ChmodPrefix r k n)
    (rename : RenamePrefix r k n) (error : Stat.FailureAt207a) : Commands r k n :=
  commandsOfReplies chmod rename chmodRejected (chmodReturned error) (renameReturned error)

end JobChannel.HTTPS.Agent.ProcessResults.Edit
