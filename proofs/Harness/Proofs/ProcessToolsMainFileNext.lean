import Harness.Proofs.ProcessToolsMainFileTrap

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i : Nat} {v : BitVec 32} {e : Entry}
    {z u b : CPU} {op : FileOp}

theorem FileTrap.inRange (h : FileTrap r k j z u e op) : op.inRange e := by
  cases h with
  | writing _ _ trap => exact trap.remaining
  | opening _ | closing _ _ | mode _ _ => exact True.intro

def FileDestination (r : KernelRun) (k l : Nat) (z t : CPU) (e : Entry) :
    Sum Bool FileOp → Prop
  | .inl ok => FileDone z t ok
  | .inr next => FileTrap r k l z t e next

theorem FileTrap.back (h : FileTrap r k j z u e op) (row : SavedCall z i e v)
    (facts : InstallFacts r k n) (lo : k ≤ j) (bound : l ≤ k+n)
    (active : Active r j 1 u) (call : Call large r.state 1 j)
    (next : Next r.state 1 j l) (post : Resumed u b)
    (result : gpr b 0 = (r.state l).cpu.GPR[0]) (valid : op.valid e (gpr b 0)) :
    ∃ t, Path OffGate b t ∧ FileDestination r k l z t e (op.after e (gpr b 0)) := by
  have mem := row.call.mem
  have entry := List.mem_of_getElem? row.call.entry
  have args := (h.arguments row facts lo (Nat.lt_of_lt_of_le next.order bound) active call 0).1
  cases h with
  | opening trap =>
    obtain ⟨y,path,hit⟩ := trap.back post
    rcases hit with ⟨bad,done⟩ | ⟨good,full⟩
    · rw [FileOp.after,ite_eq_left bad]
      exact ⟨y,path,done⟩
    have named : ToolIO.WorkPath (r.state j) 1 (r.state j).cpu.GPR[7].toNat
        (Workspace.work e.path) := args.2.1
    obtain ⟨fd,held⟩ := FileRef.start (e := e) facts.kernel facts.cov facts.files facts.two lo
      bound call next (active.rax.trans trap.nr) named result good
    rw [fd] at full
    obtain ⟨s,start,writing⟩ := full.enter mem entry
    obtain ⟨t,go,offer⟩ := writing.offer entry
    rw [FileOp.after,good,ite_eq_right (by decide)]
    exact ⟨t,(path.join start).join go,FileTrap.writing held full offer⟩
  | @writing y off held full trap =>
    have one : ProcessView.nr r.state j = 1 := by rw [ProcessView.nr,active.rax,trap.nr]; rfl
    have still := held.next facts.kernel (facts.cov.mono bound) next (fun _ => one)
    cases sign : (gpr b 0).msb with
    | true =>
      obtain ⟨s,path,done⟩ := trap.failure post valid.1 sign
      obtain ⟨t,go,close⟩ := done.close full mem
      rw [FileOp.after,ite_eq_left sign]
      exact ⟨t,path.join go,FileTrap.closing still close⟩
    | false =>
      obtain ⟨pos,limit⟩ := valid.2 sign
      have len := (trap.toWriting.suffix full row.call).2.2
      have le : (gpr b 0).toNat ≤ e.size-off := by
        rw [← len]
        exact Nat.le_trans limit (Nat.min_le_left _ _)
      obtain ⟨s,path,again | ⟨all,done⟩⟩ := trap.success post entry valid.1 sign pos le
      · obtain ⟨t,go,offer⟩ := again.offer entry
        rw [FileOp.after,sign,ite_eq_right (by decide),ite_eq_right (Nat.ne_of_lt again.remaining)]
        exact ⟨t,path.join go,FileTrap.writing still full offer⟩
      · obtain ⟨t,go,close⟩ := done.close full mem
        rw [FileOp.after,sign,ite_eq_right (by decide),ite_eq_left all]
        exact ⟨t,path.join go,FileTrap.closing still close⟩
  | closing _ trap =>
    obtain ⟨s,path,hit⟩ := trap.back post
    rcases hit with ⟨bad,done⟩ | ⟨good,change⟩
    · rw [FileOp.after,ite_eq_left bad]
      exact ⟨s,path,done⟩
    obtain ⟨a,t,go,chmod⟩ := change.enter mem
    rw [FileOp.after,good,ite_eq_right (by decide)]
    exact ⟨t,path.join go,FileTrap.mode change chmod⟩
  | mode pre trap =>
    have resume : Wrapper.Resumed u b := by
      refine ⟨post.ready,post.ip,post.mem,?_⟩
      intro d hd
      exact post.regs d ((show ∀ d ∈ libFixed, d ∈ unchangedRegs by decide) d hd)
    exact trap.finish pre mem resume

end JobChannel.HTTPS.Agent.ProcessTools.Main
