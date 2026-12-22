import Harness.Proofs.ProcessCoreWalk
import Harness.Proofs.Controller.ReadSpan

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86Proofs Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Gate JobChannel.CoreTransfer JobChannel.Controller.Writing
open JobChannel.Broker.Linked.Binary (driveSP)
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n off ret : Nat} {ed : Edition}
  {s a caller : CPU} {q : Ports} {x : BitVec 64} {d : Pipe} {data : Bytes}

theorem Missing.copy (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s a) (inv : Invocation (Built.image ed) caller a off ret [] d x data)
    (sp : stackPtr caller = driveSP)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (dead : Compiled.incoming (pcAt ret) = 0) :
    ∃ rs t q', Cycle a {q with schedule := rs} t q' true ∧ Missing r k n P t q' := by
  have atEntry : stackPtr a = driveSP - 8 := by rw [inv.call.sp,pushAddr,sp]
  exact (h.travel run path).cycle run.trace run.visits inv
    (Slot2.lowSpan (Nat.le_trans (by decide) range.1) range.2)
    (fun _ => Slot2.inputSeparated atEntry range.1 range.2) dead

theorem Missing.request (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s a)
    (inv : Invocation (Built.image ed) caller a off ret [] .request x data)
    (sp : stackPtr caller = driveSP)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ rs w unused c,
      Outbox.Flush a .request .request a rs w unused true q.request c ∧
      Missing r k n P w {q with request := c, schedule := unused} := by
  obtain ⟨rs,w,_,cycle,more⟩ := h.copy run path inv sp range dead
  cases cycle with
  | request _ e => exact ⟨rs,_,_,_,e,more⟩
  | reply val => rw [inv.args.fd] at val; contradiction
  | command val => rw [inv.args.fd] at val; contradiction
  | result val => rw [inv.args.fd] at val; contradiction

theorem Missing.reply (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s a)
    (inv : Invocation (Built.image ed) caller a off ret [] .reply x data)
    (sp : stackPtr caller = driveSP)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ rs w unused c,
      Inbox.Pull a .reply .reply a rs w unused true q.reply c ∧
      Missing r k n P w {q with reply := c, schedule := unused} := by
  obtain ⟨rs,w,_,cycle,more⟩ := h.copy run path inv sp range dead
  cases cycle with
  | request val => rw [inv.args.fd] at val; contradiction
  | reply _ e => exact ⟨rs,_,_,_,e,more⟩
  | command val => rw [inv.args.fd] at val; contradiction
  | result val => rw [inv.args.fd] at val; contradiction

theorem Missing.command (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s a)
    (inv : Invocation (Built.image ed) caller a off ret [] .command x data)
    (sp : stackPtr caller = driveSP)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ rs w unused c,
      Outbox.Flush a .command .command a rs w unused true q.command c ∧
      Missing r k n P w {q with command := c, schedule := unused} := by
  obtain ⟨rs,w,_,cycle,more⟩ := h.copy run path inv sp range dead
  cases cycle with
  | request val => rw [inv.args.fd] at val; contradiction
  | reply val => rw [inv.args.fd] at val; contradiction
  | command _ e => exact ⟨rs,_,_,_,e,more⟩
  | result val => rw [inv.args.fd] at val; contradiction

theorem Missing.result (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s a)
    (inv : Invocation (Built.image ed) caller a off ret [] .result x data)
    (sp : stackPtr caller = driveSP)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ rs w unused c,
      Inbox.Pull a .result .result a rs w unused true q.result c ∧
      Missing r k n P w {q with result := c, schedule := unused} := by
  obtain ⟨rs,w,_,cycle,more⟩ := h.copy run path inv sp range dead
  cases cycle with
  | request val => rw [inv.args.fd] at val; contradiction
  | reply val => rw [inv.args.fd] at val; contradiction
  | command val => rw [inv.args.fd] at val; contradiction
  | result _ e => exact ⟨rs,_,_,_,e,more⟩

end JobChannel.HTTPS.Agent.ProcessCore
