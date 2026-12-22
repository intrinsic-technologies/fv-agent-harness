import Harness.Proofs.ControllerTransferQueues

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Core
open Kernel.Spec Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness Controller Controller.Dispatch
open Pipes (Tape Checked coreBytes acquired issued)
open X86.Machine JobChannel.Startup
open JobChannel.Controller.Writing
open JobChannel.Startup.Virtual
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {r : KernelRun} {k n i j t l : Nat} {d e : Pipe} {log : Tape} {data more : Bytes}
open JobChannel.CoreTransfer JobChannel.Gate
open _root_.JobChannel.Harness.Isolation (Flow)
open Traffic.Atomic (Vacant state Good)
variable {input old raw unused : Bytes} {c c' : Traffic.Channel} {f : Flow} {peer : Nat}
  {s a z origin : CPU} {v : BitVec 64} {signals rest : List Signal} {back : Bool}
variable {p q : Ports} {net results : Bytes}

theorem Visit.cycle (h : Visit log origin d i origin p.schedule j z rest back data)
    (fd : dword origin 7 = BitVec.ofNat 32 d.fd) (ok : Checked r k log n)
    (le : j ≤ n) (pre : Same r k i p)
    (previous : Queues p (Pipes.sent r k n .reply) (Pipes.sent r k n .result)) :
    ∃ q, Cycle origin p z q back ∧ q.schedule = rest ∧
      Queues q (Pipes.sent r k n .reply) (Pipes.sent r k n .result) ∧
      Matches r k i j p q := by
  cases d with
  | request =>
    obtain ⟨out,moves,space,exactBytes⟩ := h.write .request previous.request
    refine ⟨{p with request := out, schedule := rest},.request fd moves,rfl,
      ⟨space,previous.reply,previous.command,previous.result⟩,?_⟩
    refine h.batch.matched ok le ?_ ?_
    · exact exactBytes
    intro e different; cases e <;> first | rfl | exact absurd rfl different
  | reply =>
    have fuel := h.batch.available ok le rfl pre
    obtain ⟨out,moves,space,exactBytes⟩ := h.read .reply previous.reply fuel
    refine ⟨{p with reply := out, schedule := rest},.reply fd moves,rfl,
      ⟨previous.request,space,previous.command,previous.result⟩,?_⟩
    refine h.batch.matched ok le ?_ ?_
    · exact exactBytes
    intro e different; cases e <;> first | rfl | exact absurd rfl different
  | command =>
    obtain ⟨out,moves,space,exactBytes⟩ := h.write .command previous.command
    refine ⟨{p with command := out, schedule := rest},.command fd moves,rfl,
      ⟨previous.request,previous.reply,space,previous.result⟩,?_⟩
    refine h.batch.matched ok le ?_ ?_
    · exact exactBytes
    intro e different; cases e <;> first | rfl | exact absurd rfl different
  | result =>
    have fuel := h.batch.available ok le rfl pre
    obtain ⟨out,moves,space,exactBytes⟩ := h.read .result previous.result fuel
    refine ⟨{p with result := out, schedule := rest},.result fd moves,rfl,
      ⟨previous.request,previous.reply,previous.command,space⟩,?_⟩
    refine h.batch.matched ok le ?_ ?_
    · exact exactBytes
    intro e different; cases e <;> first | rfl | exact absurd rfl different

end JobChannel.HTTPS.Agent.Core
