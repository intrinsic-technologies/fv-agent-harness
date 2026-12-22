import Harness.Proofs.ProcessResultsEmit
import Harness.Proofs.ProcessResultsEncode
import Harness.Proofs.ProcessToolsSample

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open ResultIO (Grounded reply)

variable {r : KernelRun} {k n i j pc count : Nat} {s : CPU} {addr : Word}
  {f : Frame} {o : ResultIO.Observation} {es : List ResultIO.Event} {rows : List (Frame × ResultIO.Observation)}

theorem Issuing.physical (req : Issuing s pc addr count) (atS : ProcessTools.Sample r j 1 s) :
    Issuing {s with GPR := (r.state j).cpu.GPR} pc addr count := by
  refine ⟨⟨req.site.ready.of_fixedPart rfl rfl,req.site.rip,req.site.wide,
    CodeIn.of_external_eq rfl req.site.text⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact atS.rax.trans req.call.number
  · exact (atS.equal.regs.gpr 7).symm.trans req.call.fd
  · exact (atS.equal.regs.gpr 6).symm.trans req.call.address
  · exact (atS.equal.regs.gpr 2).symm.trans req.call.length
  · exact CodeIn.of_external_eq rfl req.call.syscall
  · exact (atS.equal.regs.gpr 13).symm.trans req.limit

theorem HeaderTrap.offer (trap : HeaderTrap s (reply f o))
    (commands : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k))
    (previous : Sources (Grounded r k n) rows)
    (sent : Pipes.sent r k (j-k) .result = answers reply rows)
    (past : Past r k j rows.length f es) (answer : Answer r k j rows.length f es o)
    (call : Call large r.state 1 j) (sample : ProcessTools.Sample r j 1 s)
    (published : Published r k n j) (later : ResultIO.AfterHeader r k n j rows.length f) :
    nr r.state j = 1 ∧ Offer r k j reply (Grounded r k n) rows f o [] (reply f o).header :=
  first_offer commands previous sent past answer call sample.project sample.maps
    (trap.issue.physical sample) (.inr trap.stack) trap.data published later

theorem sampled_chunk {off : Nat} (row : AnswerAt r k j (Grounded r k n) rows f o)
    (sent : Pipes.sent r k (j-k) .result =
      answers reply rows ++ ((reply f o).header ++ (reply f o).body.take off))
    (sample : ProcessTools.Sample r j 1 s)
    (iss : Issuing s 0x2c4 (bump replyBufferAddr off) ((reply f o).body.length-off))
    (buf : ReplyBuffer s (reply f o).body) (lt : off < (reply f o).body.length) :
    nr r.state j = 1 ∧ Offer r k j reply (Grounded r k n) rows f o
      ((reply f o).header ++ (reply f o).body.take off) (((reply f o).body.drop off).take 4096) :=
  chunk_offer row sent sample.project sample.maps (iss.physical sample) (buf.same rfl) lt

end JobChannel.HTTPS.Agent.ProcessResults
