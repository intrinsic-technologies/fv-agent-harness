import Harness.Proofs.ProcessResultsCalls
import Harness.Proofs.ProcessResultsBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime ToolsShared
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open ResultIO (Grounded reply)
open ProcessTools (Mappings)
open ToolsElf (headerAddr)

variable {r : KernelRun} {k n j i off : Nat} {s : CPU} {addr : Word} {xs : Bytes}
  {rows : List (Frame × ResultIO.Observation)} {f : Frame} {o : ResultIO.Observation}
  {es : List ResultIO.Event}

def Answer (r : KernelRun) (k j i : Nat) (f : Frame)
    (es : List ResultIO.Event) (o : ResultIO.Observation) : Prop :=
  match Tools.prepare f with
  | none => es = [] ∧ o = .rejected
  | some a => ToolIO.Accepted r k j i f a ∧ ResultIO.Invoke r k a es o

theorem rejected_answer (denied : Tools.prepare f = none) :
    Answer r k j i f [] .rejected := by simp [Answer,denied]

theorem at_header (past : Past r k j i f es) (answer : Answer r k j i f es o)
    (call : Call large r.state 1 j) (here : At r j 1 s)
    (iss : Issuing s 0x25d addr 5) :
    ResultIO.AtHeader r k j i f o := by
  refine ⟨past.lo,past.current,call,?_,?_,?_,es,past.calls,answer⟩
  · rw [here.regs]; exact iss.call.number
  · rw [here.regs]; exact iss.call.fd
  · rw [here.regs]; exact iss.call.length

theorem first_offer
    (commands : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k))
    (previous : Sources (Grounded r k n) rows)
    (sent : Pipes.sent r k (j-k) .result = answers reply rows)
    (past : Past r k j rows.length f es) (answer : Answer r k j rows.length f es o)
    (call : Call large r.state 1 j) (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (iss : Issuing s 0x25d addr 5) (area : Area addr 5)
    (buf : Resident s.external addr (reply f o).header)
    (published : Published r k n j) (later : ResultIO.AfterHeader r k n j rows.length f) :
    nr r.state j = 1 ∧ Offer r k j reply (Grounded r k n) rows f o [] (reply f o).header := by
  have head := at_header past answer call here iss
  have data := (ProcessTools.buffer_iff here maps (bs := (reply f o).header) area).mp buf
  have eq : (r.state j).cpu.GPR[6] = addr := by rw [here.regs]; exact iss.call.address
  have origin := header_grounded head later published (by rw [eq]; exact data)
  exact header_offer ⟨commands,previous,origin⟩ sent here maps iss.call area buf

theorem ReplyBuffer.suffix (buf : ReplyBuffer s xs) (lt : off < xs.length) :
    Area (bump replyBufferAddr off) (xs.drop off).length ∧
    Resident s.external (bump replyBufferAddr off) (xs.drop off) := by
  have size := buf.bound
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  constructor
  · left
    rw [List.length_drop,bump_nat _ _ (by omega),base]
    omega
  · have data : Resident s.external replyBufferAddr (xs.take off ++ xs.drop off) := by
      rw [List.take_append_drop]; exact buf.data
    have tail := data.tail
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at tail
    exact tail

theorem chunk_offer (row : AnswerAt r k j (Grounded r k n) rows f o)
    (sent : Pipes.sent r k (j-k) .result =
      answers reply rows ++ ((reply f o).header ++ (reply f o).body.take off))
    (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (iss : Issuing s 0x2c4 (bump replyBufferAddr off) ((reply f o).body.length-off))
    (buf : ReplyBuffer s (reply f o).body) (lt : off < (reply f o).body.length) :
    nr r.state j = 1 ∧ Offer r k j reply (Grounded r k n) rows f o
      ((reply f o).header ++ (reply f o).body.take off) (((reply f o).body.drop off).take 4096) := by
  obtain ⟨area,data⟩ := buf.suffix lt
  exact body_offer row (List.take_append_drop _ _).symm
    (List.length_pos_iff.mp (by rw [List.length_drop]; omega)) sent here maps
    (by rw [List.length_drop]; exact iss.call) area data

end JobChannel.HTTPS.Agent.ProcessResults
