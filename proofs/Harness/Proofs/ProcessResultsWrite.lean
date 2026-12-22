import Harness.Proofs.ProcessResultsSeries
import Harness.Proofs.ProcessToolsBuffers

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness Harness.Spec.Headline ToolsShared
open Kernel.Spec.Guarantees.ProcessView (nr BytesAt)
open Kernel.Spec.Guarantees.ProcessView.Rings (capacity)
open ProcessTools (buffer_iff Mappings)

variable {r : KernelRun} {k j : Nat} {s : CPU} {addr : Word} {xs : Bytes}
  {α : Type} {reply : Frame → α → Frame} {source : Nat → Frame → α → Prop}
  {rows : List (Frame × α)} {f : Frame} {o : α}

theorem issued (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (req : ToolsElf.Issued s 1 addr xs.length) (area : Area addr xs.length)
    (buf : Resident s.external addr xs) :
    let part := xs.take 4096
    nr r.state j = 1 ∧ (r.state j).cpu.GPR[7] = 1 ∧
      part.length = min (r.state j).cpu.GPR[2].toNat capacity ∧
      BytesAt (r.state j) 1 (r.state j).cpu.GPR[6].toNat part := by
  have ptr : (r.state j).cpu.GPR[6] = addr := by rw [here.regs]; exact req.address
  have count : (r.state j).cpu.GPR[2] = Controller.word (min xs.length 4096) := by
    rw [here.regs]; exact req.length
  refine ⟨?_,by rw [here.regs]; exact req.fd,?_,?_⟩
  · rw [Kernel.Spec.Guarantees.ProcessView.nr,here.regs]
    exact congrArg BitVec.toNat req.number
  · rw [List.length_take,count,Controller.natWord (by omega)]
    unfold capacity
    omega
  · rw [ptr]
    apply (buffer_iff here maps _).mp (buf.take 4096)
    unfold Area at area ⊢
    rw [List.length_take]
    omega

structure AnswerAt (r : KernelRun) (k j : Nat) (source : Nat → Frame → α → Prop)
    (rows : List (Frame × α)) (f : Frame) (o : α) : Prop where
  commands : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k)
  previous : Sources source rows
  current : source rows.length f o

theorem header_offer (row : AnswerAt r k j source rows f o)
    (prior : Pipes.sent r k (j-k) .result = answers reply rows)
    (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (req : ToolsElf.Issued s 1 addr 5) (area : Area addr 5)
    (buf : Resident s.external addr (reply f o).header) :
    nr r.state j = 1 ∧ Offer r k j reply source rows f o [] (reply f o).header := by
  obtain ⟨op,_,count,data⟩ := issued here maps req area buf
  rw [List.take_of_length_le (by change 5 ≤ 4096; decide)] at count data
  refine ⟨op,row.commands,row.previous,row.current,by rw [List.append_nil,prior],
    ?_,by simp [Frame.header],count,data⟩
  exact ⟨(reply f o).body,rfl⟩

theorem body_offer {sent : Bytes} (row : AnswerAt r k j source rows f o)
    (split : (reply f o).body = sent ++ xs) (more : xs ≠ [])
    (prior : Pipes.sent r k (j-k) .result =
      answers reply rows ++ ((reply f o).header ++ sent))
    (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (req : ToolsElf.Issued s 1 addr xs.length) (area : Area addr xs.length)
    (buf : Resident s.external addr xs) :
    nr r.state j = 1 ∧ Offer r k j reply source rows f o
      ((reply f o).header ++ sent) (xs.take 4096) := by
  obtain ⟨op,_,count,data⟩ := issued here maps req area buf
  refine ⟨op,row.commands,row.previous,row.current,prior,?_,?_,count,data⟩
  · refine ⟨xs.drop 4096,?_⟩
    rw [List.append_assoc,List.take_append_drop,List.append_assoc,Frame.bytes,split]
  · apply List.length_pos_iff.mp
    rw [List.length_take]
    have := List.length_pos_iff.mpr more
    omega

end JobChannel.HTTPS.Agent.ProcessResults
