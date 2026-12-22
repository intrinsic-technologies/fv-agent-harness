import Harness.Proofs.ProcessResultsDelivery
import Harness.Proofs.ProcessResultsExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Runtime
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open ProcessTools (Active)
open ToolsElf (outputCode)
open Controller (word natWord32)
open _root_.JobChannel.Harness (Frame)

variable {r : KernelRun} {k n j l off : Nat} {s t : CPU} {f : Frame} {xs : Bytes}

def Stop (s t : CPU) : Prop :=
  ∃ u, ToolsTrace.Cursor outputCode t u 0x55 ∧ dword u 14 = 1 ∧
    stackPtr u = stackPtr s ∧ u.external = s.external

theorem HeaderTrap.returned (h : HeaderTrap s f)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (active : Active r j 1 s) (call : Call large r.state 1 j)
    (ep : ProcessView.Endpoint r.state 1 j resultPipe true) (flag : gpr s 14 = 1) :
    ∃ t, Active r l 1 t ∧ (Stop s t ∨
      Published r k n j ∧ Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result ++ f.header ∧
      ∃ u, ToolsTrace.LocalPath outputCode t u ∧ Payload u f.body 0 ∧ Saved s u) := by
  obtain ⟨t,now,back,out⟩ :=
    delivery (xs := f.header) kernel cov pv lo hi next active call ep h.buf.image
      (pc := 0x25d) (by decide) h.issue (.inr h.stack) h.data
  rw [List.take_of_length_le (by change 5 ≤ 4096; decide)] at out
  refine ⟨t,now,?_⟩
  rcases out with err | ⟨pub,more,code⟩
  · have zero := (back.kept 8 (by decide) (by decide) (by decide) (by decide)).trans h.offset
    have stop : dword t 14 = 1 := by
      rw [dword,back.kept 14 (by decide) (by decide) (by decide) (by decide),flag]; rfl
    obtain ⟨u,path,last,sp⟩ := failedHeader back.site err zero stop
    exact .inl ⟨u,path,last,sp.trans (back.kept 4 (by decide) (by decide) (by decide) (by decide)),
      path.mem.trans back.same⟩
  · exact .inr ⟨pub,more,first_payload h.issue h.offset h.buf back code⟩

theorem Payload.returned (h : Payload s xs off)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : Next r.state 1 j l)
    (active : Active r j 1 s) (call : Call large r.state 1 j)
    (ep : ProcessView.Endpoint r.state 1 j resultPipe true) :
    ∃ t, Active r l 1 t ∧ (Stop s t ∨
      Published r k n j ∧
      Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result ++ (xs.drop off).take 4096 ∧
      ∃ u, ToolsTrace.LocalPath outputCode t u ∧ Saved s u ∧
        ((nextOffset xs off = xs.length ∧ BodyDone u xs) ∨ Payload u xs (nextOffset xs off))) := by
  obtain ⟨area,bytes⟩ := h.buf.suffix h.lt
  obtain ⟨t,now,back,out⟩ :=
    delivery (xs := xs.drop off) kernel cov pv lo hi next active call ep h.buf.image
      (pc := 0x2c4) (by decide) (by rw [List.length_drop]; exact h.req) area bytes
  refine ⟨t,now,?_⟩
  rcases out with err | ⟨pub,more,code⟩
  · have count : dword t 8 = Controller.word32 xs.length := by
      rw [dword,back.kept 8 (by decide) (by decide) (by decide) (by decide)]
      exact h.total
    have index : dword t 9 = Controller.word32 off := by
      rw [dword,back.kept 9 (by decide) (by decide) (by decide) (by decide)]
      exact h.index
    have lt := h.lt
    have limit := h.buf.bound
    have gap : (dword t 9).toNat < (dword t 8).toNat := by
      rw [index,count,natWord32 (by omega),natWord32 (by omega)]
      exact lt
    obtain ⟨u,path,last,sp⟩ := failedPayload back.site err gap
    exact .inl ⟨u,path,last,sp.trans (back.kept 4 (by decide) (by decide) (by decide) (by decide)),
      path.mem.trans back.same⟩
  · rw [List.length_take,List.length_drop,Nat.min_comm] at code
    exact .inr ⟨pub,more,h.advance back code⟩

end JobChannel.HTTPS.Agent.ProcessResults
