import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessToolsParent
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open ProcessResults (Live Entry Past Request Resume Output)

structure SafeRequest (r : KernelRun) (j : Nat) (a : Tools.Action) : Prop where
  openFile : nr r.state j = 4 → a.tool ≠ .run
  close : nr r.state j = 5 → 2 ≤ (r.state j).cpu.GPR[7].toNat
  pipe : nr r.state j = 27 → a.tool = .run ∧ (r.state j).cpu.GPR[6] = 0
  fork : nr r.state j = 22 → a.tool = .run ∧ (r.state j).cpu.RIP = pcAt 0x1c56
  poll : nr r.state j = 30 → ToolIO.NoNetwork (r.state j) 1
  read : nr r.state j = 0 →
    ¬ Kernel.Spec.Guarantees.ProcessView.Endpoint r.state 1 j (Pipes.index _root_.JobChannel.Harness.Pipe.command) false

theorem SafeRequest.classify {r : KernelRun} {j k i pc : Nat} {s : CPU} {a : Tools.Action}
    {f : Frame} (h : SafeRequest r j a) (request : Request s pc)
    (here : Active r j 1 s) (issue : Issued r 1 j s)
    (current : ToolIO.Accepted r k j i f a) : ParentCall r k j := by
  by_cases pipe : nr r.state j = 27
  · obtain ⟨tool,flags⟩ := h.pipe pipe
    exact .pipe pipe ⟨i,f,a,current,tool⟩ flags
  by_cases fork : nr r.state j = 22
  · obtain ⟨tool,ip⟩ := h.fork fork
    exact .fork fork ⟨i,f,a,current,tool⟩ here issue (here.toSample.ip.symm.trans ip)
  have allowed : nr r.state j ∈ [0,1,4,5,8,10,11,15,22,24,27,30] := by
    rw [Kernel.Spec.Guarantees.ProcessView.nr,here.toSample.rax]
    exact request.number
  have slim : ∀ x ∈ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat),
      x ≠ 27 → x ≠ 22 → x ∈ ([0,1,4,5,8,10,11,12,15,24,25,30] : List Nat) := by decide
  refine .ordinary (slim _ allowed pipe fork) ?_
  by_cases poll : nr r.state j = 30
  · exact h.poll poll
  have free : ∀ x ∈ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat),
      x ≠ 34 ∧ x ≠ 35 := by decide
  obtain ⟨one,two⟩ := free _ allowed
  unfold Kernel.Spec.Guarantees.ProcessView.nr at one two poll
  exact ⟨fun eq => one (by rw [eq]; rfl),fun eq => two (by rw [eq]; rfl),
    fun eq => (poll (by rw [eq]; rfl)).elim⟩

structure GuardSession (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (live : Live) : Prop where
  past : ∀ {es j s}, live es j s → Past r k j i f es
  accepted : ∀ {es j s}, live es j s → ToolIO.Accepted r k j i f a
  bound : ∀ {es j s}, live es j s → j ≤ k+n
  active : ∀ {es j s}, live es j s → Active r j 1 s
  route : ∀ {es j s t}, live es j s → Path OffGate s t → ∃ l, j ≤ l ∧ live es l t
  resume : ∀ {es j s pc}, live es j s → Request s pc →
    (∀ h, j ≤ h → h < k+n → live es h s → Call large r.state 1 h → SafeRequest r h a) →
    ∃ e t, j ≤ e.issue ∧ live es e.issue s ∧ Resume r k n e s t pc ∧ live (es ++ [e]) e.resume t

def GuardedBody (r : KernelRun) (k n : Nat) (tool : Tool) : Prop :=
  ∀ {i f a live j s}, GuardSession r k n i f a live → a.tool = tool →
    live [] j s → Entry s f a →
    ∃ es l t result, j ≤ l ∧ live es l t ∧ Output s t result

end JobChannel.HTTPS.Agent.ProcessTools
