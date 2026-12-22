import Harness.Proofs.ProcessToolsOrdinary
import Harness.Proofs.ProcessToolsInvoke
import Harness.Proofs.ProcessToolsAccepted

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees.ProcessView (User Next Call Attribution)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessSlotTransport (ExecClear)
open _root_.JobChannel.Harness (Frame)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i : Nat} {p : Fin 16}
  {s t u : CPU} {f : Frame} {who : Attribution}

def CheckedAt (r : KernelRun) (k j : Nat) : Prop :=
  ((r.state j).cpu.RIP = ToolIO.toolArgsReturnPC → ToolIO.Decoded r k j) ∧
  (ToolIO.Dispatch r j → ToolIO.Decoded r k j ∧ (r.state j).cpu.GPR[0] = 1)

def OffGate (s : CPU) : Prop :=
  s.RIP ≠ ToolIO.toolArgsReturnPC ∧ s.RIP ≠ ToolIO.dispatchPC

def Guarded (f : Frame) (s : CPU) : Prop :=
  (s.RIP = ToolIO.toolArgsReturnPC → Verdict s f) ∧
  (s.RIP = ToolIO.dispatchPC → Verdict s f ∧ gpr s 0 = 1)

theorem OffGate.guarded (off : OffGate s) : Guarded f s :=
  ⟨fun h => (off.1 h).elim,fun h => (off.2 h).elim⟩

theorem OffGate.checked (off : OffGate s) (h : Sample r j 1 s) : CheckedAt r k j :=
  ⟨fun eq => (off.1 (h.ip.symm.trans eq)).elim,fun hit => (off.2 (h.ip.symm.trans hit.2)).elim⟩

theorem Guarded.checked (g : Guarded f s) (h : Sample r j 1 s)
    (now : ToolIO.Current r k j i f) : CheckedAt r k j := by
  refine ⟨fun eq => h.decoded now (g.1 (h.ip.symm.trans eq)),?_⟩
  intro hit
  obtain ⟨v,ok⟩ := g.2 (h.ip.symm.trans hit.2)
  exact ⟨h.decoded now v,h.rax.trans ok⟩

inductive Path (guard : CPU → Prop) : CPU → CPU → Prop
  | nil (s : CPU) : Path guard s s
  | cons {s t u : CPU} : guard s → ToolsTrace.Step s t → Path guard t u → Path guard s u

theorem Path.join {g : CPU → Prop} (a : Path g s t) (b : Path g t u) : Path g s u := by
  induction a with
  | nil => exact b
  | cons test step _ ih => exact .cons test step (ih b)

theorem Path.parser (path : ToolsArgs.ParserRoute s t) : Path (Guarded f) s t := by
  induction path with
  | nil => exact .nil _
  | @cons s t u lt step _ ih =>
    have off : OffGate s := by
      constructor
      · intro eq
        rw [eq] at lt
        exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat < 0x1000018d9) lt
      · intro eq
        rw [eq] at lt
        exact (by decide : ¬ ToolIO.dispatchPC.toNat < 0x1000018d9) lt
    exact .cons off.guarded step ih

structure Selected (f : Frame) (s : CPU) : Prop where
  verdict : Verdict s f
  ip : s.RIP = pcAt (if (_root_.JobChannel.Harness.Tools.prepare f).isSome then 0x18e1 else 0x199b)
  one : s.RIP = ToolIO.dispatchPC → gpr s 0 = 1

theorem Selected.guarded (h : Selected f s) : Guarded f s :=
  ⟨fun _ => h.verdict,fun eq => ⟨h.verdict,h.one eq⟩⟩

theorem Path.advance {g : CPU → Prop} (motion : Follows r k n 1)
    (owns : CommandIssues r k n who) (lo : k ≤ j) (hi : l ≤ k+n)
    (next : Next r.state 1 j l) (h : Active r j 1 s)
    (step : ToolsTrace.Step s t) (guard : g s) (tail : Path g t u) :
    Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
    ∃ v, Active r l 1 v ∧ Path g v u := by
  obtain ⟨miss,advance⟩ := motion j lo (Nat.lt_of_lt_of_le next.order hi) s t h step
  refine ⟨taken_same owns next.start next.away (Nat.le_of_lt next.order) hi
    (fun call _ _ => miss call),?_⟩
  rcases advance l hi next with same | after
  · exact ⟨s,same,.cons guard step tail⟩
  · exact ⟨t,after,tail⟩

structure Parsing (r : KernelRun) (k j i : Nat) (f : Frame) (s t : CPU) : Prop where
  active : Active r j 1 s
  current : ToolIO.Current r k j i f
  path : Path (Guarded f) s t
  result : Selected f t

theorem Parsing.checked (h : Parsing r k j i f s t) : CheckedAt r k j := by
  have g : Guarded f s := by
    cases h.path with
    | nil => exact h.result.guarded
    | cons guard _ _ => exact guard
  exact g.checked h.active.toSample h.current

end JobChannel.HTTPS.Agent.ProcessTools
