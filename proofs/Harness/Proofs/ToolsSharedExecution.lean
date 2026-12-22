import Harness.Proofs.ToolsSharedInvoke
import Harness.Proofs.ToolsRun

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform
open ToolsEffects (Resources firstSite)
open ToolsElf (dispatchCode Selection)

variable {r : KernelRun} {j k l n : Nat} {s t u : CPU} {p : Fin 16}
  {f : Frame} {tool : Tool} {q : Resources}

structure At (r : KernelRun) (k : Nat) (p : Fin 16) (s : CPU) : Prop where
  user : (r.state k).cpu.CPL = 3
  root : (r.state k).cpu.CR3 = c6iMetalLayout.slotPml4 p
  ip : (r.state k).cpu.RIP = s.RIP
  regs : (r.state k).cpu.GPR = s.GPR
  ram : ∀ x : Word, Window.IsMapped pages x.toNat →
    PhysicalMemory.read (fsRam r k) (KernelRamfs.userByte p x 0) = PhysicalMemory.read s.external x

inductive UserSteps (r : KernelRun) (p : Fin 16) : Nat → CPU → Nat → CPU → Nat → Prop where
  | nil {j : Nat} {s : CPU} : At r j p s → UserSteps r p j s j s 0
  | cons {j k l : Nat} {s t u : CPU} {n : Nat} : At r j p s → j < k → stepTo s t →
      UserSteps r p k t l u n → UserSteps r p j s l u (n+1)

theorem UserSteps.path (h : UserSteps r p j s k t n) : Steps s t n := by
  induction h with
  | nil => exact .nil _
  | cons _ _ step _ ih => exact .cons step ih

theorem UserSteps.last (h : UserSteps r p j s k t n) : At r k p t := by
  induction h with
  | nil cut => exact cut
  | cons _ _ _ _ ih => exact ih

theorem UserSteps.time (h : UserSteps r p j s k t n) : j ≤ k := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ ih => omega

structure ParserSpan (r : KernelRun) (j k : Nat) (f : Frame) (gate : CPU) : Prop where
  beginAt : Invoke (atSlot r j) f
  user : UserSteps r 1 j (atSlot r j) k gate beginAt.ticks
  image : SlotImage gate.external.ram

theorem ParserSpan.returned (h : ParserSpan r j k f s) :
    At r k 1 s ∧ Decoded (atSlot r j) s f ∧ ToolsElf.ParserReturn s f ∧ Selection s f := by
  have result := h.beginAt.replay h.user.path
  exact ⟨h.user.last,result,result.select h.image⟩

theorem ParserSpan.verdict (h : ParserSpan r j k f s) :
    ((r.state k).cpu.GPR[0] = 0 ↔ prepare f = none) ∧
    (∀ action, ValidAction f action →
      ∃ a, ArgsLayout a f ∧ OutputAt a s (ToolsArgs.outputs action)) := by
  obtain ⟨actual,decoded,_⟩ := h.returned
  obtain ⟨t,a,_,_,layout,ret,out⟩ := decoded.call
  refine ⟨?_,fun action valid => ⟨a,layout,out _ valid⟩⟩
  rw [actual.regs]
  change gpr s 0 = 0 ↔ _
  rw [ret.value]
  cases prepare f <;> simp

structure Chosen (r : KernelRun) (j k l : Nat) (f : Frame) (gate s : CPU)
    (tool : Tool) : Prop where
  run : ParserSpan r j k f gate
  accepted : (r.state k).cpu.GPR[0] ≠ 0
  tag : f.tag = tool.tag
  branch : Cursor dispatchCode gate s (ToolsElf.target tool)
  scheduled : ∃ n, UserSteps r 1 k gate l s n

theorem Chosen.action (h : Chosen r j k l f t s tool) :
    ∃ a, prepare f = some a ∧ ValidAction f a ∧ a.tool = tool ∧
      (∃ start, ArgsLayout start f ∧ OutputAt start t (ToolsArgs.outputs a)) ∧
      (∃ z, Cursor dispatchCode t z (ToolsElf.target tool) ∧ gpr z = gpr t) := by
  obtain ⟨check,output⟩ := h.run.verdict
  obtain ⟨_,_,_,selection⟩ := h.run.returned
  unfold ToolsElf.Selection at selection
  cases parse : prepare f with
  | none => exact (h.accepted (check.mpr parse)).elim
  | some a =>
    rw [parse] at selection
    obtain ⟨valid,_,branch⟩ := selection
    have id : a.tool = tool := by
      have decode := valid.tool
      rw [h.tag,Tool.decode_tag] at decode
      exact (Option.some.inj decode).symm
    rw [id] at branch
    exact ⟨a,rfl,valid,id,output a valid,branch⟩

theorem wide : 0x100100000 ≤ memoryLimit Mem := by decide

end JobChannel.HTTPS.Agent.ToolsShared
