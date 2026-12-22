import Harness.Proofs.ServiceHttpFieldCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Harness (literal)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd)
open ToolsArgs (CStringAt)
open Ulib (cMove)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j k n : Nat} {h : Fields} {ans : Option Fields}
    {xs ys name value : Bytes} {x : Word}

def Handled (s : X86.State σ) (n : Nat) : Option Fields → Prop
  | none => ∃ t, Local s t 0x2164 56 ∧ gpr t 13 = 0
  | some a => ∃ t, Local s t 0x2060 56 ∧ Pending t n a

theorem Handled.failure (p : Local s t 0x2164 k) (zero : gpr t 13 = 0)
    (small : k ≤ 56 := by decide) : Handled s n none := ⟨t,p.widen 56 small,zero⟩

theorem Local.sameRegs (q : FrameAt s i) (p : Path s t j) (g : gpr t = gpr s) :
    Local s t j 0 := .path q p (congrFun g 4) (congrFun g 5)

theorem Pending.sameRegs (a : Pending s n h) (q : FrameAt s i)
    (p : Path s t j) (g : gpr t = gpr s) : Pending t n h :=
  a.path q (.sameRegs q p g) (fun _ _ => congrFun g _)

theorem ValueAt.valueBelow (a : ValueAt s x name value) :
    x.toNat + value.length + 1 ≤ globalEnd := Nat.le_trans a.high (by decide)

theorem ValueAt.nameBelow (a : ValueAt s x name value) :
    lineBuf.toNat + name.length + 1 ≤ globalEnd :=
  Nat.le_trans a.low (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt a.valueBelow))

omit [Bindings] in
theorem boolWord_eq (b : Bool) : ((boolWord b).setWidth 32 == 0) = !b := by
  cases b <;> rfl

omit [Bindings] in
theorem testFlag (b : Bool) : (flagWord b == 0) = !b := by cases b <;> rfl

omit [Bindings] in
theorem testMode (m : Option Mode) :
    ((countedFlag m ||| chunkFlag m) == 0) = !m.isSome := by
  cases m with
  | none => rfl
  | some x => cases x <;> simp [countedFlag,chunkFlag]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
