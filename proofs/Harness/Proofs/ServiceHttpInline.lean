import Harness.Proofs.ServiceHttpTrim

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.Inline
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (CStringAt)
open Ulib (cByte cMove cNext byteEq)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {xs ys : Bytes} {x : UInt8}
    {top advance stop no yes : Nat} {r : Reg} {mask : List Reg}
    {left right : X86.State σ → Word}

omit [Bindings] in
theorem equalCons (x : UInt8) (xs ys : Bytes) :
    equal (x :: xs) (lower x :: ys) = equal xs ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [equal,List.map_cons,beq_iff_eq,List.cons.injEq,true_and]

omit [Bindings] in
theorem equalMismatch (x : UInt8) (xs ys : Bytes) (ne : lower x ≠ ys.headD 0) :
    equal (x::xs) ys = false := by
  have diff : (x::xs).map lower ≠ ys := by
    intro eq
    rw [← eq] at ne
    exact ne rfl
  exact beq_eq_false_iff_ne.mpr diff

omit [Bindings] in
theorem upperMismatch (x y : UInt8) (no yes : Nat) :
    (if !(sx (lower x) == sx y) then no else yes) =
    (if lower x = y then yes else no) := by
  simp [sxEqual]

theorem nilTest {p : Word} (v : CStringAt s p ys) :
    (ys.headD 0 = 0) ↔ equal [] ys = true := by
  cases ys with
  | nil => exact iff_of_true rfl rfl
  | cons y ys =>
    have nz : y ≠ 0 := fun e => v.clean (List.mem_cons.mpr (.inl e.symm))
    exact iff_of_false nz (by simp [equal])

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.Inline
