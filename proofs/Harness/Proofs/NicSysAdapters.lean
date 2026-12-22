import Harness.Proofs.NicSysJournals

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

theorem Saved.ofCallee (keep : ∀ j, callee j → j ≠ 4 → R r l j = R r k j) : Saved r k l :=
  ⟨keep 3 (by decide) (by decide),keep 5 (by decide) (by decide),keep 12 (by decide) (by decide),
   keep 13 (by decide) (by decide),keep 14 (by decide) (by decide),keep 15 (by decide) (by decide)⟩

theorem Trace.ofFlow (flow : Flow r k l P)
    (cpu : ∀ j, k ≤ j → j < l → CpuOnly r j P) : Trace r k l P := ⟨flow.order,cpu⟩

theorem AbiReturn.ofPacket {accepted : Bool}
    (dest : Reached r l root ret) (flow : Flow r k l P)
    (cpu : ∀ j, k ≤ j → j < l → CpuOnly r j P)
    (ptr : R r l 4 = sp+8) (val : R r l 0 = boolWord accepted)
    (keep : ∀ j, callee j → j ≠ 4 → R r l j = R r k j) :
    AbiReturn r k l root sp ret (boolWord accepted) P :=
  ⟨⟨dest,Trace.ofFlow flow cpu,ptr,val⟩,Saved.ofCallee keep⟩

theorem AbiReturn.ofBudget {paid : Bool} {frames bytes : Word}
    (dest : Reached r l root ret) (flow : Flow r k l (ChargeMask sp paid))
    (cpu : ∀ j, k ≤ j → j < l → CpuOnly r j (ChargeMask sp paid))
    (stack : R r l 4 = sp+8) (restored : R r l 5 = R r k 5) (result : R r l 0 = boolWord paid)
    (initialFrames : D r k 0x62a988 64 = frames) (initialBytes : D r k 0x62a990 64 = bytes)
    (count : (D r l 0x62a988 64).toNat = frames.toNat + (if paid then 1 else 0))
    (total : (D r l 0x62a990 64).toNat = bytes.toNat + (if paid then len.toNat else 0))
    (keep : ∀ j, callee j → j ≠ 4 → j ≠ 5 → R r l j = R r k j) :
    AbiReturn r k l root sp ret (boolWord paid) (ChargeMask sp paid) ∧ Charge r k l len paid := by
  refine ⟨⟨⟨dest,Trace.ofFlow flow cpu,stack,result⟩,Saved.ofCallee ?_⟩,?_⟩
  · intro j hc ne
    by_cases bp : j = 5
    · subst j; exact restored
    · exact keep j hc ne bp
  · unfold Charge; rw [initialFrames,initialBytes]; exact ⟨count,total⟩

theorem txBeforeSubmit (o : Ordinary r) (room : Room sp) (cp : CopyDmaCb r root)
    (answer : TxAnswer r k l root sp ret slot buf len cp cfg) :
    (NoDoorbell r k l ∧ Uncharged r k l) ∨
    ∃ i, Sent r root cp cfg i l sp ret (Roles.procAddr slot) buf len (R r l 0) := by
  rcases answer with ⟨_,tr,_⟩|⟨_,_,_,i,_,_,res⟩
  · have bad : Rejected r k l sp := rejected o room (tr.allow fun _ => Or.inl)
    exact .inl ⟨bad.quietBar,bad.budget⟩
  rcases res with ⟨_,bad⟩|sent
  · exact .inl ⟨bad.quietBar,bad.budget⟩
  · exact .inr ⟨i,sent⟩

end JobChannel.HTTPS.Agent.Low.NicSys
