import Harness.Proofs.CopyLookup
import Harness.Proofs.HybridLeaf

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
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

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

structure CopyPhase (r : KernelRun) (k l : Nat) (root ip : Word) : Prop where
  dest : Reached r l root ip
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  high : Held r k l
  kept : ∀ j, j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 14 ∨ j = 15 →
    reg (stage r l) j = reg (stage r k) j

theorem resolve (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (mapped : IsMapped live buf.toNat) (pos : 0 < n) (cap : n ≤ 4096) :
    CopyPhase r k (k+46) root (atLoop d 0x205a0d) ∧
      reg (stage r (k+46)) 12 = userAt (homeOf who) buf := by
  obtain ⟨beginAt,di,si⟩ := findRoot o cur pos cap
  have room := cur.room.move fun _ c => c.transport beginAt.still.frame
  have call := findLeaf o beginAt.dest (beginAt.kept 4 (by decide)) room
  let sp := reg (stage r k) 4
  have bound : (sp-8).toNat + 8 = sp.toNat := stackBelow room.fst
  have size : sp.toNat ≤ 0x1600000 := by have := cur.idx.hi; unfold sp; omega
  have front : Flow r k (k+5) (StackPart sp) :=
    (Flow.plain beginAt.still).trans (Flow.push call (Nat.le_of_eq bound))
  obtain ⟨back,ax,fl⟩ := translate_leaf_base (ret := atLoop d 0x205a05)
    o call.dest call.ptr ⟨call.keep call.entry,call.top⟩
    (room.rest.move fun _ => call.keep) (by cases d <;> decide)
    (by rw [call.regs 7 (by decide),di]) ((call.regs 6 (by decide)).trans si)
    (words.move (stackStatic front).frame) (keptTables (stackHigh front size).ram sparse) mapped
  obtain ⟨exit,pa⟩ := translated o back.dest ax mapped
  have body : Flow r k (k+46) (StackPart sp) :=
    (front.trans (fl.allow fun x hx => ⟨hx.1,by have h : x.toNat < (sp-8).toNat := hx.2; omega⟩)).trans (.plain exit.still)
  refine ⟨⟨exit.dest,body,stackHigh body size,?_⟩,pa⟩
  intro j hj
  rw [exit.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)]
  by_cases four : j = 4
  · rw [four,back.ptr,BitVec.sub_add_cancel]
  rw [back.keep j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide) four,call.regs j four,
    beginAt.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)]

end Transfer
end JobChannel.HTTPS.Agent.Low
