import Harness.Proofs.HybridCopyIteration

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}
open JobChannel.HTTPS.Agent.Low.Direct (rest atLoop atOffset atCheckedPC directOffset)
open HybridBytes
variable {entry : Nat} {src dst : Nat → Word}

theorem Span.linear (a : Span mem who buf n d pa) (lt : i < n) :
    virtualAt pa + num i = virtualAt (pa+num i) := by
  have lo := Nat.not_lt_of_ge (a.base (by omega)).1
  have lo' : ¬ (pa+num i).toNat < 2^32 := Nat.not_lt_of_ge (a.bounds lt).1
  rw [virtualAt,ite_eq_right lo,virtualAt,ite_eq_right lo',BitVec.add_assoc,BitVec.add_assoc,
    BitVec.add_comm directOffset]

theorem Span.cost (a : Span mem who buf n d pa) (lt : i < n) :
    leafCost (buf+num i) = leafCost buf := by
  unfold leafCost
  rw [a.advance (Nat.le_of_lt lt)]
  rcases (a.allow.resolve_left (by omega)).2 with ⟨lo,hi,_⟩|⟨lo,hi,_⟩
  · rw [ite_eq_left (show Hybrid.baseWindow (buf.toNat+i) from ⟨by omega,by omega⟩),
      ite_eq_left (show Hybrid.baseWindow buf.toNat from ⟨lo,by omega⟩)]
  · rw [ite_eq_right (Hybrid.huge_not_base (slot := who) (va := buf.toNat+i) ⟨by omega,by omega⟩),
      ite_eq_right (Hybrid.huge_not_base (slot := who) (va := buf.toNat) ⟨lo,by omega⟩)]

theorem nextBegins (sp : Span mem who buf n d pa) (lt : i < n) (b : Batch mem src dst n)
    (a : Begins d pa hub src dst) :
    Begins d (pa+num i) (hub+num i) (rest src i) (rest dst i) := by
  constructor
  · rw [rest,Nat.add_zero,←b.source.linear i lt,a.source,←sp.linear lt]
    split <;> rfl
  · rw [rest,Nat.add_zero,←b.target.linear i lt,a.target,←sp.linear lt]
    split <;> rfl

def loopCost (buf : Word) (n : Nat) := (38 + leafCost buf) * visits buf n + 5 * n

theorem copyLoop (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (span : Span (r.state k).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d pa hub src dst) :
    let l := k+loopCost buf n
    Moved r k l src dst n (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    ∃ buf' hub', Cursor r l root who d buf' hub' 0 := by
  have le := (chunkBounds buf pos).2
  have part := batch.take le
  obtain ⟨mv,ptr,next⟩ := iteration o cur map words span pos cap part beginAt
  dsimp only [loopCost]
  by_cases all : chunk buf n = n
  · rw [all] at mv next ptr
    rw [Nat.sub_self] at next
    rw [show visits buf n = 1 by
      unfold visits
      rw [ite_eq_right (by unfold chunk at all; omega)],Nat.mul_one]
    exact ⟨mv,ptr,_,_,next⟩
  have lt : chunk buf n < n := by omega
  have tail := (batch.restOf lt).grow mv.flow
  have size : chunk (buf + num (chunk buf n)) (n - chunk buf n) = n - chunk buf n := by
    have adv := span.advance le
    unfold chunk at *
    omega
  have hi := cur.idx.hi
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  obtain ⟨mv',ptr',done⟩ := iteration o next
    (keepMap mv part top map) (mv.row part words)
    ((span.drop le).transport (mv.table part top))
    (by omega) (by omega) (src := rest src (chunk buf n)) (dst := rest dst (chunk buf n))
    (by rw [size]; exact tail) (nextBegins span lt batch beginAt)
  rw [size,span.cost lt] at mv' ptr' done
  rw [Nat.sub_self] at done
  rw [ptr] at mv'
  rw [show visits buf n = 2 by
    unfold visits
    rw [ite_eq_left (by unfold chunk at lt; omega)]]
  rw [show (38+leafCost buf)*2 + 5*n = (38+leafCost buf+5*chunk buf n) + (38+leafCost buf+5*(n - chunk buf n)) by omega,
    ←Nat.add_assoc]
  refine ⟨mv.append batch le mv' ?_,ptr'.trans ptr,_,_,done⟩
  intro i small
  exact ⟨fun h => (batch.source.place i small).away h.1 (Nat.lt_of_lt_of_le h.2 top),
    fun h => (batch.target.place i small).away h.1 (Nat.lt_of_lt_of_le h.2 top)⟩

def copyCost (buf : Word) (n : Nat) := entryCost buf n + loopCost buf n + 11

theorem procedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else 0x629980) (if d then 0x629980 else buf) (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (span : Span (r.state k).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ chunkMax)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d pa 0x629980 src dst) :
    let l := k+copyCost buf n
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Moved r k l src dst n (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨front,frame,cur⟩ := enter (hub := 0x629980) o (d := d) (ret := ret) ⟨a.dest,stack,low⟩
    words a.process a.toPtr a.fromPtr a.count span pos cap
  have hi := stack.words.first.hi
  have lo := stack.words.first.lo
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  have high := stackHigh front top
  have b := batch.grow front
  obtain ⟨mv,ptr,_,_,done⟩ := copyLoop o cur (map.keep high)
    (words.move (stackStatic front).frame) (span.keep high.ram) pos cap b beginAt
  have back := loopExit o frame mv b ptr done low
  have bound : (reg (stage r (k+entryCost buf n)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [frame.pos,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
    omega
  have widen : ∀ x, StackPart (reg (stage r (k+entryCost buf n)) 4) x → StackPart (reg (stage r k) 4) x :=
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 bound⟩
  have moved := ((mv.weaken widen).before batch front top).after batch (.plain back.steps) top
  dsimp only
  rw [show k+copyCost buf n = k+entryCost buf n+loopCost buf n+11 by
    unfold copyCost; omega]
  rw [←a.ptr]
  refine ⟨⟨back.dest,back.ptr,back.saved,?_⟩,back.answer,moved⟩
  intro x ge hx
  rw [stepUp stack.words.first.toCell] at ge
  exact moved.above batch lo x (by omega) hx

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
