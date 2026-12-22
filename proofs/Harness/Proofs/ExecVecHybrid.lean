import Harness.Proofs.HybridCopyLoop
import Harness.Proofs.IoStackCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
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

namespace StackCopy
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart virtualAt input output lowLoad lowStore
  highLoad highStore stackBelow memcpyStart atOffset copyClobbers rest)
open Pipes (Over Static Above)
open Loop Transfer
open Startup Startup.Window
open _root_.JobChannel.Harness (chunkMax)
variable {mem mem' : Ram} {l u j pos entry cut len : Nat} {P Q : Word → Prop}
variable {w z sp ret buf hub y : Word} {src dst : Nat → Word} {b : BitVec 8}
variable {d : Bool} {who : Fin 16} {live : Present}

namespace HybridBuffers
variable {pa : Word}

theorem nextBegins (sp : HybridCopy.Span mem who buf n d pa) (lt : i < n) (b : Batch mem src dst n)
    (a : Begins d pa hub src dst) :
    Begins d (pa+num i) (hub+num i) (rest src i) (rest dst i) := by
  constructor
  · rw [rest,Nat.add_zero,←b.source.linear i lt,a.source,←sp.linear lt]
    split <;> rfl
  · rw [rest,Nat.add_zero,←b.target.linear i lt,a.target,←sp.linear lt]
    split <;> rfl

theorem stackIteration (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (span : HybridCopy.Span (r.state k).cpu.external who buf n d pa)
    (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst (chunk buf n))
    (beginAt : Begins d pa hub src dst)
    (safe : Clear src dst (chunk buf n) ((reg (stage r k) 4).toNat+16)) :
    let m := chunk buf n
    let l := k+(38+HybridCopy.leafCost buf+5*m)
    Moved r k l src dst m (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    Cursor r l root who d (buf + num m) (hub + num m) (n-m) := by
  obtain ⟨setup,phys,count,dx,di,si⟩ := HybridCopy.prepare o cur words span pos cap beginAt
  let sp := reg (stage r k) 4
  have front : Flow r k (k+5+HybridCopy.leafCost buf+3+14) (StackPart sp) := setup.flow
  have room := cur.room.move fun _ => front.cell
  have first := batch.grow front
  obtain ⟨gt,le⟩ := chunkBounds buf pos
  obtain ⟨here,ptr,regs,mv⟩ := invoke o setup.dest (map.keep setup.high)
    room (setup.kept 4 (by decide)) first di si dx gt (by omega) (safe.relax (by omega))
  let j := k+5+HybridCopy.leafCost buf+3+14+(10+5*chunk buf n)
  have size := safe.relax (Nat.le_add_right sp.toNat 16)
  have moved := mv.before batch front size
  have idx := cur.idx.keep moved.flow (by
    intro x ge lt hit
    rcases hit with stackHit | ⟨i,hi,eq⟩
    · have := stackHit.2
      omega
    · have := (safe i hi).2
      rw [eq] at lt
      omega)
  obtain ⟨tail,sp',next⟩ := HybridCopy.resume cur o here ptr (by
    intro y hy
    exact (regs y (by rcases hy with rfl|rfl|rfl|rfl <;> decide)).trans
      (setup.kept y (by rcases hy with rfl|rfl|rfl|rfl <;> decide)))
    ((regs 12 (by decide)).trans phys) ((regs 13 (by decide)).trans count) le
    (Hybrid.translate_leaf_nonzero (span.first pos).2) moved.flow idx
  dsimp only
  rw [show k+(38+HybridCopy.leafCost buf+5*chunk buf n) = j+4+2 by unfold j; omega]
  exact ⟨moved.after batch (.plain tail) size,sp',next⟩

theorem stackCopyLoop (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (span : HybridCopy.Span (r.state k).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d pa hub src dst)
    (safe : Clear src dst n ((reg (stage r k) 4).toNat+16)) :
    let l := k+HybridCopy.loopCost buf n
    Moved r k l src dst n (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    ∃ buf' hub', Cursor r l root who d buf' hub' 0 := by
  have le := (chunkBounds buf pos).2
  have part := batch.take le
  obtain ⟨mv,ptr,next⟩ := stackIteration o cur map words span pos cap part beginAt (fun j hj => safe j (by omega))
  dsimp only [HybridCopy.loopCost]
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
  obtain ⟨mv',ptr',done⟩ := stackIteration o next
    (stackKeepMap mv part top map) (mv.row part words)
    ((span.drop le).transport (mv.table part top))
    (by omega) (by omega) (src := rest src (chunk buf n)) (dst := rest dst (chunk buf n))
    (by rw [size]; exact tail) (nextBegins span lt batch beginAt)
    (by rw [ptr,size]; intro i hi; exact safe (chunk buf n+i) (by omega))
  rw [size,span.cost lt] at mv' ptr' done
  rw [Nat.sub_self] at done
  rw [ptr] at mv'
  rw [show visits buf n = 2 by
    unfold visits
    rw [ite_eq_left (by unfold chunk at lt; omega)]]
  rw [show (38+HybridCopy.leafCost buf)*2 + 5*n = (38+HybridCopy.leafCost buf+5*chunk buf n) + (38+HybridCopy.leafCost buf+5*(n - chunk buf n)) by omega,
    ←Nat.add_assoc]
  refine ⟨mv.append batch le mv' ?_,ptr'.trans ptr,_,_,done⟩
  intro i small
  have bounds := safe i small
  exact ⟨fun h => by have := h.2; omega,fun h => by have := h.2; omega⟩

theorem procedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else hub) (if d then hub else buf) (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (span : HybridCopy.Span (r.state k).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ chunkMax)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d pa hub src dst)
    (clear : Clear src dst n (sp.toNat+8)) :
    let l := k+HybridCopy.copyCost buf n
    Restored r k l root ret 0 ∧ Moved r k l src dst n (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨front,frame,cur⟩ := HybridCopy.enter o (d := d) (buf := buf) (hub := hub) (ret := ret) ⟨a.dest,stack,low⟩
    words a.process a.toPtr a.fromPtr a.count span pos cap
  have hi := stack.words.first.hi
  have lo := stack.words.first.lo
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  have high := stackHigh front top
  have b := batch.grow front
  rw [←a.ptr] at clear
  have bound : (reg (stage r (k+HybridCopy.entryCost buf n)) 4).toNat + 72 = (reg (stage r k) 4).toNat := by
    rw [frame.pos,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
    omega
  obtain ⟨mv,ptr,_,_,done⟩ := stackCopyLoop o cur (map.keep high)
    (words.move (stackStatic front).frame) (span.keep high.ram) pos cap b beginAt (clear.relax (by omega))
  let base := reg (stage r (k+HybridCopy.entryCost buf n)) 4
  have aligned : (base+16).toNat = base.toNat+16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,Nat.mod_eq_of_lt]
    unfold base
    omega
  have saved : FrameWords (r.state (k+HybridCopy.entryCost buf n+HybridCopy.loopCost buf n)).cpu.external base
      (savedWords r k who ret) := by
    refine ⟨frame.words.start,ioWordsRange frame.words.cells mv.flow ?_⟩
    intro x hit bad
    change (base+16).toNat ≤ x.toNat ∧ x.toNat < (base+16).toNat + 64 at hit
    rw [aligned] at hit
    unfold base at hit
    rcases bad with stackHit | ⟨j,hj,eq⟩
    · have := stackHit.2; omega
    · have := (clear j hj).2
      rw [eq] at hit; omega
  unfold base at saved
  rw [←ptr] at saved
  have back := finish o done (ret := ret) ⟨ptr.trans frame.pos,saved⟩ low
  have widen : ∀ x, StackPart (reg (stage r (k+HybridCopy.entryCost buf n)) 4) x → StackPart (reg (stage r k) 4) x :=
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  have moved := ((mv.weaken widen).before batch front (clear.relax (by omega))).after batch (.plain back.steps) (clear.relax (by omega))
  dsimp only
  rw [show k+HybridCopy.copyCost buf n = k+HybridCopy.entryCost buf n+HybridCopy.loopCost buf n+11 by
    unfold HybridCopy.copyCost HybridCopy.entryCost HybridCopy.loopCost; omega]
  rw [←a.ptr]
  exact ⟨back.restored,moved⟩

theorem userRange (span : HybridCopy.Span mem who buf n d pa) (res : HybridCopy.Resident mem pa n) :
    Range mem (HybridCopy.bytes pa) n :=
  ⟨fun _ lt => .inr (span.bounds lt),res,fun _ lt => by rw [HybridCopy.bytes_zero]; exact span.linear lt⟩

theorem separated (b : LocalBuffer mem hub n) (span : HybridCopy.Span mem who buf n d pa)
    (hi : i < n) (hj : j < n) : localByte hub i ≠ HybridCopy.bytes pa j := by
  intro eq
  have addr := b.addr hi
  have bounds := span.bounds hj
  have := b.hi
  rw [eq] at addr
  omega

theorem copyToUser (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : HybridCopy.Context r k root who buf n true pa)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (b : LocalBuffer (r.state k).cpu.external hub n) (above : sp.toNat+8 ≤ hub.toNat) :
    let l := k+HybridCopy.copyCost buf n
    Restored r k l root ret 0 ∧ Moved r k l (localByte hub) (HybridCopy.bytes pa) n (StackPart sp) := by
  have hi := b.hi
  apply procedure (d := true) (buf := buf) (hub := hub) o a low room ctx.map ctx.words ctx.span pos cap
  · refine ⟨b.range,userRange ctx.span ctx.resident,fun _ lt _ ht => separated b ctx.span lt ht,?_⟩
    intro i hi j hj eq
    unfold HybridCopy.bytes at eq
    have hp := ctx.span.base pos
    unfold chunkMax at cap
    have e := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,BitVec.toNat_add,num_small (by omega),num_small (by omega)] at e
    omega
  · constructor
    · change virtualAt (hub+0#64) = hub
      rw [BitVec.add_zero,virtualAt,ite_eq_left (by omega)]
    · simp [HybridCopy.bytes_zero]
  · intro i lt
    have bounds := ctx.span.bounds lt
    rw [b.addr lt]; omega

theorem copyFromUser (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret sp (Roles.procAddr who) hub buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : HybridCopy.Context r k root who buf n false pa)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (b : LocalBuffer (r.state k).cpu.external hub n) (above : sp.toNat+8 ≤ hub.toNat) :
    let l := k+HybridCopy.copyCost buf n
    Restored r k l root ret 0 ∧ Moved r k l (HybridCopy.bytes pa) (localByte hub) n (StackPart sp) := by
  have hi := b.hi
  apply procedure (d := false) (buf := buf) (hub := hub) o a low room ctx.map ctx.words ctx.span pos cap
  · refine ⟨userRange ctx.span ctx.resident,b.range,fun _ lt _ ht => (separated b ctx.span ht lt).symm,?_⟩
    intro i hi j hj eq
    have addr := b.addr hi
    rw [eq,b.addr hj] at addr; omega
  · constructor
    · simp [HybridCopy.bytes_zero]
    · change virtualAt (hub+0#64) = hub
      rw [BitVec.add_zero,virtualAt,ite_eq_left (by omega)]
  · intro i lt
    have bounds := ctx.span.bounds lt
    rw [b.addr lt]; omega

end HybridBuffers
end StackCopy
end JobChannel.HTTPS.Agent.Low
