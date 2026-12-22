import Harness.Proofs.StackSourceMemcpy
import Harness.Proofs.StackCopyReturn
import Harness.Proofs.CopyProcedure

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop

variable {root : Word} {n i k : Nat} {r : KernelRun}
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart StatusBatch StatusMoved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}
open JobChannel.HTTPS.Agent.Low.Direct (rest directOffset)

private theorem statusIteration (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (mapped : IsMapped live buf.toNat) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : StatusBatch (r.state k).cpu.external src dst (chunk buf n))
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst) :
    let m := chunk buf n
    let l := k+(76+5*m)
    StatusMoved r k l src dst m (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    Cursor r l root who d (buf + num m) (hub + num m) (n-m) := by
  obtain ⟨setup,pa,count,dx,di,si⟩ := prepare o cur words sparse mapped pos cap beginAt
  let sp := reg (stage r k) 4
  have front : Flow r k (k+60) (StackPart sp) := setup.flow
  have room := cur.room.move fun _ => front.cell
  have first := batch.grow front
  obtain ⟨gt,le⟩ := chunkBounds buf pos
  obtain ⟨here,ptr,regs,mv⟩ := Direct.statusInvoke o setup.dest (map.keep setup.high)
    room (setup.kept 4 (by decide)) first di si dx gt (by omega)
  let j := k+60+(10+5*chunk buf n)
  have bd := cur.idx.hi
  have size : sp.toNat ≤ 0x1600000 := by unfold sp; omega
  have moved := mv.before batch front size
  have idx := cur.idx.above (moved.above batch cur.idx.lo)
  obtain ⟨tail,sp',next⟩ := cur.resume o here ptr (by
    intro y hy
    exact (regs y (by rcases hy with rfl|rfl|rfl|rfl <;> decide)).trans
      (setup.kept y (by rcases hy with rfl|rfl|rfl|rfl <;> decide)))
    ((regs 12 (by decide)).trans pa) ((regs 13 (by decide)).trans count) le mapped moved.flow idx
  dsimp only
  rw [show k+(76+5*chunk buf n) = j+4+2 by unfold j; omega]
  exact ⟨moved.after batch (.plain tail) size,sp',next⟩

private theorem statusNextBegins (sp : Span live buf.toNat n) (lt : i < n) (b : StatusBatch mem src dst n)
    (a : Begins d (userAt (homeOf who) buf) hub src dst) :
    Begins d (userAt (homeOf who) (buf+num i)) (hub+num i) (rest src i) (rest dst i) := by
  constructor
  · rw [rest,Nat.add_zero,←b.source.linear i lt,a.source,←linearOffset who sp lt]
    split <;> rfl
  · rw [rest,Nat.add_zero,←b.target.linear i lt,a.target,←linearOffset who sp lt]
    split <;> rfl

private theorem statusSparseAfter (mv : StatusMoved r k l src dst n (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst n)
    (bound : sp.toNat ≤ 0x1600000) (s : Sparse (homeOf who) live (r.state k).cpu.external) :
    Sparse (homeOf who) live (r.state l).cpu.external := by
  apply s.preserved
  intro x ht
  change (homeOf who).root ≤ x.toNat/4096 ∧ x.toNat/4096 < (homeOf who).root+35 at ht
  have := ptRange who
  apply mv.table b bound
  change 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000
  omega

private theorem statusKeepMap (mv : StatusMoved r k l src dst n (StackPart sp))
    (b : StatusBatch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (map : Direct.Mapped r k root) : Direct.Mapped r l root := by
  refine mv.mapped b map ?_
  intro x hx hh
  have low : 0x1a00000 ≤ x.toNat := hx.1
  have := hh.2
  omega

private theorem statusCopyLoop (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : StatusBatch (r.state k).cpu.external src dst n)
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst) :
    let l := k+loopCost buf n
    StatusMoved r k l src dst n (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    ∃ buf' hub', Cursor r l root who d buf' hub' 0 := by
  have first : IsMapped live buf.toNat := by simpa using span 0 pos
  have le := (chunkBounds buf pos).2
  have part := batch.take le
  obtain ⟨mv,ptr,next⟩ := statusIteration o cur map words sparse first pos cap part beginAt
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
  have size := secondSize span cap lt
  have hi := cur.idx.hi
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  obtain ⟨mv',ptr',done⟩ := statusIteration o next
    (statusKeepMap mv part top map) (mv.row part words) (statusSparseAfter mv part top sparse) (mappedAfter span lt)
    (by omega) (by omega) (src := rest src (chunk buf n)) (dst := rest dst (chunk buf n))
    (by rw [size]; exact tail) (statusNextBegins span lt batch beginAt)
  rw [size] at mv' ptr' done
  rw [Nat.sub_self] at done
  rw [ptr] at mv'
  rw [show visits buf n = 2 by
    unfold visits
    rw [ite_eq_left (by unfold chunk at lt; omega)]]
  rw [show 76*2 + 5*n = (76+5*chunk buf n) + (76+5*(n - chunk buf n)) by omega,
    ←Nat.add_assoc]
  refine ⟨mv.append batch le mv' ?_,ptr'.trans ptr,_,_,done⟩
  intro i small
  exact fun h => (batch.target.place i small).away h.1 (Nat.lt_of_lt_of_le h.2 top)

theorem statusProcedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else hub) (if d then hub else buf) (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (batch : StatusBatch (r.state k).cpu.external src dst n)
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst) :
    let l := k+copyCost buf n
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ StatusMoved r k l src dst n (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨front,frame,cur⟩ := Transfer.enter o (d := d) (buf := buf) (hub := hub) (ret := ret) ⟨a.dest,stack,low⟩ sparse
    words.toRow a.process a.toPtr a.fromPtr a.count span pos cap
  have hi := stack.words.first.hi
  have lo := stack.words.first.lo
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  have high := stackHigh front top
  have b := batch.grow front
  obtain ⟨mv,ptr,_,_,done⟩ := statusCopyLoop o cur (map.keep high)
    (words.move (stackStatic front).frame) (keptTables high.ram sparse) span pos cap b beginAt
  have saved := frame.words.survive ⟨mv.above b cur.idx.lo,ptr⟩
  have back := finish o done (ret := ret) ⟨ptr.trans frame.pos,saved⟩ low
  have bound : (reg (stage r (k+entryCost buf n)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [frame.pos,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
    omega
  have widen : ∀ x, StackPart (reg (stage r (k+entryCost buf n)) 4) x → StackPart (reg (stage r k) 4) x :=
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 bound⟩
  have moved := ((mv.weaken widen).before batch front top).after batch (.plain back.steps) top
  dsimp only
  rw [show k+copyCost buf n = k+entryCost buf n+loopCost buf n+11 by
    unfold copyCost entryCost loopCost; omega]
  rw [←a.ptr]
  refine ⟨⟨back.dest,back.ptr,back.saved,?_⟩,back.answer,moved⟩
  intro x ge hx
  rw [stepUp stack.words.first.toCell] at ge
  exact moved.above batch lo x (by omega) hx

end Transfer
end JobChannel.HTTPS.Agent.Low
