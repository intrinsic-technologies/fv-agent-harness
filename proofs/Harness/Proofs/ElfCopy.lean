import Harness.Proofs.ElfMemcpy
import Harness.Proofs.CopyBridge
import Harness.Proofs.StackCopyReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Low.ElfExec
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

theorem Range.restOf (a : Range mem src n) (lt : cut < n) : Range mem (rest src cut) (n-cut) := by
  refine ⟨fun j hj => a.place _ (by omega : cut+j < n),fun j hj =>
    a.present _ (by omega : cut+j < n),?_⟩
  intro j hj
  unfold rest
  rw [Nat.add_zero,←a.linear cut lt,BitVec.add_assoc,num_add,a.linear _ (by omega)]

theorem Batch.restOf (b : Batch mem src dst n) (lt : cut < n) :
    Batch mem (rest src cut) (rest dst cut) (n-cut) := by
  refine ⟨b.source.restOf lt,b.target.restOf lt,?_,?_⟩
  · intro i hi j hj
    exact b.separate (cut+i) (by omega) (cut+j) (by omega)
  · intro i hi j hj e
    exact Nat.add_left_cancel (b.unique (cut+i) (by omega) (cut+j) (by omega) e)

theorem Moved.append (b : Batch (r.state k).cpu.external src dst n) (le : cut ≤ n)
    (left : Moved r k l src dst cut P)
    (right : Moved r l u (rest src cut) (rest dst cut) (n-cut) P)
    (scratch : ∀ i < n, ¬ P (src i) ∧ ¬ P (dst i)) : Moved r k u src dst n P := by
  refine ⟨(left.flow.join right.flow).allow ?_,?_⟩
  · intro x hx
    rcases hx with (p | ⟨j,hj,hx⟩) | (p | ⟨j,hj,hx⟩)
    · exact .inl p
    · exact .inr ⟨j,by omega,hx⟩
    · exact .inl p
    · exact .inr ⟨cut+j,by omega,hx⟩
  · intro i hi
    by_cases early : i < cut
    · refine (right.flow.frame _ (b.target.place i hi).protectedByte ?_).trans
        (left.copied i early)
      rintro (p | ⟨j,hj,eq⟩)
      · exact (scratch i hi).2 p
      · have := b.unique i hi (cut+j) (by omega) eq
        omega
    · have atDst := right.copied (i-cut) (by omega)
      unfold rest at atDst
      rw [Nat.add_sub_of_le (by omega : cut ≤ i)] at atDst
      refine atDst.trans (left.flow.frame _ (b.source.place i hi).protectedByte ?_)
      rintro (p | ⟨j,hj,eq⟩)
      · exact (scratch i hi).1 p
      · exact b.separate i hi j (by omega) eq

theorem Moved.table (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (x : Word) (hx : TableBytes c6iMetalLayout x) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  apply mv.flow.frame x (.inr (.inl hx))
  rintro (h | ⟨i,hi,rfl⟩)
  · have low : 0x1a00000 ≤ x.toNat := hx.1
    exact Nat.not_lt_of_ge (by omega) h.2
  · exact (b.target.place i hi).noTable hx

private theorem preserveRow (h : Flow r k l P) (off : ∀ x, P x → 0x20d210 ≤ x.toNat)
    (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  have keep (x : Word) (hx : x.toNat < 0x20d210) :
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? :=
    h.frame x (.inl (by omega)) (fun hit => Nat.not_lt_of_ge (off x hit) hx)
  have bd1 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d020).toNat + 8 ≤ 0x20d210) who
  have bd2 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d120).toNat + 8 ≤ 0x20d210) who
  have bd3 := (by decide : ∀ j : Fin 16, ((num j.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d210) who
  have keepBacked {a : Word} (rd : Backed (r.state k).cpu.external a 8) (top : a.toNat + 8 ≤ 0x20d210) :
      Backed (r.state l).cpu.external a 8 :=
    ⟨rd.lo, rd.hi, fun j hj => by rw [keep _ (by rw [rd.addr hj]; omega)]; exact rd.live j hj⟩
  refine ⟨⟨?_, ?_, keepBacked row.baseRead bd1, keepBacked row.pml4Read bd2⟩,
    ?_, keepBacked row.sizeRead bd3⟩
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotBase
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotPml4
  · exact (memLoad_congr fun i hi => by
      simp only [memByte, PhysicalMemory.read]
      rw [keep _ (by rw [Pipes.small_add (by omega)]; omega)]).trans row.slotSize

theorem Moved.row (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n)
    {who : Fin 16} (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  refine preserveRow mv.flow ?_ row
  rintro x (h | ⟨i,hi,rfl⟩)
  · have := h.1; omega
  · exact (b.target.place i hi).bounds.1

theorem stackEnter (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (row : Row who (r.state k).cpu.external) (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+entryCost buf n
    Flow r k l (StackPart (reg (stage r k) 4)) ∧ Frame r k l who ret ∧
    Cursor r l root who d buf hub n := by
  exact Transfer.enter (hub := hub) o a sparse row di si dx cx span pos cap

theorem stackNextBegins (sp : Span live buf.toNat n) (lt : i < n) (b : Batch mem src dst n)
    (a : Begins d (userAt (homeOf who) buf) hub src dst) :
    Begins d (userAt (homeOf who) (buf+num i)) (hub+num i) (rest src i) (rest dst i) := by
  constructor
  · rw [rest,Nat.add_zero,←b.source.linear i lt,a.source,←linearOffset who sp lt]
    split <;> rfl
  · rw [rest,Nat.add_zero,←b.target.linear i lt,a.target,←linearOffset who sp lt]
    split <;> rfl

theorem stackSparseAfter (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n)
    (bound : sp.toNat ≤ 0x1600000) (s : Sparse (homeOf who) live (r.state k).cpu.external) :
    Sparse (homeOf who) live (r.state l).cpu.external := by
  apply s.preserved
  intro x ht
  change (homeOf who).root ≤ x.toNat/4096 ∧ x.toNat/4096 < (homeOf who).root+35 at ht
  have := ptRange who
  apply mv.table b bound
  change 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000
  omega

theorem stackKeepMap (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (map : Direct.Mapped r k root) : Direct.Mapped r l root := by
  refine mv.mapped b map ?_
  intro x hx hh
  have low : 0x1a00000 ≤ x.toNat := hx.1
  have := hh.2
  omega

theorem stackIteration (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (mapped : IsMapped live buf.toNat) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst (chunk buf n))
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst)
    (safe : Clear src dst (chunk buf n) ((reg (stage r k) 4).toNat+8)) :
    let m := chunk buf n
    let l := k+(76+5*m)
    Moved r k l src dst m (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    Cursor r l root who d (buf + num m) (hub + num m) (n-m) := by
  obtain ⟨setup,pa,count,dx,di,si⟩ := prepare o cur words sparse mapped pos cap beginAt
  let sp := reg (stage r k) 4
  have front : Flow r k (k+60) (StackPart sp) := setup.flow
  have room := cur.room.move fun _ => front.cell
  have first := batch.grow front
  obtain ⟨gt,le⟩ := chunkBounds buf pos
  obtain ⟨here,ptr,regs,mv⟩ := invoke o setup.dest (map.keep setup.high)
    room (setup.kept 4 (by decide)) first di si dx gt (by omega) (safe.relax (by omega))
  let j := k+60+(10+5*chunk buf n)
  have size := safe.relax (Nat.le_add_right sp.toNat 8)
  have moved := mv.before batch front size
  have idx := cur.idx.above (moved.stackAbove batch cur.idx.lo)
  obtain ⟨tail,sp',next⟩ := cur.resume o here ptr (by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      exact (regs _ (by decide)).trans (setup.kept _ (by decide)))
    ((regs 12 (by decide)).trans pa) ((regs 13 (by decide)).trans count) le mapped moved.flow idx
  dsimp only
  rw [show k+(76+5*chunk buf n) = j+4+2 by unfold j; omega]
  exact ⟨moved.after batch (.plain tail) size,sp',next⟩

theorem stackCopyLoop (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst)
    (safe : Clear src dst n ((reg (stage r k) 4).toNat+8)) :
    let l := k+loopCost buf n
    Moved r k l src dst n (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    ∃ buf' hub', Cursor r l root who d buf' hub' 0 := by
  have first : IsMapped live buf.toNat := by simpa using span 0 pos
  have le := (chunkBounds buf pos).2
  have part := batch.take le
  obtain ⟨mv,ptr,next⟩ := stackIteration o cur map words sparse first pos cap part beginAt (fun j hj => safe j (by omega))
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
  obtain ⟨mv',ptr',done⟩ := stackIteration o next
    (stackKeepMap mv part top map) (mv.row part words) (stackSparseAfter mv part top sparse) (mappedAfter span lt)
    (by omega) (by omega) (src := rest src (chunk buf n)) (dst := rest dst (chunk buf n))
    (by rw [size]; exact tail) (stackNextBegins span lt batch beginAt)
    (by rw [ptr,size]; intro i hi; exact safe (chunk buf n+i) (by omega))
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
  have bounds := safe i small
  exact ⟨fun h => Nat.not_lt_of_ge h.1 bounds.1,fun h => by have := h.2; omega⟩

open Channel (RangeMask flowContains)
open Pipes (small_add)

theorem procedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else hub) (if d then hub else buf) (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst)
    (clear : Clear src dst n (sp.toNat+8)) :
    let l := k+copyCost buf n
    Restored r k l root ret 0 ∧ Moved r k l src dst n (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨front,frame,cur⟩ := stackEnter o (d := d) (ret := ret) ⟨a.dest,stack,low⟩ sparse
    words.toRow a.process a.toPtr a.fromPtr a.count span pos cap
  have hi := stack.words.first.hi
  have lo := stack.words.first.lo
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  have high := stackHigh front top
  have b := batch.grow front
  rw [←a.ptr] at clear
  have bound : (reg (stage r (k+entryCost buf n)) 4).toNat + 72 = (reg (stage r k) 4).toNat := by
    rw [frame.pos,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
    omega
  obtain ⟨mv,ptr,_,_,done⟩ := stackCopyLoop o cur (map.keep high)
    (words.move (stackStatic front).frame) (keptTables high.ram sparse) span pos cap b beginAt (clear.relax (by omega))
  have saved := frame.words.survive ⟨mv.stackAbove b cur.idx.lo,ptr⟩
  have back := finish o done (ret := ret) ⟨ptr.trans frame.pos,saved⟩ low
  have widen : ∀ x, StackPart (reg (stage r (k+entryCost buf n)) 4) x → StackPart (reg (stage r k) 4) x :=
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  have moved := ((mv.weaken widen).before batch front (clear.relax (by omega))).after batch (.plain back.steps) (clear.relax (by omega))
  dsimp only
  rw [show k+copyCost buf n = k+entryCost buf n+loopCost buf n+11 by
    unfold copyCost entryCost loopCost; omega]
  rw [←a.ptr]
  exact ⟨back.restored,moved⟩

theorem LocalBuffer.sep (b : LocalBuffer mem hub n) (span : Span live buf.toNat n) (who : Fin 16)
    (hi : i < n) (hj : j < n) : localByte hub i ≠ userByte who buf j := by
  intro eq
  have addr := b.addr hi
  have bounds := userByte_bounds who span hj
  have := b.hi
  rw [eq] at addr
  omega

theorem userRange (who : Fin 16) (span : Span live buf.toNat n) (res : Resident mem who buf n) :
    Range mem (userByte who buf) n :=
  ⟨fun _ lt => .inr (userByte_bounds who span lt),res,(user_range who span res).linear⟩

theorem copyToUser (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : CopyContext r k root who live buf n)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (b : LocalBuffer (r.state k).cpu.external hub n) :
    let l := k+copyCost buf n
    Restored r k l root ret 0 ∧ Moved r k l (localByte hub) (userByte who buf) n (StackPart sp) := by
  have hi := b.hi
  apply procedure (d := true) (buf := buf) (hub := hub) o a low room ctx.map ctx.words ctx.sparse ctx.span pos cap
  · exact ⟨b.range,userRange who ctx.span ctx.resident,fun _ lt _ ht => b.sep ctx.span who lt ht,
      fun _ lt _ ht => userByte_inj who ctx.span lt ht⟩
  · constructor
    · change virtualAt (hub+0#64) = hub
      rw [BitVec.add_zero,virtualAt,ite_eq_left (by omega)]
    · simp [userByte_zero]
  · intro i lt
    have bounds := userByte_bounds who ctx.span lt
    have top := a.cell.hi
    rw [b.addr lt]; omega

theorem copyToZero (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub 0)
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11) :
    Pipes.Back r k (k+32) root ret sp ∧ reg (stage r (k+32)) 0 = 0 ∧
      Flow r k (k+32) (StackPart sp) := by
  exact Transfer.emptyProcedure (d := true) (hub := hub) (buf := buf) o a low room

end JobChannel.HTTPS.Agent.Low.ElfExec
