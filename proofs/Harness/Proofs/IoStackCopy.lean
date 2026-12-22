import Harness.Proofs.IoMemcpy
import Harness.Proofs.CopyBridge
import Harness.Proofs.StackCopyReturn
import Harness.Proofs.IoBuffer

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

theorem stackCopyArgs (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (pos : 0 < n) (cap : n ≤ chunkMax) :
    CopyBody r k (k+13) ret (reg (stage r k) 4 - 72) d buf hub n ∧
    Reached r (k+13) root (atOffset d 0x20598f) ∧
    reg (stage r (k+13)) 7 = Roles.procAddr who := by
  obtain ⟨body,dest,proc⟩ := copyStart (buf := buf) (hub := hub) o a di si dx cx cap
  rw [ite_eq_right (Nat.ne_of_gt pos)] at dest
  exact ⟨body,dest,proc⟩

theorem stackPrecheck (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (row : Row who (r.state k).cpu.external) (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+13+4+10+(31+9*visits buf n)+3
    CopyBody r k l ret (reg (stage r k) 4 - 72) d buf hub n ∧
    Reached r l root (Direct.atCheckedPC d 0x2059d3) ∧
    reg (stage r l) 7 = Roles.procAddr who := by
  obtain ⟨body,dest,proc⟩ := stackCopyArgs (buf := buf) (hub := hub) o a di si dx cx pos cap
  have hi := a.stack.words.first.hi
  exact precheck o body dest proc sparse row (by omega) span pos cap

theorem stackEnter (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (row : Row who (r.state k).cpu.external) (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+entryCost buf n
    Flow r k l (StackPart (reg (stage r k) 4)) ∧ Frame r k l who ret ∧
    Cursor r l root who d buf hub n := by
  obtain ⟨body,atIndex,proc⟩ := stackPrecheck (buf := buf) (hub := hub) o a sparse row di si dx cx span pos cap
  dsimp only
  rw [show k+entryCost buf n = k+13+4+10+(31+9*visits buf n)+3+8 by unfold entryCost; omega]
  exact toIndex o body atIndex proc

theorem stackIteration (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (mapped : IsMapped live buf.toNat) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst (chunk buf n))
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst)
    (safe : Clear src dst (chunk buf n) ((reg (stage r k) 4).toNat+16)) :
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
  obtain ⟨tail,sp',next⟩ := cur.resume o here ptr (by
    intro y hy
    exact (regs y (by rcases hy with rfl|rfl|rfl|rfl <;> decide)).trans
      (setup.kept y (by rcases hy with rfl|rfl|rfl|rfl <;> decide)))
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
    (safe : Clear src dst n ((reg (stage r k) 4).toNat+16)) :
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
  exact ⟨fun h => by have := h.2; omega,fun h => by have := h.2; omega⟩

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
  obtain ⟨front,frame,cur⟩ := stackEnter o (d := d) (buf := buf) (hub := hub) (ret := ret) ⟨a.dest,stack,low⟩ sparse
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
  let base := reg (stage r (k+entryCost buf n)) 4
  have aligned : (base+16).toNat = base.toNat+16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,Nat.mod_eq_of_lt]
    unfold base
    omega
  have saved : FrameWords (r.state (k+entryCost buf n+loopCost buf n)).cpu.external base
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
  have widen : ∀ x, StackPart (reg (stage r (k+entryCost buf n)) 4) x → StackPart (reg (stage r k) 4) x :=
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 (by omega)⟩
  have moved := ((mv.weaken widen).before batch front (clear.relax (by omega))).after batch (.plain back.steps) (clear.relax (by omega))
  dsimp only
  rw [show k+copyCost buf n = k+entryCost buf n+loopCost buf n+11 by
    unfold copyCost entryCost loopCost; omega]
  rw [←a.ptr]
  exact ⟨back.restored,moved⟩

theorem LocalBuffer.range (b : LocalBuffer mem hub n) : Range mem (localByte hub) n := by
  have := b.hi
  have low := b.lo
  have l0 : localByte hub 0 = hub := BitVec.add_zero _
  refine ⟨fun i hi => .inl (by rw [b.addr hi]; omega),b.present,?_⟩
  intro i hi
  rw [l0,virtualAt,ite_eq_left (by omega),virtualAt,ite_eq_left (by rw [b.addr hi]; omega)]
  rfl

theorem userRange (who : Fin 16) (span : Span live buf.toNat n) (res : Resident mem who buf n) :
    Range mem (userByte who buf) n :=
  ⟨fun _ lt => .inr (userByte_bounds who span lt),res,(user_range who span res).linear⟩

theorem copyToUser (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : CopyContext r k root who live buf n)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (b : LocalBuffer (r.state k).cpu.external hub n) (above : sp.toNat+8 ≤ hub.toNat) :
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
    rw [b.addr lt]; omega

theorem copyFromUser (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret sp (Roles.procAddr who) hub buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (ctx : CopyContext r k root who live buf n)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (b : LocalBuffer (r.state k).cpu.external hub n) (above : sp.toNat+8 ≤ hub.toNat) :
    let l := k+copyCost buf n
    Restored r k l root ret 0 ∧ Moved r k l (userByte who buf) (localByte hub) n (StackPart sp) := by
  have hi := b.hi
  apply procedure (d := false) (buf := buf) (hub := hub) o a low room ctx.map ctx.words ctx.sparse ctx.span pos cap
  · refine ⟨userRange who ctx.span ctx.resident,b.range,fun _ lt _ ht => (b.sep ctx.span who ht lt).symm,?_⟩
    intro i hi j hj eq
    have addr := b.addr hi
    rw [eq,b.addr hj] at addr; omega
  · constructor
    · simp [userByte_zero]
    · change virtualAt (hub+0#64) = hub
      rw [BitVec.add_zero,virtualAt,ite_eq_left (by omega)]
  · intro i lt
    have bounds := userByte_bounds who ctx.span lt
    rw [b.addr lt]; omega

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

theorem preserveContext (ctx : CopyContext r k root who live buf n) (fl : Flow r k l P)
    (bounds : ∀ x, P x → 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000) :
    CopyContext r l root who live buf n := by
  have eq : Held r k l := by
    refine ⟨?_,fl.fixed⟩
    intro x remote
    exact fl.frame _ (.inr remote) (fun hit => by
      have := (bounds x hit).2
      unfold remoteByte at remote; omega)
  exact ⟨ctx.map.keep eq,preserveRow fl (fun x hit => (bounds x hit).1) ctx.words,
    keptTables eq.ram ctx.sparse,ctx.span,ctx.resident.move ctx.span eq.ram⟩

theorem copyWord {base : Word} {bits : Nat}
    (mv : Moved r k l (localByte hub) (userByte who buf) n P)
    (i : Nat) (endAt : i + bits/8 ≤ n) (addr : hub + num i = base) :
    memLoad (r.state l).cpu.external (userAt (homeOf who) buf + num i) bits =
      memLoad (r.state k).cpu.external base bits := by
  rw [←addr]
  apply loadBytes
  intro j hj
  rw [BitVec.add_assoc,BitVec.add_assoc,num_add]
  exact mv.copied (i+j) (by omega)

theorem copyArray {top bound : Word} (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret (hub-8) (Roles.procAddr who) hub buf (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external (hub-8) 11)
    (ctx : CopyContext r entry root who live buf n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (b : LocalBuffer (r.state entry).cpu.external hub n)
    (pre : Flow r entry k (StackPart top)) (high : top.toNat ≤ 0x1600000)
    (endAt : hub.toNat + n ≤ bound.toNat) :
    let l := k+copyCost buf n
    Restored r k l root ret 0 ∧ InputArray r entry l hub buf who n ∧ Flow r k l (StackPart bound) := by
  have ctx' := preserveContext ctx pre (fun _ st => by unfold StackPart at st; omega)
  have lt := Channel.sub8Bound a.cell
  obtain ⟨back,mv⟩ := copyFromUser o a low room ctx' pos cap (b.move pre) lt
  refine ⟨back,⟨(b.move pre).move mv.flow,fun i hi => ?_⟩,mv.flow.allow ?_⟩
  · have lo := (userByte_bounds who ctx.span hi).1
    refine (mv.copied i hi).trans (pre.frame _ (.inr ?_) ?_)
    · unfold remoteByte; omega
    · unfold StackPart; omega
  · intro x hit
    rcases hit with st | ⟨i,hi,rfl⟩
    · exact ⟨st.1,by have := st.2; omega⟩
    · unfold StackPart
      rw [b.addr hi]
      have := b.lo
      omega

end StackCopy
open X86Proofs.VM Loop Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
variable {who : Fin 16} {buf ret sp : Word}
namespace Transfer
open _root_.JobChannel.HTTPS.Agent.Low.Direct (atOffset)

theorem copyFromZero {hub : Word} (o : Ordinary r)
    (a : AtCall r k root 0x205970 ret sp (Roles.procAddr who) hub buf 0)
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11) :
    Pipes.Back r k (k+32) root ret sp ∧ reg (stage r (k+32)) 0 = 0 ∧
      Flow r k (k+32) (StackPart sp) := by
  exact emptyProcedure (d := false) (hub := hub) (buf := buf) o a low room

theorem copyToZero {hub : Word} (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub 0)
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11) :
    Pipes.Back r k (k+32) root ret sp ∧ reg (stage r (k+32)) 0 = 0 ∧
      Flow r k (k+32) (StackPart sp) := by
  exact emptyProcedure (d := true) (hub := hub) (buf := buf) o a low room

end Transfer
end JobChannel.HTTPS.Agent.Low
