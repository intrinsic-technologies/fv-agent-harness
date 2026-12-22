import Harness.Proofs.HybridCopyLeaf
import Harness.Proofs.HybridCopyProbe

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

theorem precheck (o : Ordinary r)
    (a : CopyBody r entry k ret sp d buf hub n)
    (h : Reached r k root (atOffset d 0x20598f))
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (row : BulkRow who (r.state entry).cpu.external)
    (topBound : (reg (stage r entry) 4).toNat ≤ 0x1600000)
    (span : Span (r.state entry).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+4+10+(probeCost buf n)+3
    CopyBody r entry l ret sp d buf hub n ∧
    Reached r l root (atCheckedPC d 0x2059d3) ∧
    reg (stage r l) 7 = Roles.procAddr who := by
  obtain ⟨body,status,test,proc,stop⟩ := copyAlign o a h di cap
  rw [ite_eq_right (Nat.not_le.mpr span.noWrap)] at test
  obtain ⟨checked,_,dest,restore⟩ := copyWalk (cost := probeCost buf n) (answer := 0)
    o body test status proc stop (by
      intro flow here ptr top room low idx addr endPtr perm
      have hi := body.room.base.hi
      have old := stackHigh body.flow topBound
      exact check_leaves (d := d) o here ptr top room low idx addr endPtr perm
        ((row.move (stackStatic body.flow).frame).move (stackStatic flow).frame)
        ((span.keep old.ram).keep (stackHigh flow (by omega)).ram) pos cap)
  exact ⟨checked,dest,restore⟩

def entryCost (buf : Word) (n : Nat) := 38 + probeCost buf n

theorem enter (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (row : BulkRow who (r.state k).cpu.external) (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (span : Span (r.state k).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+entryCost buf n
    Flow r k l (StackPart (reg (stage r k) 4)) ∧ Frame r k l who ret ∧
    Cursor r l root who d buf hub n := by
  obtain ⟨body,dest,proc⟩ := copyStart (buf := buf) (hub := hub) o a di si dx cx cap
  rw [ite_eq_right (Nat.ne_of_gt pos)] at dest
  have hi := a.stack.words.first.hi
  obtain ⟨checked,atIndex,restored⟩ := precheck o body dest proc row (by omega) span pos cap
  dsimp only
  rw [show k+entryCost buf n = k+13+4+10+(probeCost buf n)+3+8 by unfold entryCost; omega]
  exact toIndex o checked atIndex restored

private theorem translated (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a05))
    (value : reg (stage r k) 0 = pa) (nz : pa ≠ 0) :
    Block r k 3 root (atLoop d 0x205a0d) [12] ∧
      reg (stage r (k+3)) 12 = pa := by
  have saved := keepPhysical o h (by cases d; exact b205a05; exact b205c35)
  obtain ⟨test,z⟩ := testAnswer o (p := atLoop d 0x205a08) (rebase saved.dest (by cases d <;> rfl))
    (by cases d; exact b205a08; exact b205c38)
  have ne : cc (stage r (k+2)) 4 = false := by
    rw [z,saved.other 0 (by decide),value,decide_eq_false nz]
  have go := cond8 o (p := atLoop d 0x205a0b) (rebase test.dest (by cases d <;> rfl))
    4 0xe3 false ne (by cases d; exact b205a0b; exact b205c3b) (by cases d <;> decide)
  refine ⟨⟨(saved.still.trans test.still).trans go.still,rebase go.dest (by cases d <;> rfl),?_⟩,?_⟩
  · intro j nj
    rw [go.regs,test.regs,saved.other j (by simpa using nj)]
  · rw [go.regs,test.regs,saved.val,value]

theorem resolve (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (words : BulkRow who (r.state k).cpu.external)
    (span : Span (r.state k).cpu.external who buf n d pa)
    (pos : 0 < n) (cap : n ≤ 4096) :
    CopyPhase r k (k+5+leafCost buf+3) root (atLoop d 0x205a0d) ∧
      reg (stage r (k+5+leafCost buf+3)) 12 = pa := by
  obtain ⟨beginAt,di,si⟩ := findRoot o cur pos cap
  have room := cur.room.move fun _ c => c.transport beginAt.still.frame
  have call := findLeaf o beginAt.dest (beginAt.kept 4 (by decide)) room
  let sp := reg (stage r k) 4
  have bound : (sp-8).toNat + 8 = sp.toNat := stackBelow room.fst
  have size : sp.toNat ≤ 0x1600000 := by have := cur.idx.hi; unfold sp; omega
  have front : Flow r k (k+5) (StackPart sp) :=
    (Flow.plain beginAt.still).trans (Flow.push call (Nat.le_of_eq bound))
  obtain ⟨page,leaf⟩ := (span.keep (stackHigh front size).ram).first pos
  obtain ⟨back,ax,fl⟩ := translate_leaf (ret := atLoop d 0x205a05)
    o call.dest call.ptr ⟨call.keep call.entry,call.top⟩
    (room.rest.move fun _ => call.keep) (by cases d <;> decide)
    (by rw [call.regs 7 (by decide),di]) ((call.regs 6 (by decide)).trans si)
    (words.move (stackStatic front).frame) page leaf
  obtain ⟨exit,phys⟩ := translated o back.dest ax (Hybrid.translate_leaf_nonzero leaf)
  have body : Flow r k (k+5+leafCost buf+3) (StackPart sp) :=
    (front.trans (fl.allow fun x hx => ⟨hx.1,by have h : x.toNat < (sp-8).toNat := hx.2; omega⟩)).trans (.plain exit.still)
  refine ⟨⟨exit.dest,body,stackHigh body size,?_⟩,phys⟩
  intro j hj
  rw [exit.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)]
  by_cases four : j = 4
  · rw [four,back.ptr,BitVec.sub_add_cancel]
  rw [back.keep j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide) four,call.regs j four,
    beginAt.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)]

theorem prepare (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (words : BulkRow who (r.state k).cpu.external)
    (span : Span (r.state k).cpu.external who buf n d pa)
    (pos : 0 < n) (cap : n ≤ 4096)
    (beginAt : Begins d pa hub src dst) :
    CopyPhase r k (k+5+leafCost buf+3+14) root (atLoop d 0x205a47) ∧
      reg (stage r (k+5+leafCost buf+3+14)) 12 = pa ∧
      reg (stage r (k+5+leafCost buf+3+14)) 13 = num (chunk buf n) ∧
      reg (stage r (k+5+leafCost buf+3+14)) 2 = num (chunk buf n) ∧
      reg (stage r (k+5+leafCost buf+3+14)) 7 = virtualAt (dst 0) ∧
      reg (stage r (k+5+leafCost buf+3+14)) 6 = virtualAt (src 0) := by
  obtain ⟨phase,phys⟩ := resolve o cur words span pos cap
  obtain ⟨e,size,dx,usr,bounce⟩ := chunkArgs o phase.dest phys
    ((phase.kept (userReg d) (by cases d <;> decide)).trans cur.bx)
    ((phase.kept 3 (by decide)).trans cur.left)
    ((phase.kept (bounceReg d) (by cases d <;> decide)).trans cur.buffer) cap
  have flow := phase.flow.trans (.plain e.still)
  have top := cur.idx.hi
  refine ⟨⟨e.dest,flow,stackHigh flow (by omega),?_⟩,(e.kept 12 (by decide)).trans phys,size,dx,?_,?_⟩
  · intro j hj
    exact (e.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)).trans (phase.kept j hj)
  · rw [beginAt.target]
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at usr bounce ⊢
    · exact bounce
    · exact usr
  · rw [beginAt.source]
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at usr bounce ⊢
    · exact usr
    · exact bounce

theorem resume {P : Word → Prop} (cur : Cursor r k root who d buf hub n) (o : Ordinary r)
    (here : Reached r l root (atLoop d 0x205a4c))
    (ptr : reg (stage r l) 4 = reg (stage r k) 4)
    (kept : ∀ j, j = 3 ∨ j = 5 ∨ j = 14 ∨ j = 15 →
      reg (stage r l) j = reg (stage r k) j)
    (phys : reg (stage r l) 12 = pa)
    (count : reg (stage r l) 13 = num i) (le : i ≤ n)
    (ok : pa ≠ 0)
    (fl : Flow r k l P)
    (idx : IndexAt (r.state l).cpu.external (reg (stage r k) 4) who) :
    Still r l (l+4+2) ∧ reg (stage r (l+4+2)) 4 = reg (stage r k) 4 ∧
      Cursor r (l+4+2) root who d (buf + num i) (hub + num i) (n-i) := by
  obtain ⟨op,bx,left,bounce⟩ := reload o here
    ((kept (userReg d) (by cases d <;> decide)).trans cur.bx)
    ((kept 3 (by decide)).trans cur.left)
    ((kept (bounceReg d) (by cases d <;> decide)).trans cur.buffer) count le
  have nz : reg (stage r (l+4)) 12 ≠ 0 := by
    rw [op.kept 12 (by decide),phys]
    exact ok
  have back := nonnull o op.dest nz
  have tail := op.still.trans back.still
  have sp' : reg (stage r (l+4+2)) 4 = reg (stage r k) 4 :=
    (back.kept 4 (by simp)).trans ((op.kept 4 (by decide)).trans ptr)
  refine ⟨tail,sp',⟨back.dest,?_,?_,?_,(back.kept _ (by simp)).trans bx,
    (back.kept 3 (by simp)).trans left,(back.kept _ (by simp)).trans bounce⟩⟩
  · rw [back.kept 5 (by simp),op.kept 5 (by decide),kept 5 (by decide),cur.bp,sp']
  · rw [sp']
    exact idx.above (.plain tail.frame)
  · rw [sp']
    exact cur.room.move fun _ c => (fl.cell c).transport tail.frame

theorem iteration (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (span : Span (r.state k).cpu.external who buf n d pa)
    (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst (chunk buf n))
    (beginAt : Begins d pa hub src dst) :
    let m := chunk buf n
    let l := k+(38+leafCost buf+5*m)
    Moved r k l src dst m (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    Cursor r l root who d (buf + num m) (hub + num m) (n-m) := by
  obtain ⟨setup,phys,count,dx,di,si⟩ := prepare o cur words span pos cap beginAt
  let sp := reg (stage r k) 4
  have front : Flow r k (k+5+leafCost buf+3+14) (StackPart sp) := setup.flow
  have room := cur.room.move fun _ => front.cell
  have first := batch.grow front
  obtain ⟨gt,le⟩ := chunkBounds buf pos
  obtain ⟨here,ptr,regs,mv⟩ := Direct.invoke o setup.dest (map.keep setup.high)
    room (setup.kept 4 (by decide)) first di si dx gt (by omega)
  let j := k+5+leafCost buf+3+14+(10+5*chunk buf n)
  have bd := cur.idx.hi
  have size : sp.toNat ≤ 0x1600000 := by unfold sp; omega
  have moved := mv.before batch front size
  obtain ⟨tail,ptr',cur'⟩ := resume cur o here ptr (by
    intro i hi
    exact (regs i (by rcases hi with rfl|rfl|rfl|rfl <;> decide)).trans
      (setup.kept i (by rcases hi with rfl|rfl|rfl|rfl <;> decide)))
    ((regs 12 (by decide)).trans phys) ((regs 13 (by decide)).trans count) le
    (Hybrid.translate_leaf_nonzero (span.first pos).2) moved.flow
    (cur.idx.above (moved.above batch cur.idx.lo))
  dsimp only
  rw [show k+(38+leafCost buf+5*chunk buf n) = j+4+2 by unfold j; omega]
  exact ⟨moved.after batch (.plain tail) size,ptr',cur'⟩

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
