import Harness.Proofs.CopyStash
import Harness.Proofs.ProbePages

noncomputable section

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

theorem stackStatic (h : Flow r k l (StackPart sp)) : Over r k l :=
  ⟨h.order,fun j lo hi x hx => h.tick j lo hi x hx (fun hit => Nat.not_lt_of_ge hit.1 hx),h.quiet⟩

theorem stackHigh (h : Flow r k l (StackPart sp)) (bd : sp.toNat ≤ 0x1600000) : Held r k l := by
  refine ⟨?_,h.fixed⟩
  intro x hx
  refine h.frame x (.inr hx) ?_
  unfold remoteByte at hx
  unfold StackPart
  omega

structure CopyBody (r : KernelRun) (entry k : Nat) (ret sp : Word)
    (d : Bool) (buf hub : Word) (n : Nat) : Prop where
  flow : Flow r entry k (StackPart (reg (stage r entry) 4))
  pos : sp = reg (stage r entry) 4 - 72
  top : (sp+24).toNat ≤ (reg (stage r entry) 4).toNat
  room : LocalSpace (r.state k).cpu.external sp
  stack : Words (r.state k).cpu.external (sp+24) (readStack r entry ret).tail
  ptr : reg (stage r k) 4 = sp
  bp : reg (stage r k) 5 = sp+64
  bx : reg (stage r k) (userReg d) = buf
  left : reg (stage r k) 3 = num n
  buffer : reg (stage r k) (bounceReg d) = hub

theorem CopyBody.step (h : CopyBody r entry k ret sp d buf hub n)
    (flow : Flow r k l (StackPart (sp+24)))
    (keep : ∀ j, j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 14 ∨ j = 15 →
      reg (stage r l) j = reg (stage r k) j) :
    CopyBody r entry l ret sp d buf hub n := by
  refine ⟨h.flow.trans (flow.allow fun x hit => ⟨hit.1,Nat.lt_of_lt_of_le hit.2 h.top⟩),
    h.pos,h.top,h.room.keep flow,h.stack.above ?_,(keep 4 (by decide)).trans h.ptr,
    (keep 5 (by decide)).trans h.bp,(keep _ (by cases d <;> decide)).trans h.bx,
    (keep 3 (by decide)).trans h.left,(keep _ (by cases d <;> decide)).trans h.buffer⟩
  exact fun x lo hi => flow.frame x (.inl hi) fun bad => Nat.not_lt_of_ge lo bad.2

theorem padEq (sp : Word) : sp - 8 = sp - 72 + 64 := by
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact congrArg (sp + ·) (by decide)

theorem copyStart (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (cap : n ≤ 4096) :
    CopyBody r k (k+13) ret (reg (stage r k) 4 - 72) d buf hub n ∧
    Reached r (k+13) root (if n = 0 then atCheckedPC d 0x2059d3 else atOffset d 0x20598f) ∧
    reg (stage r (k+13)) 7 = Roles.procAddr who := by
  have h := save o a
  obtain ⟨args,u,c,b⟩ := copyArgs (buf := buf) (hub := hub) (n := n) o h.dest
    ((h.regs 6 (by decide) (by decide)).trans si) ((h.regs 2 (by decide) (by decide)).trans dx)
    ((h.regs 1 (by decide) (by decide)).trans cx) cap
  have room := LocalSpace.ofReserve h.room
  have free : Flow r (k+8) (k+13) (StackPart (reg (stage r k) 4)) := .plain args.still
  have top := room.addr
  have low := a.stack.words.first.lo
  have bd : (reg (stage r (k+8)) 4 + 24).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [top.2.2.1,h.pos,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
    omega
  refine ⟨⟨h.flow.trans free,rfl,?_,?_,?_,(args.kept 4 (by decide)).trans h.pos,
    (args.kept 5 (by decide)).trans (h.bp.trans (padEq _)),u,c,b⟩,args.dest,
    (args.kept 7 (by decide)).trans ((h.regs 7 (by decide) (by decide)).trans di)⟩
  · rwa [h.pos] at bd
  · rw [←h.pos]; exact room.keep free
  · rw [←h.pos]; exact h.stack.above (.plain args.still.frame)

structure IndexAt (mem : Ram) (sp : Word) (who : Fin 16) : Prop extends Cell mem sp where
  read : Backed mem (sp+12) 4
  endAt : (sp+12).toNat + 4 ≤ 0x1600000
  start : (sp+12).toNat = sp.toNat+12
  value : memLoad mem (sp+12) 32 = BitVec.ofNat 32 who.val

theorem IndexAt.above (h : IndexAt mem sp who) (keep : Above mem' mem sp) :
    IndexAt mem' sp who := by
  have hi := h.hi
  have endAt := h.endAt
  have start := h.start
  have each (i : Nat) (lt : i < 4) :
      mem'[sp+12+BitVec.ofNat 64 i]? = mem[sp+12+BitVec.ofNat 64 i]? :=
    keep _ (by rw [Pipes.small_add (by omega)]; omega) (by rw [Pipes.small_add (by omega)]; omega)
  refine ⟨⟨h.lo,h.hi,?_⟩,⟨h.read.lo,h.read.hi,?_⟩,endAt,start,?_⟩
  · intro i lt
    rw [keep _ (by rw [Pipes.small_add (by omega)]; omega) (by rw [Pipes.small_add (by omega)]; omega)]
    exact h.live i lt
  · intro i lt; rw [each i lt]; exact h.read.live i lt
  · exact (memLoad_congr fun i lt => congrArg (fun o : Option UInt8 => o.getD 0) (each i lt)).trans h.value

structure Cursor (r : KernelRun) (k : Nat) (root : Word) (who : Fin 16) (d : Bool)
    (buf hub : Word) (n : Nat) : Prop where
  here : Reached r k root (atLoop d 0x2059f5)
  bp : reg (stage r k) 5 = reg (stage r k) 4 + 64
  idx : IndexAt (r.state k).cpu.external (reg (stage r k) 4) who
  room : Space (r.state k).cpu.external (reg (stage r k) 4) 2
  bx : reg (stage r k) (userReg d) = buf
  left : reg (stage r k) 3 = num n
  buffer : reg (stage r k) (bounceReg d) = hub

def savedWords (r : KernelRun) (k : Nat) (_who : Fin 16) (ret : Word) :=
  0 :: (readStack r k ret).tail

structure FrameWords (mem : Ram) (sp : Word) (vs : List Word) : Prop where
  start : sp.toNat ≤ (sp+16).toNat
  cells : Words mem (sp+16) vs

theorem FrameWords.survive {vs : List Word}
    (h : FrameWords (r.state k).cpu.external (reg (stage r k) 4) vs)
    (hold : Pipes.Kept r k l) : FrameWords (r.state l).cpu.external (reg (stage r l) 4) vs := by
  rw [hold.ptr]
  exact ⟨h.start,h.cells.above fun x lo hi => hold.above x (Nat.le_trans h.start lo) hi⟩

structure Frame (r : KernelRun) (k l : Nat) (who : Fin 16) (ret : Word) : Prop where
  pos : reg (stage r l) 4 = reg (stage r k) 4 - 72
  words : FrameWords (r.state l).cpu.external (reg (stage r l) 4) (savedWords r k who ret)

theorem toIndex (o : Ordinary r) (a : CopyBody r entry k ret sp d buf hub n)
    (h : Reached r k root (atCheckedPC d 0x2059d3)) (di : reg (stage r k) 7 = Roles.procAddr who) :
    Flow r entry (k+8) (StackPart (reg (stage r entry) 4)) ∧
    Frame r entry (k+8) who ret ∧ Cursor r (k+8) root who d buf hub n := by
  obtain ⟨b,idx⟩ := processIndex o h di
  have body := a.step (.plain b.still) fun j hj => b.kept j (by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide)
  have bp : reg (stage r (k+4)) 5 + 0xffffffffffffffcc = sp+12 := by
    rw [body.bp,BitVec.add_assoc]; rfl
  have put := writeIndex o b.dest bp idx body.room
  have clr := clearAnswer o (p := atCheckedPC d 0x2059e8) put.dest (by cases d; exact b2059e8; exact b205c0b)
  have bp' : reg (stage r (k+6)) 5 + 0xffffffffffffffd0 = sp+16 := by
    rw [show k+6 = k+4+1+1 from rfl,clr.other 5 (by decide),put.regs,body.bp,BitVec.add_assoc]
    rfl
  have status := writeSuccess (d := d) o (rebase clr.dest (by cases d <;> rfl)) bp' clr.val
    ((body.room.keep put.flow).keep (Flow.plain (P := StackPart sp) clr.still))
  have jump := toLoop o status.dest
  obtain ⟨start,mid,last,_⟩ := body.room.addr
  have lo := body.room.base.lo
  have first : Flow r (k+4) (k+5) (StackPart (sp+24)) := put.stack (by omega) (by omega)
  have second : Flow r (k+6) (k+7) (StackPart (sp+24)) := status.stack (by omega) (by omega)
  have tail := (first.trans (.plain clr.still)).trans (second.trans (.plain jump.still))
  have final := body.step tail (by
    intro j hj
    rw [jump.regs,status.regs,clr.other j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide),put.regs])
  have ans : Contains (r.state (k+8)).cpu.external (sp+16) 0 :=
    (show Contains (r.state (k+7)).cpu.external (sp+16) 0 from
      ⟨status.flow.cell ((body.room.keep put.flow).answer.transport clr.still.frame),status.loaded⟩).move jump.still.frame
  have value : memLoad (r.state (k+8)).cpu.external (sp+12) 32 = BitVec.ofNat 32 who.val := by
    refine Eq.trans ?_ put.loaded
    apply memLoad_congr
    intro i hi
    apply congrArg (fun o : Option UInt8 => o.getD 0)
    have addr := Pipes.small_add (a := sp+12) (i := i) (by omega)
    exact (jump.still.frame (sp+12+BitVec.ofNat 64 i) (by omega)).trans
      ((status.flow.frame (sp+12+BitVec.ofNat 64 i) (.inl (by omega))
        (by unfold SpillBytes; omega)).trans
        (clr.still.frame (sp+12+BitVec.ofNat 64 i) (by omega)))
  refine ⟨final.flow,⟨final.ptr.trans final.pos,?_⟩,⟨jump.dest,?_,?_,?_,final.bx,final.left,final.buffer⟩⟩
  · rw [final.ptr]
    refine ⟨by omega,ans,?_⟩
    rw [BitVec.add_assoc]; exact final.stack
  · rw [final.ptr]; exact final.bp
  · rw [final.ptr]; exact ⟨final.room.base,final.room.write.toBacked,by omega,start,value⟩
  · rw [final.ptr]; exact final.room.room

theorem enterEmpty (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num 0) :
    Flow r k (k+21) (StackPart (reg (stage r k) 4)) ∧ Frame r k (k+21) who ret ∧
    Cursor r (k+21) root who d buf hub 0 := by
  obtain ⟨body,atIndex,proc⟩ := copyStart (buf := buf) (hub := hub) o a di si dx cx (by decide)
  exact toIndex o body atIndex proc

end Transfer
end JobChannel.HTTPS.Agent.Low
