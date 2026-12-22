import Harness.Proofs.NicSysPollOps
import Harness.Proofs.NicSysRuntime

noncomputable section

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

def rxCompletion (head : H) : Word := 0x1605000 + slotOffset (head.setWidth 8)
def phase (head : H) := decide (head.setWidth 32 &&& 0x100 = 0)
def readyBit (head : H) (status : B) : Bool :=
  decide ((status &&& 0x1000000 ≠ 0) ↔ phase head = true)

theorem readyXor (head : H) (status : B) :
    ((if (decide (status &&& 0x1000000 = 0)) then 1 else 0 : Byte) ^^^
      (if phase head then 1 else 0 : Byte)).setWidth 64 = boolWord (readyBit head status) := by
  unfold readyBit
  generalize status &&& 0x1000000 = y
  cases phase head <;> by_cases z : y = 0 <;> simp only [z,ne_eq,decide_true,decide_false,not_true_eq_false,not_false_eq_true,Bool.false_eq_true,iff_false,iff_true] <;> rfl

theorem readyBound (head : H) : 0x1605000 ≤ (rxCompletion head).toNat ∧
    (rxCompletion head).toNat + 16 ≤ 0x1606000 := by
  have bound := slotBound (head.setWidth 8)
  unfold rxCompletion
  rw [BitVec.toNat_add]
  change 0x1605000 ≤ (0x1605000 + _) % _ ∧ (0x1605000 + _) % _ + _ ≤ _
  omega

structure Returned (r : KernelRun) (k l : Nat) (root sp ret ans : Word) (P : Word → Prop) : Prop where
  dest : Reached r l root ret
  trace : Trace r k l P
  stack : R r l 4 = sp + 8
  val : R r l 0 = ans

theorem Returned.prepend {ans : Word} (b : Returned r l u root sp ret ans P) (a : Trace r k l P) :
    Returned r k u root sp ret ans P := ⟨b.dest,a.trans b.trace,b.stack,b.val⟩

theorem Returned.allow {ans : Word} (b : Returned r k l root sp ret ans P) (inc : ∀ x, P x → Q x) :
    Returned r k l root sp ret ans Q := ⟨b.dest,b.trace.allow inc,b.stack,b.val⟩

structure Caller (r : KernelRun) (k : Nat) (sp ret : Word) : Prop where
  ptr : R r k 4 = sp
  top : D r k sp 64 = ret
  room : Room sp
  low : ret.toNat < 2^32

theorem Trace.caller (t : Trace r k l (StackPart sp)) (o : Ordinary r) (room : Room sp)
    (top : D r k sp 64 = ret) : D r l sp 64 = ret :=
  (t.load o sp 64 room.2 (by intro x hx hp; have := hx.1; have := hp.2; omega)).trans top

def readiness (r : KernelRun) (k : Nat) : Word :=
  let head := D r k rxHead 16
  if D r k online 32 = 0 then 0 else boolWord (readyBit head (D r (k+9) (rxCompletion head) 32))

structure ReadyReturn (r : KernelRun) (k l : Nat) (root sp ret ans : Word) : Prop
    extends Returned r k l root sp ret ans (StackPart sp) where
  flow : Flow r k l (StackPart sp)
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → R r l j = R r k j

theorem nic_rx_ready_full (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209690)
    (c : Caller r k sp ret) :
    ∃ l, ReadyReturn r k l root sp ret (readiness r k) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  obtain ⟨ptr,top,room,low⟩ := c
  have ⟨lo,hi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  obtain ⟨a,fa⟩ := op209690 o h (a := online) rfl
    (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) rfl
  have flag : cc (stage r (k+1)) 4 = decide (D r k online 32 = 0) := by rw [cc,fa,cmpE]
  by_cases down : D r k online 32 = 0
  · have b := op209697 o a.dest true (flag.trans (decide_eq_true down))
    have z := op2096c6 o b.dest
    have tr : Trace r k (k+3) (StackPart sp) := ((a.trace.trans b.trace).trans z.trace).free
    have e := op2096c8 o z.dest (by rw [z.other 4 (by decide),b.regs,a.regs,ptr])
      ⟨env.cell z.dest (by unfold DriverPC; decide) sp (by omega) hi,tr.caller o room top⟩ low
    have full := tr.afterStep e.trace
    refine ⟨k+4,⟨e.dest,full,e.val,?_⟩,
      .plain ((a.still.trans b.still).trans (z.still.trans e.still)),?_⟩
    · rw [readiness,ite_eq_left down,e.other 0 (by decide),z.val]
    · intro j j0 _ j4; rw [e.other j j4,z.other j j0,b.regs,a.regs]
  have b := op209697 o a.dest false (flag.trans (decide_eq_false down))
  obtain ⟨c,tc⟩ := op209699 o b.dest (a := sp-8) (by rw [b.regs,a.regs,ptr])
    (env.cell b.dest (by unfold DriverPC; decide) _ (by omega) (by omega))
  have d := op20969a o c.dest
  have pre : Trace r k (k+3) (StackPart sp) :=
    (a.trace.trans b.trace).beforeStep (tc.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega))
  have headVal := (pre.afterStep d.trace).load o rxHead 16 (by decide)
    (by intro x hx hs; have := hs.1; simp [fields,rxHead] at hx; omega)
  have e := op20969d o d.dest (a := rxHead) rfl
    (env.live d.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) headVal
  have f := op2096a4 o e.dest
  have g := op2096a7 o f.dest
  obtain ⟨i,fi⟩ := op2096aa o g.dest
  have j := op2096af o i.dest
  have offset : R r (k+9) 1 = slotOffset ((D r k rxHead 16).setWidth 8) := by
    rw [j.other 1 (by decide),i.regs,g.val,f.val,e.val,
      narrow _ (by decide : 8 ≤ 64),narrow _ (by decide : 32 ≤ 64)]
    rfl
  have ⟨cqLo,cqHi⟩ := readyBound (D r k rxHead 16)
  obtain ⟨m,fm⟩ := op2096b2 o j.dest (a := rxCompletion (D r k rxHead 16))
    (by rw [offset,BitVec.add_comm]; rfl)
    (env.live j.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  have n := op2096bc o m.dest
  have p := op2096bf o n.dest
  have q := op2096c1 o p.dest
  have answer : R r (k+13) 0 = boolWord (readyBit (D r k rxHead 16)
      (D r (k+9) (rxCompletion (D r k rxHead 16)) 32)) := by
    rw [q.val,p.val,mergeByte,n.val,n.other 0 (by decide),m.regs 0,j.val,mergeByte,mergeByte,
      fm,fi,g.other 0 (by decide),f.other 0 (by decide),e.val,narrow _ (by decide : 32 ≤ 64)]
    exact readyXor _ _
  have ptr' : R r (k+13) 4 = sp-8 := by
    rw [q.other 4 (by decide),p.other 4 (by decide),n.other 4 (by decide),m.regs 4,
      j.other 4 (by decide),i.regs 4,g.other 4 (by decide),f.other 4 (by decide),
      e.other 4 (by decide),d.other 4 (by decide)]
    exact c.ptr
  have saved : Trace r (k+3) (k+13) noneAt :=
    ((((((((d.trace.trans e.trace).trans f.trace).trans g.trace).trans i.trace).trans
      j.trace).trans m.trace).trans n.trace).trans p.trace).trans q.trace
  obtain ⟨z,tz⟩ := op2096c4 o q.dest ptr' (w := R r k 5)
    ⟨env.cell q.dest (by unfold DriverPC; decide) _ (by omega) (by omega),
      (noLoad saved o (sp-8) 64 (by omega)).trans (c.top.trans (by rw [b.regs,a.regs]))⟩
  have tr := (pre.afterStep saved).afterStep tz
  have fin := op2096c5 o z.dest (z.ptr.trans (BitVec.sub_add_cancel sp 8))
    ⟨env.cell z.dest (by unfold DriverPC; decide) _ (by omega) hi,tr.caller o room top⟩ low
  have full := tr.afterStep fin.trace
  have body := (((d.still.trans e.still).trans (f.still.trans g.still)).trans
    ((i.still.trans j.still).trans (m.still.trans n.still))).trans
    ((p.still.trans q.still).trans (z.still.trans fin.still))
  have fl : Flow r k (k+15) (StackPart sp) := (Flow.plain (a.still.trans b.still)).trans
    ((Flow.push c (by omega)).trans (.plain body))
  refine ⟨k+15,⟨fin.dest,full,fin.val,?_⟩,fl,?_⟩
  · rw [readiness,ite_eq_right down,fin.other 0 (by decide)]
    exact (z.regs 0 (by decide) (by decide)).trans answer
  · intro x x0 x1 x4
    rw [fin.other x x4]
    by_cases bp : x = 5
    · subst x; exact z.val
    have bpPop : R r (k+14) x = R r (k+13) x := z.regs x bp x4
    have bpPush : R r (k+3) x = R r (k+2) x := c.regs x x4
    rw [bpPop,q.other x x0,p.other x x1,n.other x x1,m.regs,j.other x x0,
      i.regs,g.other x x1,f.other x x1,e.other x x0,d.other x bp,bpPush,b.regs,a.regs]

theorem nic_rx_ready (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209690)
    (c : Caller r k sp ret) :
    ∃ l, Returned r k l root sp ret (readiness r k) (StackPart sp) ∧
      Quiet r k l ∧ Confinement r k l ∧ R r l 5 = R r k 5 := by
  obtain ⟨l,out⟩ := nic_rx_ready_full o env h c
  exact ⟨l,out.toReturned,out.flow.quiet,allConfinement o (out.trace.allow fun _ => Or.inl),
    out.keep 5 (by decide) (by decide) (by decide)⟩

end JobChannel.HTTPS.Agent.Low.NicSys
