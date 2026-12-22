import Harness.Proofs.NicSysTxRegs

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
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

def Hardware (x : Word) := Driver x ∨ Dma x ∨ Mmio x
theorem hardwareOk : Allowed sp Hardware := by
  intro x h
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

def txDesc (tail : H) : Word := 0x1604000 + slotOffset (tail.setWidth 8)
def lenCtrl (tail : H) (len : Word) : B :=
  (((tail.setWidth 32 &&& 0x100) <<< 16) ||| len.setWidth 32) ^^^ 0x1d000000

theorem txDescBound (tail : H) : 0x1600000 ≤ (txDesc tail).toNat ∧ (txDesc tail).toNat+16 ≤ 0x1630000 := by
  have bound := slotBound (tail.setWidth 8)
  unfold txDesc
  rw [BitVec.toNat_add]
  change 0x1600000 ≤ (0x1604000 + _) % _ ∧ (0x1604000 + _) % _ + _ ≤ _
  omega

def Published (r : KernelRun) (k : Nat) (root sp ret len : Word) :=
  let tail := D r k txTail 16
  let d := txDesc tail
  StoreAt r (k+2) (d+4) (0#32) ∧
  StoreAt r (k+3) (d+8) (txBuffer.setWidth 32) ∧
  StoreAt r (k+4) (d+12) (0#32) ∧
  StoreAt r (k+10) d (lenCtrl tail len) ∧
  StoreAt r (k+13) txTail (bump tail) ∧
  D r (k+14) txTail 16 = bump tail ∧
  StoreAt r (k+16) 0xa8001040 ((bump tail).setWidth 32) ∧
  Reached r (k+22) root 0x2095e0 ∧ Caller r (k+22) sp ret ∧ R r (k+22) 7 = len

theorem txPublish (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x20953d)
    (z : TxRegs r k root sp ret len) :
    Published r k root sp ret len ∧ Trace r k (k+22) Hardware := by
  have stackMax := stackFloor_max
  let tail := D r k txTail 16
  let d := txDesc tail
  have bd : 0x1600000 ≤ d.toNat ∧ d.toNat+16 ≤ 0x1630000 := txDescBound tail
  have offD4 : 0x1600000 ≤ (d+4).toNat ∧ (d+4).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 4 (by decide)
  have offD8 : 0x1600000 ≤ (d+8).toNat ∧ (d+8).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 8 (by decide)
  have offD12 : 0x1600000 ≤ (d+12).toNat ∧ (d+12).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 12 (by decide)
  have s20953d := op20953d o h (a := txTail) rfl
    (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) (loadByte r k txTail)
  have s209544 := op209544 o s20953d.dest
  have off : R r (k+2) 0 = slotOffset (tail.setWidth 8) := by
    rw [s209544.val,s20953d.val,narrow _ (by decide : 32 ≤ 64)]; rfl
  have address (n : Word) : slotOffset (tail.setWidth 8) + (0x1604000+n) = d+n := by
    rw [←BitVec.add_assoc,BitVec.add_comm _ (0x1604000 : Word)]; rfl
  have s209547 := op209547 o s209544.dest (a := d+4) (by
    rw [off]
    exact address 4)
    (env.wr s209544.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s209551 := op209551 o s209547.dest (a := d+8) (by
    rw [s209547.regs 0,off]
    exact address 8)
    (env.wr s209547.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s20955b := op20955b o s209551.dest (a := d+12) (by
    rw [s209551.regs 0,s209547.regs 0,off]
    exact address 12)
    (env.wr s209551.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have first : Trace r k (k+5) Dma :=
    ((s20953d.trace.trans s209544.trace).beforeStep ((s209547.trace.join s209551.trace).join s20955b.trace)).allow
      (by intro x hx; unfold fields at hx; unfold Dma; omega)
  have stable (l : Nat) (tr : Trace r k l Dma) : D r l txTail 16 = tail :=
    tr.load o _ _ (by decide) (by intro x hx hd; have := hd.1; simp [fields,txTail] at hx; omega)
  have tail1 := stable _ first
  have s209565 := op209565 o s20955b.dest (a := txTail) rfl
    (env.live s20955b.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) tail1
  have s20956c := op20956c o s209565.dest
  have s209572 := op209572 o s20956c.dest
  have s209575 := op209575 o s209572.dest
  have s209577 := op209577 o s209575.dest
  have length : R r (k+8) 3 = len := ((s209572.other 3 (by decide)).trans ((s20956c.other 3 (by decide)).trans ((s209565.other 3 (by decide)).trans ((s20955b.regs 3).trans ((s209551.regs 3).trans ((s209547.regs 3).trans ((s209544.other 3 (by decide)).trans ((s20953d.other 3 (by decide)).trans (z.size)))))))))
  have ctrl : (R r (k+10) 1).setWidth 32 = lenCtrl tail len := by
    rw [s209577.val,s209575.val,length,s209572.val,s20956c.val,s209565.val]
    simp only [narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    rfl
  have s20957d := op20957d o s209577.dest (a := d) (by rw [s209577.other 0 (by decide),s209575.other 0 (by decide),s209572.other 0 (by decide),s20956c.other 0 (by decide),s209565.other 0 (by decide),s20955b.regs 0,s209551.regs 0,s209547.regs 0,off,BitVec.add_comm]; rfl)
    (env.wr s209577.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have firstD : Trace r k (k+11) Dma :=
    (first.afterStep ((((s209565.trace.trans s20956c.trace).trans s209572.trace).trans s209575.trace).trans s209577.trace)).trans
      (s20957d.trace.allow (by intro x hx; unfold fields at hx; unfold Dma; omega))
  have tail2 := stable _ firstD
  have s209583 := op209583 o s20957d.dest (a := txTail) rfl
    (env.live s20957d.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) tail2
  have s20958a := op20958a o s209583.dest
  have s20958c := op20958c o s20958a.dest (a := txTail) rfl
    (env.wr s20958a.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide))
  have incr : (R r (k+13) 0).setWidth 16 = bump tail := by
    rw [s20958a.val,s209583.val,narrow _ (by decide : 16 ≤ 64),
      narrow _ (by decide : 32 ≤ 64),inc16]
  have wrTail := s20958c.issue
  have nextTail := s20958c.load (by decide) (by decide) (by decide)
  rw [incr] at wrTail nextTail
  have s209593 := op209593 o s20958c.dest
  have s209596 := op209596 o s209593.dest
  have s20959b := op20959b o s209596.dest (a := 0xa8001040) (by rw [s209596.val]; rfl)
    (by unfold Bar; decide) (env.txMap s209596.dest)
  have s20959d := op20959d o s20959b.dest
  have bell := s20959b.issue
  rw [s209596.other 0 (by decide),s209593.val,s20958c.regs,incr,
    narrow _ (by decide : 32 ≤ 64)] at bell
  have wrCtrl := s20957d.issue
  rw [ctrl] at wrCtrl
  have hw : Trace r k (k+18) Hardware := by
    have mid := (firstD.afterStep (s209583.trace.trans s20958a.trace)).join s20958c.trace
    have last := ((mid.afterStep (s209593.trace.trans s209596.trace)).join s20959b.trace).afterStep s20959d.trace
    apply last.allow
    intro x hx
    rcases hx with (dma|drv)|bar
    · exact .inr (.inl dma)
    · left; simp [fields,txTail] at drv; unfold Driver; omega
    · right; right; simp [fields] at bar; unfold Mmio; omega
  have body := z.body.next o hw hardwareOk
    ((s20959d.other 4 (by decide)).trans ((s20959b.regs 4).trans ((s209596.other 4 (by decide)).trans ((s209593.other 4 (by decide)).trans ((s20958c.regs 4).trans ((s20958a.other 4 (by decide)).trans ((s209583.other 4 (by decide)).trans ((s20957d.regs 4).trans ((s209577.other 4 (by decide)).trans ((s209575.other 4 (by decide)).trans ((s209572.other 4 (by decide)).trans ((s20956c.other 4 (by decide)).trans ((s209565.other 4 (by decide)).trans ((s20955b.regs 4).trans ((s209551.regs 4).trans ((s209547.regs 4).trans ((s209544.other 4 (by decide)).trans ((s20953d.other 4 (by decide)).trans (z.body.ptr)))))))))))))))))))
    ((s20959d.other 5 (by decide)).trans ((s20959b.regs 5).trans ((s209596.other 5 (by decide)).trans ((s209593.other 5 (by decide)).trans ((s20958c.regs 5).trans ((s20958a.other 5 (by decide)).trans ((s209583.other 5 (by decide)).trans ((s20957d.regs 5).trans ((s209577.other 5 (by decide)).trans ((s209575.other 5 (by decide)).trans ((s209572.other 5 (by decide)).trans ((s20956c.other 5 (by decide)).trans ((s209565.other 5 (by decide)).trans ((s20955b.regs 5).trans ((s209551.regs 5).trans ((s209547.regs 5).trans ((s209544.other 5 (by decide)).trans ((s20953d.other 5 (by decide)).trans (z.body.bp)))))))))))))))))))
  obtain ⟨pc,caller,tr,arg⟩ := tailCall o env s20959d.dest body
  have size : R r (k+18) 7 = len := s20959d.val.trans ((s20959b.regs 3).trans ((s209596.other 3 (by decide)).trans ((s209593.other 3 (by decide)).trans ((s20958c.regs 3).trans ((s20958a.other 3 (by decide)).trans ((s209583.other 3 (by decide)).trans ((s20957d.regs 3).trans ((s209577.other 3 (by decide)).trans ((s209575.other 3 (by decide)).trans (length))))))))))
  exact ⟨⟨s209547.issue,s209551.issue,s20955b.issue,wrCtrl,wrTail,nextTail,bell,
    pc,caller,arg.trans size⟩,hw.afterStep tr⟩

end JobChannel.HTTPS.Agent.Low.NicSys
