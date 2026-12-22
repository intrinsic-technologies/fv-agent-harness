import Harness.Proofs.NicSysRxCopy
import Harness.Proofs.NicSysPublish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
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

variable {e : Completion} {f : ByteArray} {status : B}

def rxDesc (tail : H) := (0x1606000 : Word) + slotOffset (tail.setWidth 8)
def rxCtrl (tail : H) : Byte := (if phase tail then 1 else 0) ||| 0x3c

theorem rxDescBound (tail : H) : 0x1600000 ≤ (rxDesc tail).toNat ∧ (rxDesc tail).toNat+16 ≤ 0x1630000 := by
  have bound := slotBound (tail.setWidth 8)
  unfold rxDesc
  rw [BitVec.toNat_add]
  change 0x1600000 ≤ (0x1606000 + _) % _ ∧ (0x1606000 + _) % _ + _ ≤ _
  omega

def bufferOf (idx : H) : Word := dmaBase + ((idx.setWidth 32 <<< 11).setWidth 64) + 0x10000

def Posting (x : Word) := Dma x ∨ fields rxTail 2 x ∨ fields 0xa8001044 4 x

theorem postingHardware (x : Word) (hx : Posting x) : Hardware x := by
  rcases hx with dma|tail|bell
  · exact .inr (.inl dma)
  · left; simp [fields,rxTail] at tail; unfold Driver; omega
  · right; right; simp [fields] at bell; unfold Mmio; omega

def DescriptorPosted (r : KernelRun) (k : Nat) (idx : H) :=
  let tail := D r k rxTail 16
  let d := rxDesc tail
  StoreAt r (k+5) d (0x800#16) ∧ StoreAt r (k+6) (d+4) idx ∧
  StoreAt r (k+7) (d+8) ((bufferOf idx).setWidth 32) ∧ StoreAt r (k+8) (d+12) (0#16) ∧
  StoreAt r (k+13) (d+3) (rxCtrl tail) ∧ StoreAt r (k+15) rxTail (bump tail) ∧
  StoreAt r (k+18) 0xa8001044 ((bump tail).setWidth 32)

theorem bufferWord (idx : H) :
    (idx.setWidth 32 <<< 11) + 0x1610000 = (bufferOf idx).setWidth 32 := by
  unfold bufferOf
  rw [BitVec.setWidth_add _ _ (by decide),BitVec.setWidth_add _ _ (by decide),
    narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,BitVec.add_comm (dmaBase.setWidth 32),BitVec.add_assoc]
  rfl

theorem post_rx_procedure (o : Ordinary r) (env : Runtime r root)
    (h : Reached r k root 0x20981e) (idx : H) (arg : R r k 14 = idx.setWidth 64)
    (base : R r k 13 = 0x1605000) :
    Reached r (k+19) root 0x20988f ∧ Trace r k (k+19) Posting ∧
    R r (k+19) 4 = R r k 4 ∧ R r (k+19) 5 = R r k 5 ∧ R r (k+19) 0 = R r k 0 ∧
    DescriptorPosted r k idx ∧ D r (k+19) rxTail 16 = bump (D r k rxTail 16) ∧
    Confinement r k (k+19) := by
  have stackMax := stackFloor_max
  let tail := D r k rxTail 16
  let d := rxDesc tail
  have bd : 0x1600000 ≤ d.toNat ∧ d.toNat+16 ≤ 0x1630000 := rxDescBound tail
  have offD3 : 0x1600000 ≤ (d+3).toNat ∧ (d+3).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 3 (by decide)
  have offD4 : 0x1600000 ≤ (d+4).toNat ∧ (d+4).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 4 (by decide)
  have offD8 : 0x1600000 ≤ (d+8).toNat ∧ (d+8).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 8 (by decide)
  have offD12 : 0x1600000 ≤ (d+12).toNat ∧ (d+12).toNat+4 ≤ 0x1630000 :=
    smallOff bd.1 bd.2 12 (by decide)
  have s20981e := op20981e o h
  have s209821 := op209821 o s20981e.dest
  have s209824 := op209824 o s209821.dest
  have s20982a := op20982a o s209824.dest (a := rxTail) rfl
    (env.live s209824.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) ((noLoad ((s20981e.trace.trans s209821.trace).trans s209824.trace) o _ _ (by decide)).trans (loadByte r k rxTail))
  have s209831 := op209831 o s20982a.dest
  have addr : (R r (k+3) 1).setWidth 32 = (bufferOf idx).setWidth 32 := by
    rw [s209824.val,s209821.val,s20981e.val,arg,narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,
      narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,narrow _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq,narrow _ (by decide : 32 ≤ 64),bufferWord]
  have off : R r (k+5) 2 = slotOffset (tail.setWidth 8) := by
    rw [s209831.val,s20982a.val,narrow _ (by decide : 32 ≤ 64)]; rfl
  have cq : R r (k+5) 13 = 0x1605000 := ((s209831.other 13 (by decide)).trans ((s20982a.other 13 (by decide)).trans ((s209824.other 13 (by decide)).trans ((s209821.other 13 (by decide)).trans ((s20981e.other 13 (by decide)).trans (base))))))
  have firstAddr : R r (k+5) 13 + (R r (k+5) 2 <<< 0) + 0x1000 = d := by
    rw [cq,off,BitVec.shiftLeft_zero,BitVec.add_comm (0x1605000 : Word),BitVec.add_assoc,BitVec.add_comm]; rfl
  have address (n : Word) :
      R r (k+5) 13 + (R r (k+5) 2 <<< 0) + (0x1000+n) = d+n := by
    rw [←BitVec.add_assoc,firstAddr]
  have s209834 := op209834 o s209831.dest (a := d) firstAddr
    (env.wr s209831.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s20983f := op20983f o s209834.dest (a := d+4) (by
    rw [s209834.regs 13,s209834.regs 2]
    exact address 4)
    (env.wr s209834.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s209848 := op209848 o s20983f.dest (a := d+8) (by
    rw [s20983f.regs 13,s209834.regs 13,s20983f.regs 2,s209834.regs 2]
    exact address 8)
    (env.wr s20983f.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s209850 := op209850 o s209848.dest (a := d+12) (by
    rw [s209848.regs 13,s20983f.regs 13,s209834.regs 13,s209848.regs 2,s20983f.regs 2,s209834.regs 2]
    exact address 12)
    (env.wr s209848.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have wi := s20983f.issue
  rw [s209834.regs 14,s209831.other 14 (by decide),s20982a.other 14 (by decide),s209824.other 14 (by decide),s209821.other 14 (by decide),s20981e.other 14 (by decide),arg,narrow _ (by decide : 16 ≤ 64),BitVec.setWidth_eq] at wi
  have wa := s209848.issue
  rw [s20983f.regs 1,s209834.regs 1,s209831.other 1 (by decide),s20982a.other 1 (by decide),addr] at wa
  have first : Trace r k (k+9) Dma :=
    (((((s20981e.trace.trans s209821.trace).trans s209824.trace).trans s20982a.trace).trans s209831.trace).beforeStep
      (((s209834.trace.join s20983f.trace).join s209848.trace).join s209850.trace)).allow
        (by intro x hx; unfold fields at hx; unfold Dma; omega)
  have t1 : D r (k+9) rxTail 16 = tail :=
    first.load o _ _ (by decide) (by intro x hx hd; have := hd.1; simp [fields,rxTail] at hx; omega)
  have s20985b := op20985b o s209850.dest (a := rxTail) rfl
    (env.live s209850.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) t1
  obtain ⟨s209862,g209862⟩ := op209862 o s20985b.dest
  have s209868 := op209868 o s209862.dest
  have s20986c := op20986c o s209868.dest
  have s209870 := op209870 o s20986c.dest (a := d+3) (by
    rw [s20986c.other 13 (by decide),s209868.other 13 (by decide),s209862.regs 13,s20985b.other 13 (by decide),s209850.regs 13,s209848.regs 13,s20983f.regs 13,s209834.regs 13,s20986c.other 2 (by decide),s209868.other 2 (by decide),s209862.regs 2,s20985b.other 2 (by decide),s209850.regs 2,s209848.regs 2,s20983f.regs 2,s209834.regs 2]
    exact address 3)
    (env.wr s20986c.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega))
  have s209878 := op209878 o s209870.dest
  have s20987a := op20987a o s209878.dest (a := rxTail) rfl
    (env.wr s209878.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide))
  have wc := s209870.issue
  rw [s20986c.val,mergeByte,s209868.val,mergeByte,g209862,s20985b.val,
    narrow _ (by decide : 32 ≤ 64)] at wc
  have incr : (R r (k+15) 1).setWidth 16 = bump tail := by
    rw [s209878.val,s209870.regs 1,s20986c.other 1 (by decide),s209868.other 1 (by decide),
      s209862.regs 1,s20985b.val,narrow _ (by decide : 16 ≤ 64),
      narrow _ (by decide : 32 ≤ 64),inc16]
  have wrTail := s20987a.issue
  have nextTail := s20987a.load (by decide) (by decide) (by decide)
  rw [incr] at wrTail nextTail
  have dma : Trace r k (k+15) Dma :=
    ((first.afterStep (((s20985b.trace.trans s209862.trace).trans s209868.trace).trans s20986c.trace)).trans
      (s209870.trace.allow (by intro x hx; unfold fields at hx; unfold Dma; omega))).afterStep s209878.trace
  have s209881 := op209881 o s20987a.dest (a := rxTail) rfl
    (env.live s20987a.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) nextTail
  have s209888 := op209888 o s209881.dest
  have s20988d := op20988d o s209888.dest (a := 0xa8001044) (by rw [s209888.val]; rfl)
    (by unfold Bar; decide) (env.rxMap s209888.dest)
  have bell := s20988d.issue
  rw [s209888.other 1 (by decide),s209881.val,narrow _ (by decide : 32 ≤ 64)] at bell
  have last := (s209881.trace.trans s209888.trace).beforeStep s20988d.trace
  have tr : Trace r k (k+19) Posting :=
    ((dma.join s20987a.trace).join last).allow (by
      intro x hx; rcases hx with (mem|tail)|bar
      · exact .inl mem
      · exact .inr (.inl tail)
      · exact .inr (.inr bar))
  have finalTail := (last.load o rxTail 16 (by decide) (by
    intro x hx bar; simp [fields,rxTail] at hx; simp [fields] at bar; omega)).trans nextTail
  refine ⟨s20988d.dest,tr,
    ((s20988d.regs 4).trans ((s209888.other 4 (by decide)).trans ((s209881.other 4 (by decide)).trans ((s20987a.regs 4).trans ((s209878.other 4 (by decide)).trans ((s209870.regs 4).trans ((s20986c.other 4 (by decide)).trans ((s209868.other 4 (by decide)).trans ((s209862.regs 4).trans ((s20985b.other 4 (by decide)).trans ((s209850.regs 4).trans ((s209848.regs 4).trans ((s20983f.regs 4).trans ((s209834.regs 4).trans ((s209831.other 4 (by decide)).trans ((s20982a.other 4 (by decide)).trans ((s209824.other 4 (by decide)).trans ((s209821.other 4 (by decide)).trans (s20981e.other 4 (by decide)))))))))))))))))))),
    ((s20988d.regs 5).trans ((s209888.other 5 (by decide)).trans ((s209881.other 5 (by decide)).trans ((s20987a.regs 5).trans ((s209878.other 5 (by decide)).trans ((s209870.regs 5).trans ((s20986c.other 5 (by decide)).trans ((s209868.other 5 (by decide)).trans ((s209862.regs 5).trans ((s20985b.other 5 (by decide)).trans ((s209850.regs 5).trans ((s209848.regs 5).trans ((s20983f.regs 5).trans ((s209834.regs 5).trans ((s209831.other 5 (by decide)).trans ((s20982a.other 5 (by decide)).trans ((s209824.other 5 (by decide)).trans ((s209821.other 5 (by decide)).trans (s20981e.other 5 (by decide)))))))))))))))))))),
    ((s20988d.regs 0).trans ((s209888.other 0 (by decide)).trans ((s209881.other 0 (by decide)).trans ((s20987a.regs 0).trans ((s209878.other 0 (by decide)).trans ((s209870.regs 0).trans ((s20986c.other 0 (by decide)).trans ((s209868.other 0 (by decide)).trans ((s209862.regs 0).trans ((s20985b.other 0 (by decide)).trans ((s209850.regs 0).trans ((s209848.regs 0).trans ((s20983f.regs 0).trans ((s209834.regs 0).trans ((s209831.other 0 (by decide)).trans ((s20982a.other 0 (by decide)).trans ((s209824.other 0 (by decide)).trans ((s209821.other 0 (by decide)).trans (s20981e.other 0 (by decide)))))))))))))))))))),
    ⟨s209834.issue,wi,wa,s209850.issue,wc,wrTail,bell⟩,finalTail,?_⟩
  exact allConfinement (sp := 0) o ((tr.allow postingHardware).allow hardwareOk)

end JobChannel.HTTPS.Agent.Low.NicSys
