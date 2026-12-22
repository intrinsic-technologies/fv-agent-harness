import Harness.Proofs.NicSysOps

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

variable {id len buf proc : Word}

abbrev deny : Word := 0xffffffffffffffff
abbrev ioErr : Word := 0xfffffffffffffffb
abbrev again : Word := 0xfffffffffffffff5
abbrev invalid : Word := 0xffffffffffffffea
abbrev fault : Word := 0xfffffffffffffff2
abbrev accessErr : Word := 0xfffffffffffffff3
abbrev noSpace : Word := 0xffffffffffffffe4

structure Saved (r : KernelRun) (k l : Nat) : Prop where
  bx : R r l 3 = R r k 3
  bp : R r l 5 = R r k 5
  r12 : R r l 12 = R r k 12
  r13 : R r l 13 = R r k 13
  r14 : R r l 14 = R r k 14
  r15 : R r l 15 = R r k 15

structure AbiReturn (r : KernelRun) (k l : Nat) (root sp ret ans : Word) (P : Word → Prop) : Prop
    extends Returned r k l root sp ret ans P where
  saved : Saved r k l

def CopyMask (sp : Word) (toUser ok : Bool) (frame len x : Word) :=
  StackPart sp x ∨ (ok = true ∧ (if toUser then UserByte x else fields frame len.toNat x))

structure CopyDmaCb (r : KernelRun) (root : Word) where
  transfer : Bool → Nat → Nat → Word → Word → Word → Word → Bool → Prop
  run : ∀ {k sp ret proc buf frame len} (toUser : Bool),
    Reached r k root (if toUser then 0x205b90 else 0x205970) → Caller r k sp ret →
    R r k 7 = proc → R r k 6 = (if toUser then buf else frame) →
    R r k 2 = (if toUser then frame else buf) → R r k 1 = len →
    Dma frame → frame.toNat + len.toNat ≤ 0x1630000 →
    ∃ l ok, AbiReturn r k l root sp ret (if ok then 0 else fault) (CopyMask sp toUser ok frame len) ∧
      transfer toUser k l proc buf frame len ok

def PacketAt (r : KernelRun) (k : Nat) (frame len : Word) (f : ByteArray) :=
  len.toNat = f.size ∧ ∀ i, i < f.size → (M r k)[frame + BitVec.ofNat 64 i]? = some (PacketFilter.byteAt f i)

def FilterMask (sp x : Word) := octets (sp-8) x ∨ octets (sp-8-8) x

structure EthFilterCb (r : KernelRun) (root : Word) (cfg : FilterConfig) : Prop where
  run : ∀ {k sp ret frame len}, Reached r k root 0x206520 → Caller r k sp ret →
    R r k 7 = 0x62a9c0 → R r k 6 = frame → R r k 2 = len →
    Dma frame → frame.toNat + len.toNat ≤ 0x1630000 → 54 ≤ len.toNat → len.toNat ≤ 1514 →
    ∃ l f, PacketAt r k frame len f ∧
      AbiReturn r k l root sp ret (boolWord (allowedEgressFrame cfg f)) (FilterMask sp)

structure EthIngressCb (r : KernelRun) (root : Word) (cfg : FilterConfig) : Prop where
  run : ∀ {k sp ret frame len}, Reached r k root 0x207560 → Caller r k sp ret →
    R r k 7 = 0x62a9c0 → R r k 6 = frame → R r k 2 = len →
    Dma frame → frame.toNat + len.toNat ≤ 0x1630000 →
    ∃ l f, PacketAt r k frame len f ∧
      AbiReturn r k l root sp ret (boolWord (allowedIngressFrame cfg f)) noneAt

def Charge (r : KernelRun) (k l : Nat) (len : Word) (paid : Bool) :=
  (D r l 0x62a988 64).toNat = (D r k 0x62a988 64).toNat + (if paid then 1 else 0) ∧
  (D r l 0x62a990 64).toNat = (D r k 0x62a990 64).toNat + (if paid then len.toNat else 0)

def ChargeMask (sp : Word) (paid : Bool) (x : Word) :=
  octets (sp-8) x ∨ (paid = true ∧ (octets 0x62a988 x ∨ octets 0x62a990 x))

structure TxBudgetCb (r : KernelRun) (root : Word) : Prop where
  run : ∀ {k sp ret len}, Reached r k root 0x2077e0 → Caller r k sp ret → R r k 7 = len →
    ∃ l paid, AbiReturn r k l root sp ret (boolWord paid) (ChargeMask sp paid) ∧ Charge r k l len paid

structure CompleteTxCb (r : KernelRun) (root : Word) : Prop where
  run : ∀ {k sp ret len}, Reached r k root 0x2095e0 → Caller r k sp ret →
    R r k 7 = len → 54 ≤ len.toNat → len.toNat ≤ 1514 →
    ∃ l, Returned r k l root sp ret (R r l 0)
      (fun x => StackPart sp x ∨ Driver x ∨ Dma x ∨ Mmio x) ∧ (R r l 0 = len ∨ R r l 0 = ioErr)

def Allowed (sp : Word) (P : Word → Prop) := ∀ x, P x → All sp x

theorem Trace.top (h : Trace r k l P) (o : Ordinary r) (room : Room sp)
    (ok : Allowed sp P) (retVal : D r k sp 64 = ret) : D r l sp 64 = ret := by
  have stackMin := stackFloor_min
  refine (h.load o sp 64 room.2 ?_).trans retVal
  intro x hx hp
  have := ok x hp
  have ⟨_,_⟩ := room
  unfold fields at hx
  unfold All StackPart Driver Budget Dma Mmio UserByte at this
  omega

def Outside (x : Word) := Driver x ∨ Dma x ∨ Mmio x ∨ Budget x ∨ UserByte x
def ScratchBelow (sp x : Word) := StackPart (sp-72) x ∨ Outside x
theorem localKept (o : Ordinary r) (room : Room sp) (tr : Trace r k l (ScratchBelow sp))
    (a : Word) (n : Nat) (lo : (sp-72).toNat ≤ a.toNat) (hi : a.toNat+n/8 ≤ sp.toNat) :
    D r l a n = D r k a n := by
  have stackMin := stackFloor_min
  have ⟨_,_⟩ := room
  have off : (sp-72).toNat = sp.toNat - 72 := room.off 72 (by decide)
  refine tr.load o _ _ (by omega) ?_
  intro x hx; unfold fields at hx
  unfold ScratchBelow Outside StackPart Driver Dma Mmio Budget UserByte
  omega

theorem cbPtr : sp-80+8 = sp-72 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl

theorem cbRoom (deep : stackFloor + 0x100 ≤ sp.toNat) (room : Room sp) : Room (sp-80) := by
  have stackMin := stackFloor_min
  have off : (sp-80).toNat = sp.toNat - 80 := room.off 80 (by decide)
  have := room.2
  exact ⟨by omega,by omega⟩

theorem canAddr (slot : Fin 16) :
    0x20d210 ≤ (Roles.procAddr slot+0x2c0).toNat ∧ (Roles.procAddr slot+0x2c0).toNat + 4 ≤ 0x210b10 := by
  have p := Dispatch.procAddr_val slot
  have := slot.isLt
  have e : (Roles.procAddr slot+0x2c0).toNat = (Roles.procAddr slot).toNat + 0x2c0 :=
    small_add (a := Roles.procAddr slot) (i := 0x2c0) (by omega)
  omega

structure Body (r : KernelRun) (k : Nat) (root sp ret : Word) : Prop where
  ptr : R r k 4 = sp-72
  bp : R r k 5 = sp-8
  top : D r k sp 64 = ret
  room : Room sp
  low : ret.toNat < 2^32

structure TxBody (r : KernelRun) (k : Nat) (root sp ret : Word) : Prop where
  ptr : R r k 4 = sp-24
  bp : R r k 5 = sp-8
  top : D r k sp 64 = ret
  room : Room sp
  low : ret.toNat < 2^32

theorem exitTx (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2095b8)
    (b : TxBody r k root sp ret) :
    Returned r k (k+4) root sp ret (R r k 0) noneAt := by
  obtain ⟨stk,_,top,room,low⟩ := b
  have ⟨spLo,spHi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  have off16 : (sp-16).toNat = sp.toNat - 16 := room.off 16 (by decide)
  have a := op2095b8 o h
  have p16 : R r (k+1) 4 = sp-16 := by
    rw [a.val,stk,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨b,tb⟩ := op2095bc o a.dest p16
    (show Contains (M r (k+1)) (sp-16) (D r (k+1) (sp-16) 64) from
      ⟨env.cell a.dest (by unfold DriverPC; decide) _ (by omega) (by omega),rfl⟩)
  have p8 : R r (k+2) 4 = sp-8 := by
    exact b.ptr.trans (by rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
  obtain ⟨c,tc⟩ := op2095bd o b.dest p8
    (show Contains (M r (k+2)) (sp-8) (D r (k+2) (sp-8) 64) from
      ⟨env.cell b.dest (by unfold DriverPC; decide) _ (by omega) (by omega),rfl⟩)
  have pos : R r (k+3) 4 = sp := c.ptr.trans (BitVec.sub_add_cancel _ _)
  have pre := (a.trace.trans tb).trans tc
  have d := op2095be o c.dest pos
    ⟨env.cell c.dest (by unfold DriverPC; decide) _ (by omega) spHi,
      (noLoad pre o sp 64 room.2).trans top⟩ low
  exact ⟨d.dest,pre.trans d.trace,d.val,(d.other 0 (by decide)).trans
    ((c.regs 0 (by decide) (by decide)).trans
      ((b.regs 0 (by decide) (by decide)).trans (a.other 0 (by decide))))⟩

theorem tailCall (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2095a0)
    (b : TxBody r k root sp ret) :
    Reached r (k+4) root 0x2095e0 ∧ Caller r (k+4) sp ret ∧ Trace r k (k+4) noneAt ∧
    R r (k+4) 7 = R r k 7 := by
  obtain ⟨stk,_,top,room,low⟩ := b
  have ⟨spLo,spHi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  have off16 : (sp-16).toNat = sp.toNat - 16 := room.off 16 (by decide)
  have a := op2095a0 o h
  have p16 : R r (k+1) 4 = sp-16 := by
    rw [a.val,stk,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨b,tb⟩ := op2095a4 o a.dest p16
    (show Contains (M r (k+1)) (sp-16) (D r (k+1) (sp-16) 64) from
      ⟨env.cell a.dest (by unfold DriverPC; decide) _ (by omega) (by omega),rfl⟩)
  have p8 : R r (k+2) 4 = sp-8 := by
    exact b.ptr.trans (by rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
  obtain ⟨c,tc⟩ := op2095a5 o b.dest p8
    (show Contains (M r (k+2)) (sp-8) (D r (k+2) (sp-8) 64) from
      ⟨env.cell b.dest (by unfold DriverPC; decide) _ (by omega) (by omega),rfl⟩)
  have pos : R r (k+3) 4 = sp := c.ptr.trans (BitVec.sub_add_cancel _ _)
  have pre := (a.trace.trans tb).trans tc
  have d := op2095a6 o c.dest
  have tr := pre.trans d.trace
  exact ⟨d.dest,⟨(d.regs 4).trans pos,(noLoad tr o sp 64 room.2).trans top,room,low⟩,tr,
    (d.regs 7).trans ((c.regs 7 (by decide) (by decide)).trans
      ((b.regs 7 (by decide) (by decide)).trans (a.other 7 (by decide))))⟩

theorem exitRx (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x20988f) (b : Body r k root sp ret) :
    Returned r k (k+8) root sp ret (R r k 0) noneAt := by
  obtain ⟨stk,_,top,room,low⟩ := b
  have ⟨spLo,spHi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  have off16 : (sp-16).toNat = sp.toNat - 16 := room.off 16 (by decide)
  have off24 : (sp-24).toNat = sp.toNat - 24 := room.off 24 (by decide)
  have off32 : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  have off40 : (sp-40).toNat = sp.toNat - 40 := room.off 40 (by decide)
  have off48 : (sp-48).toNat = sp.toNat - 48 := room.off 48 (by decide)
  have s20988f := op20988f o h
  have p48 : R r (k+1) 4 = sp-48 := by
    rw [s20988f.val]
    rw [stk]; rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨s209893,g209893⟩ := op209893 o s20988f.dest ((p48)) (show Contains (M r (k+1)) (sp-48) (D r (k+1) (sp-48) 64) from ⟨env.cell s20988f.dest (by unfold DriverPC; decide) (sp-48) (by omega) (by omega),rfl⟩)
  have ptr209893 : R r (k+2) 4 = (sp-48) + 8 := s209893.ptr
  have pop3 : R r (k+2) 3 = D r (k+1) (sp-48) 64 := s209893.val
  have pres209893 : ∀ z, z ≠ 3 → z ≠ 4 → R r (k+2) z = R r (k+1) z := s209893.regs
  have p40 : R r (k+2) 4 = (sp-40) := by
    rw [ptr209893]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨s209894,g209894⟩ := op209894 o s209893.dest ((p40)) (show Contains (M r (k+2)) (sp-40) (D r (k+2) (sp-40) 64) from ⟨env.cell s209893.dest (by unfold DriverPC; decide) (sp-40) (by omega) (by omega),rfl⟩)
  have ptr209894 : R r (k+3) 4 = (sp-40) + 8 := s209894.ptr
  have pop12 : R r (k+3) 12 = D r (k+2) (sp-40) 64 := s209894.val
  have pres209894 : ∀ z, z ≠ 12 → z ≠ 4 → R r (k+3) z = R r (k+2) z := s209894.regs
  have p32 : R r (k+3) 4 = (sp-32) := by
    rw [ptr209894]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨s209896,g209896⟩ := op209896 o s209894.dest ((p32)) (show Contains (M r (k+3)) (sp-32) (D r (k+3) (sp-32) 64) from ⟨env.cell s209894.dest (by unfold DriverPC; decide) (sp-32) (by omega) (by omega),rfl⟩)
  have ptr209896 : R r (k+4) 4 = (sp-32) + 8 := s209896.ptr
  have pop13 : R r (k+4) 13 = D r (k+3) (sp-32) 64 := s209896.val
  have pres209896 : ∀ z, z ≠ 13 → z ≠ 4 → R r (k+4) z = R r (k+3) z := s209896.regs
  have p24 : R r (k+4) 4 = (sp-24) := by
    rw [ptr209896]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨s209898,g209898⟩ := op209898 o s209896.dest ((p24)) (show Contains (M r (k+4)) (sp-24) (D r (k+4) (sp-24) 64) from ⟨env.cell s209896.dest (by unfold DriverPC; decide) (sp-24) (by omega) (by omega),rfl⟩)
  have ptr209898 : R r (k+5) 4 = (sp-24) + 8 := s209898.ptr
  have pop14 : R r (k+5) 14 = D r (k+4) (sp-24) 64 := s209898.val
  have pres209898 : ∀ z, z ≠ 14 → z ≠ 4 → R r (k+5) z = R r (k+4) z := s209898.regs
  have p16 : R r (k+5) 4 = (sp-16) := by
    rw [ptr209898]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨s20989a,g20989a⟩ := op20989a o s209898.dest ((p16)) (show Contains (M r (k+5)) (sp-16) (D r (k+5) (sp-16) 64) from ⟨env.cell s209898.dest (by unfold DriverPC; decide) (sp-16) (by omega) (by omega),rfl⟩)
  have ptr20989a : R r (k+6) 4 = (sp-16) + 8 := s20989a.ptr
  have pop15 : R r (k+6) 15 = D r (k+5) (sp-16) 64 := s20989a.val
  have pres20989a : ∀ z, z ≠ 15 → z ≠ 4 → R r (k+6) z = R r (k+5) z := s20989a.regs
  have p8 : R r (k+6) 4 = (sp-8) := by
    rw [ptr20989a]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨s20989c,g20989c⟩ := op20989c o s20989a.dest ((p8)) (show Contains (M r (k+6)) (sp-8) (D r (k+6) (sp-8) 64) from ⟨env.cell s20989a.dest (by unfold DriverPC; decide) (sp-8) (by omega) (by omega),rfl⟩)
  have ptr20989c : R r (k+7) 4 = (sp-8) + 8 := s20989c.ptr
  have pop5 : R r (k+7) 5 = D r (k+6) (sp-8) 64 := s20989c.val
  have pres20989c : ∀ z, z ≠ 5 → z ≠ 4 → R r (k+7) z = R r (k+6) z := s20989c.regs
  have p0 : R r (k+7) 4 = sp := by
    rw [ptr20989c]
    exact BitVec.sub_add_cancel _ _
  have prev : Trace r k (k+7) (noneAt) := ((((((s20988f.trace.trans g209893).trans g209894).trans g209896).trans g209898).trans g20989a).trans g20989c)
  have s20989d := op20989d o s20989c.dest ((p0)) (show Contains (M r (k+7)) sp (ret) from ⟨env.cell s20989c.dest (by unfold DriverPC; decide) sp (by omega) (by omega),(noLoad prev o _ _ spHi).trans top⟩) low
  exact ⟨s20989d.dest,(prev.trans s20989d.trace),((s20989d.val)),by rw [s20989d.other 0 (by decide), pres20989c 0 (by decide) (by decide), pres20989a 0 (by decide) (by decide), pres209898 0 (by decide) (by decide), pres209896 0 (by decide) (by decide), pres209894 0 (by decide) (by decide), pres209893 0 (by decide) (by decide), s20988f.other 0 (by decide)]⟩

end JobChannel.HTTPS.Agent.Low.NicSys
