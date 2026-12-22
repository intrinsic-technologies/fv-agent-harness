import Harness.Proofs.NicSysABI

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

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

def StoreAt (r : KernelRun) (k : Nat) (a : Word) {n : Nat} (v : BitVec n) :=
  Device.memory r.env (before r k) = some (memStore (M r k) a v)

def Args (r : KernelRun) (k : Nat) (proc buf len : Word) :=
  R r k 7 = proc ∧ R r k 6 = buf ∧ R r k 2 = len

def Can (r : KernelRun) (k : Nat) (slot : Fin 16) :=
  D r k (Roles.procAddr slot + 0x2c0) 32 ≠ 0

theorem scratchLoad {a : Word} (o : Ordinary r) (t : Trace r k l (StackPart sp))
    (lo : a.toNat+n/8 ≤ 0x1200000) : D r l a n = D r k a n := by
  exact t.load o a n (by omega) (by intro x hx e; unfold fields at hx; have := e.1; omega)

theorem stackOk : Allowed sp (StackPart sp) := fun _ => Or.inl
theorem emptyOk : Allowed sp noneAt := fun _ h => False.elim h

theorem Body.next (b : Body r k root sp ret) (o : Ordinary r) (t : Trace r k l P)
    (ok : Allowed sp P) (rsp : R r l 4 = sp-72) (bp : R r l 5 = sp-8) :
    Body r l root sp ret := ⟨rsp,bp,t.top o b.room ok b.top,b.room,b.low⟩

theorem Body.callback (b : Body r k root sp ret) (o : Ordinary r) (t : Trace r k l P)
    (ok : Allowed sp P) (rsp : R r l 4 = sp-80+8) (bp : R r l 5 = sp-8) :
    Body r l root sp ret := b.next o t ok (rsp.trans cbPtr) bp

theorem smallOff {a : Word} (lo : 0x1600000 ≤ a.toNat) (hi : a.toNat+16 ≤ 0x1630000)
    (n : Nat) (lim : n ≤ 12) :
    0x1600000 ≤ (a + BitVec.ofNat 64 n).toNat ∧ (a + BitVec.ofNat 64 n).toNat+4 ≤ 0x1630000 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem TxBody.next (b : TxBody r k root sp ret) (o : Ordinary r) (t : Trace r k l P)
    (ok : Allowed sp P) (rsp : R r l 4 = sp-24) (bp : R r l 5 = sp-8) :
    TxBody r l root sp ret := ⟨rsp,bp,t.top o b.room ok b.top,b.room,b.low⟩

theorem txPrologue (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2094b0)
    (c : Caller r k sp ret) (args : Args r k proc buf len) :
    Reached r (k+4) root 0x2094b6 ∧ TxBody r (k+4) root sp ret ∧
    Trace r k (k+4) (StackPart sp) ∧ Args r (k+4) proc buf len := by
  have stackMin := stackFloor_min
  obtain ⟨ptr,top,room,low⟩ := c
  have ⟨spLo,spHi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  have off16 : (sp-16).toNat = sp.toNat - 16 := room.off 16 (by decide)
  have off24 : (sp-24).toNat = sp.toNat - 24 := room.off 24 (by decide)
  obtain ⟨a,ta⟩ := op2094b0 o h (a := sp-8) (by rw [ptr])
    (env.cell h (by unfold DriverPC; decide) _ (by omega) (by omega))
  have b := op2094b1 o a.dest
  have pos : R r (k+2) 4 = sp-8 := (b.other 4 (by decide)).trans a.ptr
  obtain ⟨d,td⟩ := op2094b4 o b.dest (a := sp-16) (by rw [pos,BitVec.sub_sub]; rfl)
    (env.cell b.dest (by unfold DriverPC; decide) _ (by omega) (by omega))
  have pos' : R r (k+3) 4 = sp-16 := d.ptr
  obtain ⟨e,te⟩ := op2094b5 o d.dest (a := sp-24) (by rw [pos',BitVec.sub_sub]; rfl)
    (env.cell d.dest (by unfold DriverPC; decide) _ (by omega) (by omega))
  have tr : Trace r k (k+4) (StackPart sp) :=
    (((ta.afterStep b.trace).join td).join te).allow (by
      intro x hx; unfold octets at hx; unfold StackPart; omega)
  have regs (j : BitVec 5) (ne : j ≠ 4) : R r (k+4) j = R r (k+2) j :=
    (e.regs j ne).trans (d.regs j ne)
  have same (j : BitVec 5) (ne : j ≠ 4) (nb : j ≠ 5) : R r (k+4) j = R r k j :=
    (regs j ne).trans ((b.other j nb).trans (a.regs j ne))
  exact ⟨e.dest,⟨e.ptr,(regs 5 (by decide)).trans (b.val.trans a.ptr),
    tr.top o room stackOk top,room,low⟩,tr,(same 7 (by decide) (by decide)).trans args.1,
    (same 6 (by decide) (by decide)).trans args.2.1,(same 2 (by decide) (by decide)).trans args.2.2⟩

theorem rxPrologue (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2096f1) (c : Caller r k sp ret) (args : Args r k proc buf len) :
    Reached r (k+8) root 0x209702 ∧ Body r (k+8) root sp ret ∧
    Trace r k (k+8) (StackPart sp) ∧ Args r (k+8) proc buf len := by
  have stackMin := stackFloor_min
  obtain ⟨ptr,top,room,low⟩ := c
  have ⟨spLo,spHi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  have off16 : (sp-16).toNat = sp.toNat - 16 := room.off 16 (by decide)
  have off24 : (sp-24).toNat = sp.toNat - 24 := room.off 24 (by decide)
  have off32 : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  have off40 : (sp-40).toNat = sp.toNat - 40 := room.off 40 (by decide)
  have off48 : (sp-48).toNat = sp.toNat - 48 := room.off 48 (by decide)
  obtain ⟨s2096f1,g2096f1⟩ := op2096f1 o h (a := (sp-8)) (by rw [ptr]) (env.cell h (by unfold DriverPC; decide) (sp-8) (by omega) (by omega))
  have ptr2096f1 : R r (k+1) 4 = (sp-8) := s2096f1.ptr
  have pres2096f1 : ∀ z, z ≠ 4 → R r (k+1) z = R r k z := s2096f1.regs
  have s2096f2 := op2096f2 o s2096f1.dest
  obtain ⟨s2096f5,g2096f5⟩ := op2096f5 o s2096f2.dest (a := (sp-16)) (by rw [s2096f2.other 4 (by decide), ptr2096f1]; rw [BitVec.sub_sub]; rfl) (env.cell s2096f2.dest (by unfold DriverPC; decide) (sp-16) (by omega) (by omega))
  have ptr2096f5 : R r (k+3) 4 = (sp-16) := s2096f5.ptr
  have pres2096f5 : ∀ z, z ≠ 4 → R r (k+3) z = R r (k+2) z := s2096f5.regs
  obtain ⟨s2096f7,g2096f7⟩ := op2096f7 o s2096f5.dest (a := (sp-24)) (by rw [ptr2096f5]; rw [BitVec.sub_sub]; rfl) (env.cell s2096f5.dest (by unfold DriverPC; decide) (sp-24) (by omega) (by omega))
  have ptr2096f7 : R r (k+4) 4 = (sp-24) := s2096f7.ptr
  have pres2096f7 : ∀ z, z ≠ 4 → R r (k+4) z = R r (k+3) z := s2096f7.regs
  obtain ⟨s2096f9,g2096f9⟩ := op2096f9 o s2096f7.dest (a := (sp-32)) (by rw [ptr2096f7]; rw [BitVec.sub_sub]; rfl) (env.cell s2096f7.dest (by unfold DriverPC; decide) (sp-32) (by omega) (by omega))
  have ptr2096f9 : R r (k+5) 4 = (sp-32) := s2096f9.ptr
  have pres2096f9 : ∀ z, z ≠ 4 → R r (k+5) z = R r (k+4) z := s2096f9.regs
  obtain ⟨s2096fb,g2096fb⟩ := op2096fb o s2096f9.dest (a := (sp-40)) (by rw [ptr2096f9]; rw [BitVec.sub_sub]; rfl) (env.cell s2096f9.dest (by unfold DriverPC; decide) (sp-40) (by omega) (by omega))
  have ptr2096fb : R r (k+6) 4 = (sp-40) := s2096fb.ptr
  have pres2096fb : ∀ z, z ≠ 4 → R r (k+6) z = R r (k+5) z := s2096fb.regs
  obtain ⟨s2096fd,g2096fd⟩ := op2096fd o s2096fb.dest (a := (sp-48)) (by rw [ptr2096fb]; rw [BitVec.sub_sub]; rfl) (env.cell s2096fb.dest (by unfold DriverPC; decide) (sp-48) (by omega) (by omega))
  have ptr2096fd : R r (k+7) 4 = (sp-48) := s2096fd.ptr
  have pres2096fd : ∀ z, z ≠ 4 → R r (k+7) z = R r (k+6) z := s2096fd.regs
  have s2096fe := op2096fe o s2096fd.dest
  have rsp : R r (k+8) 4 = sp-72 := by
    rw [s2096fe.val]
    rw [ptr2096fd,BitVec.sub_sub]; rfl
  have rbp : R r (k+8) 5 = sp-8 := by
    rw [s2096fe.other 5 (by decide), pres2096fd 5 (by decide), pres2096fb 5 (by decide), pres2096f9 5 (by decide), pres2096f7 5 (by decide), pres2096f5 5 (by decide), s2096f2.val]
    rw [ptr2096f1]
  have walk : Trace r k (k+8) (StackPart sp) := ((((((((g2096f1.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega)).trans s2096f2.trace.free).trans (g2096f5.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega))).trans (g2096f7.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega))).trans (g2096f9.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega))).trans (g2096fb.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega))).trans (g2096fd.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega))).trans s2096fe.trace.free)
  exact ⟨s2096fe.dest,⟨rsp,rbp,walk.top o room stackOk top,room,low⟩,walk,
    ((s2096fe.other 7 (by decide)).trans ((pres2096fd 7 (by decide)).trans ((pres2096fb 7 (by decide)).trans ((pres2096f9 7 (by decide)).trans ((pres2096f7 7 (by decide)).trans ((pres2096f5 7 (by decide)).trans ((s2096f2.other 7 (by decide)).trans ((pres2096f1 7 (by decide)).trans ((args.1)))))))))),((s2096fe.other 6 (by decide)).trans ((pres2096fd 6 (by decide)).trans ((pres2096fb 6 (by decide)).trans ((pres2096f9 6 (by decide)).trans ((pres2096f7 6 (by decide)).trans ((pres2096f5 6 (by decide)).trans ((s2096f2.other 6 (by decide)).trans ((pres2096f1 6 (by decide)).trans ((args.2.1)))))))))),((s2096fe.other 2 (by decide)).trans ((pres2096fd 2 (by decide)).trans ((pres2096fb 2 (by decide)).trans ((pres2096f9 2 (by decide)).trans ((pres2096f7 2 (by decide)).trans ((pres2096f5 2 (by decide)).trans ((s2096f2.other 2 (by decide)).trans ((pres2096f1 2 (by decide)).trans ((args.2.2))))))))))⟩

theorem finishTx (o : Ordinary r) (env : Runtime r root) (b : TxBody r k root sp ret)
    (h : Reached r l root 0x2095b8) (t : Trace r k l P) (ok : Allowed sp P)
    (rsp : R r l 4 = sp-24) (bp : R r l 5 = sp-8) (val : R r l 0 = ans) :
    Returned r k (l+4) root sp ret ans P := by
  have last := exitTx o env h (b.next o t ok rsp bp)
  exact ⟨last.dest,t.afterStep last.trace,last.stack,last.val.trans val⟩

theorem finishRx (o : Ordinary r) (env : Runtime r root) (b : Body r k root sp ret)
    (h : Reached r l root 0x20988f) (t : Trace r k l P) (ok : Allowed sp P)
    (rsp : R r l 4 = sp-72) (bp : R r l 5 = sp-8) (val : R r l 0 = ans) :
    Returned r k (l+8) root sp ret ans P := by
  have last := exitRx o env h (b.next o t ok rsp bp)
  exact ⟨last.dest,t.afterStep last.trace,last.stack,last.val.trans val⟩

end JobChannel.HTTPS.Agent.Low.NicSys
