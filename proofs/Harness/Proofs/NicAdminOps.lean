import Harness.Proofs.NicAdminSteps
import Harness.Proofs.NicDoneOps

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicAdmin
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
open NicSys

open NicDone (nanos subBoot scaleClock arch_rdtsc op206d60 op206d61 op206d64 op206d92 op206d93)

def AdminPC (p : Word) :=
  (0x209d70 ≤ p.toNat ∧ p.toNat < 0x209f27) ∨
  (0x206d60 ≤ p.toNat ∧ p.toNat < 0x206d94) ∨ (0x2074f0 ≤ p.toNat ∧ p.toNat < 0x2074fa)

def Region (a : Word) (n : Nat) :=
  (stackFloor ≤ a.toNat ∧ a.toNat+n ≤ 0x1630000) ∨
  (0x62a9d8 ≤ a.toNat ∧ a.toNat+n ≤ 0x62a9ec) ∨
  (a = 0x629968 ∧ n = 8) ∨ (a = 0x20d200 ∧ n = 8)

structure Env (r : KernelRun) (root : Word) : Prop where
  live : ∀ {k p}, Reached r k root p → AdminPC p → ∀ a n, Region a n → Backed (M r k) a n
  mhz : ∀ {k}, Reached r k root 0x206d69 → D r k 0x20d200 64 ≠ 0
  vmx : ∀ {k}, Reached r k root 0x2074f0 → (stage r k).VMX_Operation_Mode = .Outside_VMX_Operation
  doorbell : ∀ {k}, Reached r k root 0x209e14 → BarMap r k 0xa800002c

theorem Env.wr (env : Env r root) (h : Reached r k root p)
    (pc : AdminPC p) (a : Word) (n : Nat) (pool : Region a n) : Writable (M r k) a n := by
  have stackMax := stackFloor_max
  have rd := env.live h pc a n pool
  refine ⟨rd,?_⟩
  intro i hi ht
  have lo : 0x1a00000 ≤ (a + BitVec.ofNat 64 i).toNat := ht.1
  rw [rd.addr hi] at lo
  rcases pool with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  · omega
  · change 0x1a00000 ≤ 0x629968 + i at lo; omega
  · change 0x1a00000 ≤ 0x20d200 + i at lo; omega

theorem Env.cell (env : Env r root) (h : Reached r k root p)
    (pc : AdminPC p) (a : Word) (lo : stackFloor ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1600000) :
    Cell (M r k) a := ⟨Nat.le_trans stackFloor_min lo,hi,(env.live h pc a 8 (.inl ⟨lo,by omega⟩)).live⟩

theorem subNat (sp : Word) (n : Nat) (lo : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem clockReads (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x206d69) :
    Reached r (k+9) root 0x206d92 ∧ Trace r k (k+9) noneAt ∧
    R r (k+9) 0 = nanos (R r k 0) (D r k 0x629968 64) (D r k 0x20d200 64) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → R r (k+9) j = R r k j := by
  have rd := env.live h (by unfold AdminPC; decide) 0x629968 8 (by unfold Region; decide)
  have u := subBoot o h 0x422bf8 code206d69.slice rfl rd
  exact scaleClock o h rd (env.live u.dest (by unfold AdminPC; decide) _ _ (by unfold Region; decide)) (env.mhz h)

def clockValue (r : KernelRun) (k : Nat) :=
  nanos (before r (k+3)).tsc (D r k 0x629968 64) (D r k 0x20d200 64)

theorem pushPtr (h : Pushed r k root p a w) : R r (k+1) 4 = a := h.ptr
theorem pushRegs (h : Pushed r k root p a w) (j : BitVec 5) (ne : j ≠ 4) :
    R r (k+1) j = R r k j := h.regs j ne
theorem popRegs {d : BitVec 5} (h : Popped r k root p a d w) (j : BitVec 5) (nd : j ≠ d) (ne : j ≠ 4) :
    R r (k+1) j = R r k j := h.regs j nd ne
theorem popVal {d : BitVec 5} (h : Popped r k root p a d w) : R r (k+1) d = w := h.val
theorem popPtr {d : BitVec 5} (h : Popped r k root p a d w) : R r (k+1) 4 = a+8 := h.ptr

theorem clock_now_ns (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x206d60)
    (ptr : R r k 4 = sp) (top : D r k sp 64 = ret) (lo : stackFloor + 0x10 ≤ sp.toNat)
    (hi : sp.toNat + 8 ≤ 0x1600000) (low : ret.toNat < 2^32) :
    AbiReturn r k (k+18) root sp ret (clockValue r k) (StackPart sp) := by
  have stackMin := stackFloor_min
  have off8 : (sp-8).toNat = sp.toNat-8 := subNat sp 8 (by omega)
  have off16 : (sp-16).toNat = sp.toNat-16 := subNat sp 16 (by omega)
  obtain ⟨a,ta⟩ := op206d60 o h (a := sp-8) (by rw [ptr])
    (env.cell h (by unfold AdminPC; decide) _ (by omega) (by omega))
  have b := op206d61 o a.dest
  have eq : R r (k+2) 4 - 8 = sp-16 := by
    rw [b.other 4 (by decide),pushPtr a,BitVec.sub_sub]
    rfl
  obtain ⟨c,tc⟩ := op206d64 o b.dest eq (env.cell b.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  obtain ⟨d,td,rsp,ticks,res⟩ := arch_rdtsc o c.dest (env.vmx c.dest) c.ptr
    ⟨env.cell c.dest (by unfold AdminPC; decide) _ (by omega) (by omega),c.top⟩ (by decide)
  obtain ⟨e,te,ans,regs⟩ := clockReads o env d
  have pre : Trace r k (k+7) (StackPart sp) := by
    apply (((ta.afterStep b.trace).join tc).afterStep td).allow
    unfold StackPart octets
    omega
  have all := pre.afterStep te
  have bp : D r (k+16) (sp-8) 64 = R r k 5 := by
    have trail := ((b.trace.beforeStep tc).afterStep td).afterStep te
    exact (trail.load o _ _ (by omega) (by unfold fields octets; omega)).trans a.top
  have ps : R r (k+16) 4 = sp-8 := by
    rw [regs 4 (by decide) (by decide) (by decide) (by decide),rsp,←eq,BitVec.sub_add_cancel,
      b.other 4 (by decide),pushPtr a]
  obtain ⟨f,tf⟩ := op206d92 o e ps
    ⟨env.cell e (by unfold AdminPC; decide) _ (by omega) (by omega),bp⟩
  have endTrace := all.afterStep tf
  have g := op206d93 o f.dest (f.ptr.trans (BitVec.sub_add_cancel sp 8))
    ⟨env.cell f.dest (by unfold AdminPC; decide) _ (by omega) hi,
      (endTrace.load o _ _ hi (by unfold fields StackPart; omega)).trans top⟩ low
  have other (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j4 : j ≠ 4)
      (j5 : j ≠ 5) (j6 : j ≠ 6) : R r (k+18) j = R r k j := by
    rw [g.other j j4,popRegs f j j5 j4,regs j j0 j1 j2 j6,res j j0 j2 j4,pushRegs c j j4,
      b.other j j5,pushRegs a j j4]
  have val : R r (k+18) 0 = clockValue r k := by
    unfold clockValue
    rw [g.other 0 (by decide),popRegs f 0 (by decide) (by decide),ans,ticks,
      pre.load o 0x629968 64 (by decide) (by unfold fields StackPart; change ∀ x : Word, 0x629968 ≤ x.toNat ∧ x.toNat < 0x629968+8 → _; omega),
      pre.load o 0x20d200 64 (by decide) (by unfold fields StackPart; change ∀ x : Word, 0x20d200 ≤ x.toNat ∧ x.toNat < 0x20d200+8 → _; omega)]
  refine ⟨⟨g.dest,endTrace.afterStep g.trace,g.val,val⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply other <;> decide
  · exact (g.other 5 (by decide)).trans f.val
  all_goals apply other <;> decide

end JobChannel.HTTPS.Agent.Low.NicAdmin
