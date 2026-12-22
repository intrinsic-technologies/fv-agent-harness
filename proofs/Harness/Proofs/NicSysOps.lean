import Harness.Proofs.NicSysReady
import Harness.Proofs.NicSysRxOps
import Harness.Proofs.NicSysTxOps
import Harness.Proofs.NicSysPostOps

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

def spaceAnswer (r : KernelRun) (k : Nat) : Word := boolWord (decide (D r k online 32 ≠ 0))

theorem nic_tx_space_full (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209490)
    (c : Caller r k sp ret) : ReadyReturn r k (k+7) root sp ret (spaceAnswer r k) := by
  have stackMin := stackFloor_min
  obtain ⟨ptr,top,room,low⟩ := c
  have ⟨lo,hi⟩ := room
  have off8 : (sp-8).toNat = sp.toNat - 8 := room.off 8 (by decide)
  obtain ⟨a,ta⟩ := op209490 o h (a := sp-8) (by rw [ptr])
    (env.cell h (by unfold DriverPC; decide) _ (by omega) (by omega))
  have b := op209491 o a.dest
  have c := op209494 o b.dest
  have pre : Trace r k (k+1) (StackPart sp) :=
    ta.allow (by intro x hx; unfold octets at hx; unfold StackPart; omega)
  have onlineVal := (pre.afterStep (b.trace.trans c.trace)).load o online 32 (by decide)
    (by intro x hx hs; have := hs.1; simp [fields,online] at hx; omega)
  obtain ⟨d,fd⟩ := op209496 o c.dest (a := online) rfl
    (env.live c.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) onlineVal
  have e := op20949d o d.dest
  have ans : R r (k+5) 0 = spaceAnswer r k := by
    rw [e.val,d.regs,c.val,cc,fd,cmpNE,setWord]; rfl
  have saved := ((b.trace.trans c.trace).trans d.trace).trans e.trace
  have pos : R r (k+5) 4 = sp-8 := by
    rw [e.other 4 (by decide),d.regs,c.other 4 (by decide),b.other 4 (by decide)]
    exact a.ptr
  obtain ⟨f,tf⟩ := op2094a0 o e.dest pos (w := R r k 5)
    ⟨env.cell e.dest (by unfold DriverPC; decide) _ (by omega) (by omega),
      (noLoad saved o (sp-8) 64 (by omega)).trans a.top⟩
  have tr := (pre.afterStep saved).afterStep tf
  have g := op2094a1 o f.dest (f.ptr.trans (BitVec.sub_add_cancel sp 8))
    ⟨env.cell f.dest (by unfold DriverPC; decide) _ (by omega) hi,tr.caller o room top⟩ low
  have full := tr.afterStep g.trace
  have body := ((b.still.trans c.still).trans (d.still.trans e.still)).trans (f.still.trans g.still)
  refine ⟨⟨g.dest,full,g.val,(g.other 0 (by decide)).trans
    ((f.regs 0 (by decide) (by decide)).trans ans)⟩,
    (Flow.push a (by omega)).trans (.plain body),?_⟩
  intro x x0 _ x4
  rw [g.other x x4]
  by_cases bp : x = 5
  · subst x; exact f.val
  have bpPop : R r (k+6) x = R r (k+5) x := f.regs x bp x4
  have bpPush : R r (k+1) x = R r k x := a.regs x x4
  rw [bpPop,e.other x x0,d.regs,c.other x x0,b.other x bp,bpPush]

theorem nic_tx_space (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209490)
    (c : Caller r k sp ret) :
    Returned r k (k+7) root sp ret (spaceAnswer r k) (StackPart sp) ∧
      Quiet r k (k+7) ∧ Confinement r k (k+7) ∧ R r (k+7) 5 = R r k 5 := by
  have out := nic_tx_space_full o env h c
  exact ⟨out.toReturned,out.flow.quiet,allConfinement o (out.trace.allow fun _ => Or.inl),
    out.keep 5 (by decide) (by decide) (by decide)⟩

end JobChannel.HTTPS.Agent.Low.NicSys
