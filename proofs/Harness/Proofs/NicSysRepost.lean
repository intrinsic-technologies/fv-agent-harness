import Harness.Proofs.NicSysPostProcedure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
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

variable {e : Completion}

def Reposted (r : KernelRun) (k : Nat) (e : Completion) :=
  DescriptorPosted r k e.index

theorem post_rx (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x20981e)
    (z : RxRegs r k root sp ret e) (value : R r k 0 = ans) :
    Returned r k (k+27) root sp ret ans Hardware ∧ Reposted r k e ∧
    D r (k+27) rxHead 16 = D r k rxHead 16 ∧ D r (k+27) rxTail 16 = bump (D r k rxTail 16) := by
  obtain ⟨p,t,ptr,bp,ans0,posted,tail,_⟩ := post_rx_procedure o env h e.index z.idx z.cq
  have out := finishRx o env z.body p (t.allow postingHardware) hardwareOk
    (ptr.trans z.body.ptr) (bp.trans z.body.bp) (ans0.trans value)
  have body := z.body.next o (t.allow postingHardware) hardwareOk
    (ptr.trans z.body.ptr) (bp.trans z.body.bp)
  have exit := exitRx o env p body
  refine ⟨out,posted,?_,(noLoad exit.trace o rxTail 16 (by decide)).trans tail⟩
  apply (t.afterStep exit.trace).load o _ _ (by decide)
  intro x hx hpost
  simp [fields,rxHead] at hx
  simp [Posting,Dma,fields,rxTail] at hpost
  omega

def Advanced (r : KernelRun) (k j : Nat) :=
  let next := bump (D r k rxHead 16)
  StoreAt r k rxHead next ∧ D r j rxHead 16 = next ∧ j = k+1 ∧ Trace r k j Driver

theorem rxAdvance (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209817)
    (z : RxRegs r k root sp ret e) (value : R r k 0 = ans) :
    ∃ j, Reached r j root 0x20981e ∧ Advanced r k j ∧ Trace r k j Hardware ∧
      RxRegs r j root sp ret e ∧ R r j 0 = ans := by
  have stackMax := stackFloor_max
  have st := op209817 o h (a := rxHead) rfl
    (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) rfl
    (env.wr h (by unfold DriverPC; decide) _ _ (by unfold Pool; decide))
  have tr : Trace r k (k+1) Driver :=
    st.trace.allow (by intro x hx; simp [fields,rxHead] at hx; unfold Driver; omega)
  have hw : Trace r k (k+1) Hardware := tr.allow fun _ => Or.inl
  exact ⟨k+1,st.dest,⟨st.issue,st.load (by decide) (by decide) (by decide),rfl,tr⟩,hw,
    ⟨z.body.next o hw hardwareOk ((st.regs 4).trans z.body.ptr) ((st.regs 5).trans z.body.bp),
      (st.regs 14).trans z.idx,(st.regs 13).trans z.cq⟩,(st.regs 0).trans value⟩

end JobChannel.HTTPS.Agent.Low.NicSys
