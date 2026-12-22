import Harness.Proofs.OfflineCuts
import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline

open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.Headline.Offline (Silent)
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt)
open _root_.Harness.Proofs.SpecBridge.Controller (slotReadyToStep_iff)
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {a b c j k t : Nat} {s u : Slot.CPU}

structure Ordinary (r : KernelRun) (a b : Nat) : Prop where
  le : a ≤ b
  silent : Silent r a b
  free : ∀ i, a ≤ i → i < b → ¬ Call large r.state 0 i

theorem Ordinary.empty : Ordinary r a a :=
  ⟨Nat.le_refl _,.empty,fun _ lo hi => by omega⟩

theorem Ordinary.join (x : Ordinary r a b) (y : Ordinary r b c) : Ordinary r a c := by
  refine ⟨Nat.le_trans x.le y.le,x.silent.join y.silent,?_⟩
  intro i lo hi
  exact (Nat.lt_or_ge i b).elim (x.free i lo) (fun le => y.free i le hi)

theorem Ordinary.away (le : a ≤ b) (gap : Away r.state 0 a b)
    (kernel : (r.state (a+1)).cpu.CPL = 0) (miss : ¬ Call large r.state 0 a) :
    Ordinary r a b := by
  refine ⟨le,.away gap (by rw [kernel]; decide) (fun h => (miss h).elim),?_⟩
  intro i lo hi call
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact miss call
  · exact gap i lt hi ⟨call.1,call.2.1⟩

abbrev Outside (s : Slot.CPU) : Prop :=
  s.RIP ≠ pcAt SecureForeign.mbedtls_ssl_write.pc

theorem Ordinary.step (after : Boundary r (j+1) u) (dest : Outside u) :
    Ordinary r j (j+1) := by
  refine ⟨Nat.le_succ _, .step after.user
    (fun eq => dest (after.agree.regs.rip.trans eq)),?_⟩
  intro i lo hi call
  obtain rfl : i = j := by omega
  exact (by decide : (3 : Int) ≠ 0) (after.user.1.symm.trans call.2.2.1)

def Pending (r : KernelRun) (j : Nat) : Prop :=
  (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event

theorem skip (p : Horizon r k t) (view : ViewAt r k t)
    (lo : k ≤ j) (hi : j ≤ t) (start : Boundary r j s) :
    Ordinary r j t ∨
      ∃ i, i < t ∧ Ordinary r j i ∧ Boundary r i s ∧ ¬ Pending r i := by
  suffices ∀ fuel, t ≤ j + fuel → Ordinary r j t ∨
      ∃ i, i < t ∧ Ordinary r j i ∧ Boundary r i s ∧ ¬ Pending r i from
    this t (by omega)
  intro fuel
  induction fuel generalizing j with
  | zero =>
    intro bound
    have eq : j = t := by omega
    rw [eq]
    exact .inl .empty
  | succ fuel ih =>
    intro bound
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · rw [eq]
      exact .inl .empty
    by_cases irq : Pending r j
    · have priv : (r.state (j+1)).cpu.CPL = 0 :=
        (Kernel.Proofs.Direct.ProcessBoundary.pendingNmi_kernel (bootPin r)
          (p.cov.mono lt) start.user irq start.clear.movss start.clear.singleStep).2
      obtain ⟨miss,gap | ⟨le,irq⟩⟩ := p.interrupted view lo lt start irq
      · exact .inl (.away hi gap.1 priv miss)
      have pre := Ordinary.away (by omega) irq.next.away priv miss
      have same := start.interrupt irq.next irq.regs irq.flags irq.mem irq.clear
      rcases ih (j := j+2) (by omega) le same (by omega) with last | ⟨i,h,span,atI,free⟩
      · exact .inl (pre.join last)
      · exact .inr ⟨i,h,pre.join span,atI,free⟩
    · exact .inr ⟨j,lt,.empty,start,irq⟩

theorem retire (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (edge : ServiceStep s u)
    (lo : k ≤ j) (lt : j < t) (before : Boundary r j s) (go : ¬ Pending r j) :
    Boundary r (j+1) u := by
  have src := Kernel.Proofs.Direct.ProcessBoundary.steppedReady (bootPin r)
    (p.cov.mono (Nat.le_of_lt lt)) before.user
  have event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event :=
    src.event.imp_right (fun e => e.resolve_right go)
  have user := view.user 0 j lo (by omega) before.user
  obtain ⟨op,ip,pin,pre,code,low,size,pos,access,flow⟩ := edge.checked
  have bytes : CodeAt s op.raw := by
    intro d hd
    rw [ip]
    exact (code _ (mem_codeRange _ op.raw d hd)).2
  obtain ⟨v,step,ready,_⟩ := op.step s edge.ready code pre
  have dest : ReadyToStep u := CoreTransfer.deterministic step edge.next ▸ ready
  obtain ⟨usr,clear,root,mapped,agree⟩ :=
    forms j s u op.raw (liveOut op.off).getLsbD lt before user event src.masked
      ((slotReadyToStep_iff s).mpr edge.ready)
      ⟨op.off,low,ip,pin,size,pos,AccessAt.mapped access,rfl,rfl⟩ bytes edge.next
      ((slotReadyToStep_iff u).mpr dest)
  have regs := agree.regs
  exact ⟨usr,clear,root,mapped,⟨⟨regs.rip,regs.gpr,
    fun bit hit => regs.flags bit ⟨hit.1,Enough.bit flow hit.2⟩,regs.xmm,regs.mxcsr⟩,
    agree.bytes⟩⟩

theorem advance (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (edge : ServiceStep s u) (dest : Outside u)
    (lo : k ≤ j) (hi : j ≤ t) (start : Boundary r j s) :
    Ordinary r j t ∨ ∃ i, i ≤ t ∧ Ordinary r j i ∧ Boundary r i u := by
  rcases skip p view lo hi start with done | ⟨i,lt,span,here,go⟩
  · exact .inl done
  have after := retire p view forms edge (Nat.le_trans lo span.le) lt here go
  exact .inr ⟨i+1,lt,span.join (.step after dest),after⟩

theorem outsideStart (walk : CertWalk s u) (dest : Outside u) : Outside s := by
  cases walk with
  | nil => exact dest
  | cons edge _ =>
    obtain ⟨op,rip,_,_,_,low,_⟩ := edge.certified
    have addr : (pcAt op.off).toNat = 0x100000000 + op.off := by
      change ((0x100000000 : BitVec 64) + BitVec.ofNat 64 op.off).toNat = _
      rw [BitVec.toNat_add_of_lt] <;>
        simp only [BitVec.toNat_ofNat,show (0x100000000 : BitVec 64).toNat = 0x100000000 by rfl] <;>
        omega
    intro eq
    have bad := congrArg BitVec.toNat (rip.symm.trans eq)
    rw [addr] at bad
    change 0x100000000 + op.off = 0x10001e309 at bad
    omega

theorem follow (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (walk : CertWalk s u) (dest : Outside u)
    (lo : k ≤ j) (hi : j ≤ t) (start : Boundary r j s) :
    Ordinary r j t ∨ ∃ i, i ≤ t ∧ Ordinary r j i ∧ Boundary r i u := by
  induction walk generalizing j with
  | nil => exact .inr ⟨j,hi,.empty,start⟩
  | cons edge tail ih =>
    rcases advance p view forms edge.service (outsideStart tail dest) lo hi start with
      done | ⟨i,bound,span,here⟩
    · exact .inl done
    rcases ih dest (Nat.le_trans lo span.le) bound here with done | ⟨m,last,later,final⟩
    · exact .inl (span.join done)
    · exact .inr ⟨m,last,span.join later,final⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Offline
