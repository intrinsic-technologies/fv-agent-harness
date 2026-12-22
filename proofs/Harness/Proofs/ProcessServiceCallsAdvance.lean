import Harness.Proofs.ProcessServiceCallsTrace
import Kernel.Proofs.ProcessNmi
import Kernel.Proofs.ProcessSwitchInterrupt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open _root_.Harness.Proofs.ProcessSlotTransport (CodeAt guestSyscall)
open _root_.Harness.Proofs.SpecBridge.Controller (slotReadyToStep_iff)
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {P Q R : Nat → Prop} {i j k l t : Nat} {r : KernelRun} {s u : Slot.CPU}

theorem During.empty : During P i i := fun _ lo hi => by omega

theorem During.join (a : During P i j) (b : During P j l) : During P i l := by
  intro x lo hi
  rcases Nat.lt_or_ge x j with early | late
  · exact a x lo early
  · exact b x late hi

theorem Segment.prepend (a : Segment P j t Q) (lo : i ≤ j) (prev : During P i j) :
    Segment P i t Q := by
  rcases a with done | ⟨l,jl,lt,h,q⟩
  · exact .inl (prev.join done)
  exact .inr ⟨l,Nat.le_trans lo jl,lt,prev.join h,q⟩

variable {B : Nat → Prop}

theorem Through.bind (a : Through P B i t Q)
    (b : ∀ j, i ≤ j → j ≤ t → During P i j → Q j → Through P B j t R) :
    Through P B i t R := by
  rcases a with done | ⟨j,lo,hi,h,q⟩
  · exact .inl done
  rcases b j lo hi h q with ⟨done,last⟩ | ⟨l,jl,lt,more,last⟩
  · exact .inl ⟨h.join done,last⟩
  exact .inr ⟨l,Nat.le_trans lo jl,lt,h.join more,last⟩

theorem Through.prepend (a : Through P B j t Q) (lo : i ≤ j) (prev : During P i j) :
    Through P B i t Q := by
  rcases a with ⟨done,b⟩ | ⟨l,jl,lt,h,q⟩
  · exact .inl ⟨prev.join done,b⟩
  exact .inr ⟨l,Nat.le_trans lo jl,lt,prev.join h,q⟩

theorem Through.segment (a : Through P B i t Q) : Segment P i t Q :=
  a.imp_left (fun h => h.1)

theorem Retry.nmi (h : Retry r s j) (p : Horizon r k t) (view : ViewAt r k t)
    (forms : ExecutesForms r t) (lo : k ≤ j) (lt : j < t) (user : User r.state j 0) :
    (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .NMI_Event := by
  obtain ⟨before,miss,away,source⟩ := h user
  apply Classical.byContradiction
  intro irq
  rcases source with ⟨u,edge⟩ | syscall
  · have src := _root_.Kernel.Proofs.Direct.ProcessBoundary.steppedReady (bootPin r)
      (p.cov.mono (Nat.le_of_lt lt)) before.user
    have event : (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .No_Event ∨
        (steppedWith r.env r.signals r.initial j).cpu.Current_Event = .Interrupt_Event :=
      src.event.imp_right (fun e => e.resolve_right irq)
    obtain ⟨op,ip,pin,pre,code,low,size,pos,access,_⟩ := edge.checked
    have bytes : CodeAt s op.raw := by
      intro d hd
      rw [ip]
      exact (code _ (mem_codeRange _ op.raw d hd)).2
    obtain ⟨_,step,ready,_⟩ := op.step s edge.ready code pre
    have dest : ReadyToStep u := CoreTransfer.deterministic step edge.next ▸ ready
    have actual := view.user 0 j lo (by omega) before.user
    have valid : (siteAccess op.off).Mapped s op.off op.raw.length := AccessAt.mapped access
    have out := forms j s u op.raw (liveOut op.off).getLsbD lt before actual event src.masked
      ((slotReadyToStep_iff s).mpr edge.ready)
      ⟨op.off,low,ip,pin,size,pos,valid,rfl,rfl⟩ bytes edge.next
      ((slotReadyToStep_iff u).mpr dest)
    exact away out.1
  · obtain ⟨call,_⟩ := guestSyscall (bootPin r) (p.cov.mono lt)
      before.user irq before.clear.singleStep before.agree before.mapped syscall
    rw [_root_.Kernel.Proofs.Direct.pin_eq_pinned] at call
    exact miss call

private theorem lastBoundary (p : Horizon r k t)
    (lt : i < t) (start : Boundary r i s) (off : ¬ User r.state (i+1) 0)
    (miss : ¬ Call _root_.Harness.Spec.Runtime.large r.state 0 i)
    (gap : Away r.state 0 i t) (user : User r.state t 0) : Boundary r t s := by
  have next : Next r.state 0 i t :=
    ⟨start.user,lt,gap,user,(servicePid p.kernel p.cov user).trans
      (servicePid p.kernel (p.cov.mono (by omega)) start.user).symm⟩
  have delay : i+1 < t := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ t from lt) with eq | after
    · exact (off (eq.symm ▸ user)).elim
    · exact after
  obtain ⟨_,_,_,trip⟩ := _root_.Kernel.Proofs.Direct.ProcessSwitch.interrupted
    (bootPin r) p.cov next delay (by rw [_root_.Kernel.Proofs.Direct.pin_eq_pinned]; exact miss)
  obtain ⟨fetch,flags⟩ := _root_.Kernel.Proofs.Direct.ProcessSwitch.nmiClear trip
    ⟨start.clear.repeatClear,start.clear.movss⟩
  have same : (r.state t).cpu.RFLAGS = (r.state i).cpu.RFLAGS := flags
  apply start.interrupt next trip.trip.restore.resumes trip.flags (trip.unchanged 0)
  refine ⟨fetch.1,fetch.2.1,?_,?_,fetch.2.2⟩
  · rw [same]
    exact start.clear.tf
  · rw [same]
    exact start.clear.rf

private theorem retries (start : Boundary r i s) (off : ¬ User r.state (i+1) 0)
    (miss : ¬ Call _root_.Harness.Spec.Runtime.large r.state 0 i)
    (gap : Away r.state 0 i j) (source : (∃ u, ServiceStep s u) ∨ CodeAt s [15,5]) :
    During (Retry r s) i j := by
  intro l lo hi user
  rcases Nat.eq_or_lt_of_le lo with rfl | later
  · exact ⟨start,miss,off,source⟩
  · exact (gap l later hi user).elim

theorem retry (p : Horizon r k t) (_view : ViewAt r k t)
    (_lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i s)
    (classify : ∀ j, i ≤ j → j < t → Boundary r j s →
      Q j ∨ Interrupted r j t)
    (source : (∃ u, ServiceStep s u) ∨ CodeAt s [15,5]) :
    Through (Retry r s) (fun j => User r.state j 0 → Boundary r j s) i t
      fun j => j < t ∧ Boundary r j s ∧ Q j := by
  suffices go : ∀ fuel j : Nat, i ≤ j → j ≤ t → t ≤ j+fuel → Boundary r j s →
      Through (Retry r s) (fun l => User r.state l 0 → Boundary r l s) j t
        fun l => l < t ∧ Boundary r l s ∧ Q l from
    go t i (Nat.le_refl _) hi (by omega) start
  intro fuel
  induction fuel with
  | zero =>
    intro j _ bound last here
    obtain rfl : j = t := by omega
    exact .inl ⟨.empty,fun _ => here⟩
  | succ fuel ih =>
    intro j ij jt last here
    rcases Nat.eq_or_lt_of_le jt with rfl | lt
    · exact .inl ⟨.empty,fun _ => here⟩
    rcases classify j ij lt here with good | ⟨miss,⟨gap,off⟩ | ⟨le,irq⟩⟩
    · exact .inr ⟨j,Nat.le_refl _,jt,.empty,lt,here,good⟩
    · exact .inl ⟨retries here off miss gap source,
        lastBoundary p lt here off miss gap⟩
    · have after := here.interrupt irq.next irq.regs irq.flags irq.mem irq.clear
      exact (ih (j+2) (by omega) le (by omega) after).prepend (by omega)
        (retries here (irq.next.away (j+1) (by omega) (by omega)) miss irq.next.away source)

theorem advanceThrough : AdvanceThrough := by
  intro r k i t s u p view forms edge lo hi start
  exact retry (Q := fun j => Boundary r (j+1) u) p view lo hi start
    (fun j ij lt here => p.advance view forms edge (by omega) lt here) (.inl ⟨u,edge⟩)

theorem advance : Advance := by
  intro r k i t s u p view forms edge lo hi start
  exact (advanceThrough p view forms edge lo hi start).segment

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
