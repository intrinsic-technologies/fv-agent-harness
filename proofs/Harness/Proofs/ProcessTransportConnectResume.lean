import Harness.Proofs.ProcessTransportConnectRestore
import Harness.Proofs.ProcessTransportConnectCopyOut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Platform
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {home : Window.Home} {pages : Window.Present} {p : Fin 16}
    {s t : Virtual.Cpu home pages} {trace : TraceStates} {k l : Nat} {x y : PlatformState}
    {ptr : Word} {n : Nat} {out : Word → Prop} {known more : Nat → Bool}

structure SlotReturn (p : Fin 16) (trace : TraceStates) (k l : Nat)
    (s t : Virtual.Cpu home pages) (ptr : Word) (n : Nat) : Prop where
  ready : ReadyToStep t
  agree : Agree p (fun _ => true) t (trace l)
  mapped : WindowMapped pages p (trace l).cpu.external
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  ip : t.RIP = (trace (k+1)).cpu.GPR[1]
  result : gpr t 0 = (trace l).cpu.GPR[0]
  delta : Binary.Change s t ptr.toNat (ptr.toNat+n)
  copy : ∀ i < n, PhysicalMemory.read t.external (bump ptr i) =
    PhysicalMemory.read (trace l).cpu.external (slotByte p (ptr.toNat+i))

def BoundaryBacked (p : Fin 16) (x : PlatformState) : Prop :=
  ∀ z, (c6iMetalLayout.slotRange p).contains z → (PhysicalMemory.read x.cpu.external z).isSome

theorem resumeSlot (before : Agree p known s (trace k)) (ready : ReadyToStep s)
    (map : WindowMapped pages p (trace k).cpu.external) (live : BoundaryBacked p (trace l))
    (regs : ProcessView.Registers trace k l)
    (fp : Kernel.Proofs.Direct.ProcessSwitch.Simd (trace k) (trace l))
    (frame : ProcessView.Frame p (trace k) (trace l) out)
    (area : Window.Span pages ptr.toNat n)
    (bound : ∀ z, out z → ProcessView.Buffer (trace k) p ptr.toNat n z) :
    ∃ t, SlotReturn p trace k l s t ptr n := by
  let bs := List.ofFn fun i : Fin n =>
    (PhysicalMemory.read (trace l).cpu.external (slotByte p (ptr.toNat+i.val))).getD 0
  have len : bs.length = n := List.length_ofFn
  let u := resumeGuest s (trace l) ptr bs
  obtain ⟨delta,buf,ok⟩ := Slot3.patch (t := u) (b := bs) (v := ptr) (by rw [len]; exact area)
    rfl (resumeGuestFixed s (trace l) ptr bs) ready
  rw [len] at delta
  have copy : ∀ i < n, PhysicalMemory.read u.external (bump ptr i) =
      PhysicalMemory.read (trace l).cpu.external (slotByte p (ptr.toNat+i)) := by
    intro i lt
    have yes := live _ (serviceByteInside (area i lt) p)
    rw [buf i (by omega)]
    simp only [bs,List.getElem_ofFn]
    cases h : PhysicalMemory.read (trace l).cpu.external (slotByte p (ptr.toNat+i)) with
    | none => rw [h] at yes; cases yes
    | some v => rfl
  obtain ⟨after,mapped⟩ := serviceCopyOut before map area frame bound delta copy
    (resumeGuestRegs before fp ptr bs)
  obtain ⟨sp,save,ip⟩ := serviceResumeKept before after regs
  exact ⟨u,ok,after,mapped,sp,save,ip,rfl,delta,copy⟩

theorem resumeBounded (before : Agree p known s (trace k)) (ready : ReadyToStep s)
    (map : WindowMapped pages p (trace k).cpu.external) (live : BoundaryBacked p (trace l))
    (call : Kernel.Proofs.Direct.ProcessSwitch.ServiceCallResume trace p k l)
    (noVM : ProcessView.nr trace k ∉ [18,19,20,23])
    (area : Window.Span pages ptr.toNat n)
    (bound : ∀ z, ProcessView.output (trace k) p z → ProcessView.Buffer (trace k) p ptr.toNat n z) :
    ∃ t, SlotReturn p trace k l s t ptr n := by
  rcases call with ⟨regs,fp,frame⟩ | ⟨exec,_⟩
  · have miss : ProcessView.nr trace k ∉ [18,19,20] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at noVM ⊢
      exact ⟨noVM.1,noVM.2.1,noVM.2.2.1⟩
    rw [ite_eq_right miss] at frame
    exact resumeSlot before ready map live regs fp frame area bound
  · exact (noVM (by rw [exec]; decide)).elim

end JobChannel.HTTPS.Agent.ServiceElf.Transport
