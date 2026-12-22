import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportCursorChanges
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessSlotServiceGuest
import Harness.Proofs.ProcessTransportConnectRestore

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Segment
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open Kernel.Spec.Guarantees.ProcessView (User)
open Kernel.Spec.PageTable (userByteAddress_in_slot)
open Kernel.Spec.Platform (PlatformState)
open Kernel.Spec.Layout (c6iMetalLayout)
open Kernel.Proofs.Direct.ProcessBoundary (root backed)
open _root_.Harness.Proofs.ProcessSlotTransport (Agree ExecClear WindowMapped serviceBase flagBits)
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.Startup (Mapped)
open JobChannel.Broker.Linked.Binary (Separate)
open Slot.ProcessLaunch (serviceGuest guestReady)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k j t src : Nat} {s : Slot.CPU}

private def sampledGuest (x : PlatformState) : Slot.CPU :=
  { serviceGuest x with RFLAGS := resumeFlags (serviceGuest x).RFLAGS x.cpu.RFLAGS }

private theorem sampledReady (x : PlatformState) : ReadyToStep (sampledGuest x) := by
  refine (guestReady x).of_fixedPart ?_ rfl
  simp only [fixedPart,sampledGuest,beforeFetch,resetStepFields,resumeFixed]

private theorem sampledAgree (x : PlatformState) (known : Nat → Bool) :
    Agree 0 known (sampledGuest x) x := by
  refine ⟨⟨rfl,fun _ => rfl,?_,?_,rfl⟩,?_⟩
  · intro i tracked
    change (resumeFlags (serviceGuest x).RFLAGS x.cpu.RFLAGS).getLsbD i = _
    have masks : (~~~0xcd5#64).getLsbD i = false ∧ (0xcd5#64).getLsbD i = true := by
      have hit := tracked.1
      simp only [flagBits,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp only [resumeFlags,BitVec.getLsbD_or,BitVec.getLsbD_and,masks.1,masks.2,
      Bool.and_false,Bool.and_true,Bool.false_or]
  · intro g
    simp only [sampledGuest,serviceGuest,Vector.getElem_ofFn,xmmMerge_setWidth] <;> rfl
  · intro v hv
    exact (JobChannel.Startup.Virtual.install_read Slot.home Slot.pages x.cpu.external _).trans
      ((Agree.lifted serviceBase known x).bytes v hv)

private theorem guestBacked (b : Boundary r j s)
    (live : ∀ p, (c6iMetalLayout.slotRange 0).contains p →
      (PhysicalMemory.read (r.state j).cpu.external p).isSome) : Slot.Backed s.external.ram := by
  intro x valid
  have h := b.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (JobChannel.Startup.Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    JobChannel.Startup.Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans h
  have ok := live _ (userByteAddress_in_slot (b.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

theorem guest (view : ViewAt r k t) (lo : k ≤ j) (hi : j ≤ t)
    (user : serviceUser r j = true) (clear : mbedExecClear (r.state j).cpu)
    (win : WindowMapped Slot.pages 0 (r.state j).cpu.external) :
    ∃ v, Boundary r j v ∧ ReadyToStep v ∧ Slot.Backed v.external.ram := by
  have visit := serviceUser_iff.mp user
  obtain ⟨movss,step,tf,rf,rep⟩ := clear
  have b : Boundary r j (sampledGuest (r.state j)) :=
    ⟨visit,⟨movss,step,tf,rf,rep⟩,view.root 0 j lo (by omega) visit,win,sampledAgree _ _⟩
  exact ⟨_,b,sampledReady _,guestBacked b (view.backed 0 j lo (by omega) visit)⟩

theorem same {f : SecureForeign} {entry u : Slot.CPU}
    (effect : mbedFootprint f entry s u) : SameTransport s u := effect.2.2

theorem transfer {l b : Nat} {w : Slot.CPU} {f : SecureForeign}
     (src : Boundary r j s) (dst : Boundary r l w)
    (same : SameTransport (slotCpu r j) (slotCpu r l))
    (delta : LibraryChanges f (slotCpu r j) (slotCpu r l) b) :
    SameTransport s w ∧ LibraryChanges f s w b :=
  ⟨src.liftSame.trans (same.trans dst.projection.transport),
   (LibraryChanges.sameVisit src src.lifted).join
     (delta.join (.sameVisit dst.lifted dst))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Segment
