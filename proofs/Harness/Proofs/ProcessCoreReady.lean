import Harness.Proofs.ProcessCoreWindow
import Harness.Proofs.Controller.JobTrace

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86 X86.Machine X86Proofs Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {ed : Edition} {m : Ram} {img : ByteArray} {cfg : Harness.Config}

private theorem outside {v x : BitVec 64} {xs : Bytes}
    (sp : Window.Span Slot2.pages v.toNat xs.length)
    (miss : ∀ i < xs.length, bump v i ≠ x) :
    PhysicalMemory.read (Window.virtual Core.home Slot2.pages (Virtual.place Core.home m v xs)) x =
      PhysicalMemory.read (Window.virtual Core.home Slot2.pages m) x :=
  (Virtual.placement Core.home m v xs).other sp miss

theorem guest_change (file : Controller.File img ed cfg)
    (win : InitialWindow m 2 img) (load : Loaded m 2 img) :
    Binary.Change (Slot2.start Core.home img ed m) (guest m) seenAddr.toNat (2^64) := by
  constructor
  · intro ty a n usable
    exact guest_usable file.layout win (v := a) (n := n)
      (show Virtual.Usable _ a n from usable).1
  intro x away
  have low : x.toNat < seenAddr.toNat := away.resolve_right (Nat.not_le_of_gt x.isLt)
  have all := Slot2.installed Core.home m file
  by_cases code : ∃ i < (Slot3.program img).length, bump Startup.entry i = x
  · obtain ⟨i,hi,rfl⟩ := code
    exact (guest_code file win load i hi).trans (all.code i hi).symm
  by_cases data : ∃ i < (Slot2.constants img ed).length, bump initialAddr i = x
  · obtain ⟨i,hi,rfl⟩ := data
    exact (guest_constants file.layout win load i hi).trans (all.constants i hi).symm
  have above {v : BitVec 64} {xs : Bytes} (sp : Window.Span Slot2.pages v.toNat xs.length)
      (high : seenAddr.toNat ≤ v.toNat) : ∀ i < xs.length, bump v i ≠ x := by
    intro i hi eq
    have same := congrArg BitVec.toNat eq
    rw [Window.advanced sp (Nat.le_of_lt hi)] at same
    omega
  change PhysicalMemory.read (Window.virtual Core.home Slot2.pages (Virtual.install _ _ m)) x =
    PhysicalMemory.read (Window.virtual Core.home Slot2.pages
      (Virtual.install _ _ (Slot2.prepared Core.home img ed m))) x
  rw [Virtual.install_read,Virtual.install_read,Slot2.prepared,
    outside Slot2.pageSpan (above Slot2.pageSpan (by decide)),
    outside Slot2.blankSpan (above Slot2.blankSpan (Nat.le_refl _)),
    outside (Slot2.roSpan img ed) (fun i hi eq => data ⟨i,hi,eq⟩),
    outside (Slot2.codeSpan file) (fun i hi eq => code ⟨i,hi,eq⟩)]

theorem guest_ready (file : Controller.File img ed cfg)
    (win : InitialWindow m 2 img) (load : Loaded m 2 img) :
    Controller.Ready img (guest m) ed cfg := by
  have ch := guest_change file win load
  have init := Slot2.ready Core.home m file
  exact ⟨init.file,init.entry.modified ch (by decide) (Virtual.initial_ready ..) rfl,
    by kernel_rfl,init.access.move ch,init.prompt.later ch (Nat.le_refl _),init.space.later ch⟩

open Controller.Dispatch Controller.Writing

theorem sending_from_checked {s : Core.CPU}
    (ch : Binary.Change (Slot2.start Core.home (Built.image ed) ed m) s seenAddr.toNat (2^64))
    (ready : Controller.Ready (Built.image ed) s ed (Controller.owner ed)) :
    ∃ p q, Compiled.Sequence s q ∧
      Sending (Built.image ed) ed (Controller.owner ed) p q (Harness.prior []) (Dispatch.initialLeft (Controller.owner ed))
        (Dispatch.transcript (Controller.owner ed) []) := by
  have file := Built.file ed
  have all := Slot2.installed Core.home m file
  have storage : Storage (Slot2.start Core.home (Built.image ed) ed m) :=
    ⟨fun _ _ lo hi => all.dataAt lo hi,all.arena⟩
  obtain ⟨p,q,main,send,checked⟩ := ready.toSendChecked
  have sp : stackPtr q = driveSP := by
    apply BitVec.eq_of_toNat_eq
    have depth := send.depth
    rw [main.sp] at depth
    have val : driveSP.toNat + 72 = mainSP.toNat := by decide
    omega
  have old := send.saved
  rw [sp] at old
  have init := (Slot2.literals Core.home ed m).later ch (Nat.le_refl _)
  have literals := (init.later main.change (by decide)).later send.delta (Nat.le_refl _)
  refine ⟨p,q,checked,send.ready,⟨old,send.prompt,literals,.empty send.seen⟩,
    ((storage.move ch).move main.change).move send.delta,sp,
    mainBase _ (send.bp.trans sp),send.turn,?_⟩
  rw [Dispatch.transcript,List.flatMap_nil,List.append_nil]
  exact send.keep

end JobChannel.HTTPS.Agent.ProcessCore
