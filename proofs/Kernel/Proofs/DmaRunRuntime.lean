import Kernel.Proofs.DmaRunDoorPending
import Kernel.Proofs.DmaRunTxStable
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunProgress
import Kernel.Proofs.DmaRunDoorView

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z y : Ena.Device}

structure Runtime (d z : Ena.Device) : Prop where
  prog : Progress d z
  groups : z.ctrl.groups = 0
  head : d.adminHead ≤ z.adminHead
  event : EventSuffix d z
  disabled : z.ctrl.disabled = d.ctrl.disabled
  credits : z.ctrl.credits = d.ctrl.credits

theorem EventHeld.suffix (h : EventHeld d z) : EventSuffix d z :=
  ⟨[],h.pending.symm,h.produced⟩

private theorem stable (eq : kernelView z = kernelView d) : EventHeld d z :=
  ⟨congrArg (fun x => x.ctrl.groups) eq,congrArg (fun x => x.ctrl.disabled) eq,
    congrArg (fun x => x.ctrl.pendingEvents) eq,congrArg (fun x => x.ctrl.produced) eq,
    congrArg (fun x => x.ctrl.credits) eq,congrArg (fun x => x.ctrl.link) eq⟩

theorem Runtime.before (h : Runtime z y) (eq : kernelView z = kernelView d) : Runtime d y := by
  have same := congrArg adminView eq
  have head := congrArg Ena.Device.adminHead eq
  have ev := stable eq
  exact ⟨⟨h.prog.read,fun t live => (h.prog.pending t live).trans same⟩,h.groups,
    Nat.le_trans (Nat.le_of_eq head.symm) h.head,ev.suffix.trans h.event,
    h.disabled.trans ev.disabled,h.credits.trans ev.credits⟩

theorem Runtime.after (h : Runtime d z) (eq : kernelView y = kernelView z) : Runtime d y := by
  have same := congrArg adminView eq
  have read := congrArg (fun x => x.ctrl.readRequest) eq
  have head := congrArg Ena.Device.adminHead eq
  have ev := stable eq
  exact ⟨h.prog.same read same,ev.groups.trans h.groups,
    Nat.le_trans h.head (Nat.le_of_eq head.symm),h.event.trans ev.suffix,
    ev.disabled.trans h.disabled,ev.credits.trans h.credits⟩

theorem Runtime.rx (h : Runtime d z) (r : RxFrame z y) : Runtime d y := by
  have eq := congrArg kernelView r.same
  exact h.after eq

theorem Runtime.drain (h : Runtime d z) (up : Bool) (live : z.ctrl.pendingEvents ≠ []) :
    Runtime d (drained z up) := by
  refine ⟨h.prog.same rfl rfl,h.groups,h.head,h.event.trans ?_,h.disabled,h.credits⟩
  cases q : z.ctrl.pendingEvents with
  | nil => exact (live q).elim
  | cons ev rest =>
    refine ⟨[ev],?_,rfl⟩
    change z.ctrl.pendingEvents = [ev] ++ z.ctrl.pendingEvents.tail
    rw [q]
    rfl

theorem runtime_control (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (rd : s.nic.ctrl.readRequest = none)
    (groups : s.nic.ctrl.groups = 0) (pending : TeardownPending s) :
    Runtime s.nic (serviceControl s i).nic := by
  have read : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,rd]
  let t := NicBar.adminPhase s i
  have idle : Runtime s.nic s.nic :=
    ⟨⟨rd,fun _ _ => rfl⟩,groups,Nat.le_refl _,.refl _,rfl,rfl⟩
  have admin : Runtime s.nic t.nic := by
    simp only [t,NicBar.adminPhase]
    split
    · rename_i tail live
      split
      · let a := withCtrl s {s.nic.ctrl with adminTail := none}
        change Runtime s.nic (adminNotify i a tail).nic
        rcases teardown a i tail dma (pending tail live) with same | reply
        · rw [same]
          exact ⟨⟨rd,fun _ h => by cases h⟩,groups,Nat.le_refl _,⟨[],rfl,rfl⟩,rfl,rfl⟩
        · have ev := reply.dev.event
          refine ⟨⟨reply.dev.read.trans rd,?_⟩,ev.groups.trans groups,?_,
            ⟨[],ev.pending.symm,ev.produced⟩,ev.disabled,ev.credits⟩
          · intro _ h
            rw [reply.dev.tail] at h
            cases h
          · rw [reply.head]
            exact Nat.le_succ _
      · exact idle
    · exact idle
  rw [NicBar.control_split,read,NicBar.eventSuffix,NicBar.offerEvent_disabled t i (.inl admin.groups)]
  rcases send_effect t i with same | ⟨up,live,out⟩
  · rw [same]
    exact admin
  · rw [out]
    exact admin.drain up live

theorem Runtime.transmit (h : Runtime d s.nic) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) : Runtime d (serviceTx s i).nic := by
  have eq := congrArg kernelView (tx_stable s dma i)
  exact h.after eq

end Kernel.Proofs.Direct.DmaRun
