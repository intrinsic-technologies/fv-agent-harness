import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.EgressRunTransit
import Kernel.Proofs.DmaRunDebt
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunAsyncFrame

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {p : Nat} {i : Ena.Input}

def txView (d : Ena.Device) : Ena.Device :=
  { tx := d.tx, adminHead := d.adminHead
    ctrl := { adminTail := d.ctrl.adminTail, failed := d.ctrl.failed
              txTail := d.ctrl.txTail, txPending := d.ctrl.txPending
              txCompleted := d.ctrl.txCompleted, txSqDestroyed := d.ctrl.txSqDestroyed } }

theorem rx_view (h : DmaRun.RxFrame d z) : txView z = txView d :=
  by have eq := congrArg txView h.same; exact eq

theorem ReadyToFetch.view (h : ReadyToFetch d p) (same : txView z = txView d) :
    ReadyToFetch z p := by
  have keep : ReadyToFetch (txView d) p :=
    ⟨h.queue,h.enabled,h.tail,h.pending,h.completed⟩
  rw [← same] at keep
  exact ⟨keep.queue,keep.enabled,keep.tail,keep.pending,keep.completed⟩

def adminPart (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  match s.nic.ctrl.adminTail with
  | none => s
  | some tail =>
    if i.adminReady then adminNotify i (withCtrl s {s.nic.ctrl with adminTail := none}) tail
    else s

theorem control_view (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (read : s.nic.ctrl.readRequest = none) :
    txView (serviceControl s i).nic = txView (adminPart s i).nic := by
  have first : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,read]
  have phase : NicBar.adminPhase s i = adminPart s i := by
    cases tail : s.nic.ctrl.adminTail <;> simp only [NicBar.adminPhase,adminPart,tail]
  rw [NicBar.control_split,first,NicBar.eventSuffix,← phase]
  let a := NicBar.adminPhase s i
  have offer : txView (NicBar.offerEvent a i).nic = txView a.nic := by
    simp only [NicBar.offerEvent]
    repeat' first | rfl | split
  rcases DmaRun.send_effect (NicBar.offerEvent a i) i with eq | ⟨up,_,eq⟩
  · rw [eq]
    exact offer
  · rw [eq]
    exact offer

theorem prepared_view (i : Ena.Input)
    (read : (captured cfg d m).nic.ctrl.readRequest = none) :
    txView (prepared cfg d m i).nic = txView (adminPart (captured cfg d m) i).nic := by
  let a := captured cfg d m
  let b := serviceControl a i
  have same : (prepared cfg d m i).nic = (finishRx b i).nic :=
    (DmaRun.repaired (finishRx b i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  rw [same]
  exact (rx_view (DmaRun.finish_receive b i).dev).trans (control_view a i read)

theorem held_view (same : txView z = txView d) : DmaRun.TxHeld d z :=
  ⟨congrArg (fun x => x.ctrl.txPending) same,congrArg (fun x => x.ctrl.txCompleted) same,
    fun _ eq => ⟨(congrArg (fun x => x.ctrl.txTail) same).symm.trans eq,
      by have eq := congrArg Ena.Device.tx same; exact eq⟩⟩

end Kernel.Proofs.Direct.EgressRun
