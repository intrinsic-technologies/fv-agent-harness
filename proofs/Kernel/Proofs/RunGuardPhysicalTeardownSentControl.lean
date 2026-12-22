import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.RunGuardPhysicalTeardownSentAdmin

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open EgressRun RunService
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {p n : Nat} {d : Ena.Device}

theorem FetchSafe.door (ok : FetchSafe p n s) (ev : MmioWriteEvent)
    (eq : ev.offset = Reg.aqDb) : FetchSafe p n (handle s ev) := by
  have ack : FetchSafe p n (setReg s ev.offset sentinel.toNat) := ok.field _ _ _
  have high : (ev.offset == Reg.devCtl) = false := by rw [eq]; decide
  have read : (ev.offset == Reg.mmioRead) = false := by rw [eq]; decide
  have aq : (ev.offset == Reg.aqDb) = true := by rw [eq]; decide
  simp only [handle,high,read,aq,Bool.false_eq_true,ite_false,ite_true]
  repeat' first
    | with_reducible exact ack
    | with_reducible exact ack.ctrl _ rfl rfl rfl rfl
    | split

theorem FetchSafe.read (ok : FetchSafe p n s) (req : Nat) :
    FetchSafe p n (readless s req) := by
  simp only [readless]
  split
  · exact ((ok.field _ _ _).field _ _ _).field _ _ _
  · exact ok

theorem FetchSafe.control (ok : FetchSafe p n s) (i : Ena.Input) :
    FetchSafe p n (serviceControl s i) := by
  have read : FetchSafe p n (NicBar.readPhase s i) := by
    unfold NicBar.readPhase
    split
    · split
      · apply FetchSafe.read
        exact ok.ctrl _ rfl rfl rfl rfl
      · exact ok
    · exact ok
  have admin : FetchSafe p n (NicBar.adminPhase (NicBar.readPhase s i) i) := by
    unfold NicBar.adminPhase
    split
    · split
      · apply FetchSafe.notify
        exact read.ctrl _ rfl rfl rfl rfl
      · exact read
    · exact read
  rw [NicBar.control_split]
  constructor
  · rw [FlowCert.eventSuffix_nic]
    exact admin.head
  · rw [FlowCert.eventSuffix_nic]
    exact admin.phase.view rfl

theorem Phase.prepareAdmin (h : Phase False d p n) (head : 11 ≤ d.adminHead)
    (events : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.aqDb) (i : Ena.Input) :
    Phase False (prepared cfg d m i).nic p n := by
  let a := captured cfg d m
  have cap : FetchSafe p n a := by
    apply List.foldlRecOn (motive := FetchSafe p n) _ _ (show FetchSafe p n (beginStep cfg d m) from ⟨head,h⟩)
    exact fun t old ev mem => old.door ev (events ev mem)
  let c := serviceControl a i
  have ctl : FetchSafe p n c := cap.control i
  have same : (prepared cfg d m i).nic = (finishRx c i).nic :=
    (DmaRun.repaired (finishRx c i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  rw [same]
  exact ctl.phase.view (rx_view (DmaRun.finish_receive c i).dev)

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
