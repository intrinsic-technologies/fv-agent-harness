import Kernel.Proofs.EgressRunTxProgrammed
import Kernel.Proofs.DmaRunServiceTargets
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.RunServiceAsync

namespace Kernel.Proofs.Direct.EgressRun.TxProgrammed
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {d z : Ena.Device} {i : Ena.Input}

theorem rx (h : TxProgrammed d) (r : DmaRun.RxFrame d z) : TxProgrammed z := by
  have prev : TxProgrammed (DmaRun.core d) := ⟨h.queue,h.latch,h.stopped⟩
  rw [← r.same] at prev
  exact ⟨prev.queue,prev.latch,prev.stopped⟩

private theorem notify_rx (h : TxProgrammed s.nic) (v : Nat) :
    TxProgrammed (ioNotify s false v).nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible exact h
    | exact ⟨h.queue,h.latch,h.stopped⟩
    | split

private theorem capture_one (h : TxProgrammed s.nic) (x : MmioWriteEvent)
    (safe : x.offset ≠ Reg.devCtl) : TxProgrammed (handle s x).nic := by
  let t := setReg s x.offset sentinel.toNat
  have start : TxProgrammed t.nic := by
    simp only [t,setReg,RunService.field_nic]
    exact h
  have arm (v : Nat) (ok : t.nic.ctrl.txSqDestroyed ≠ true) :
      TxProgrammed (withCtrl t {t.nic.ctrl with txTail := some v}).nic :=
    ⟨start.queue,start.latch,fun eq => (ok eq).elim⟩
  simp only [handle,beq_iff_eq,ite_eq_right safe]
  repeat' first
    | with_reducible exact start
    | exact ⟨start.queue,start.latch,start.stopped⟩
    | with_reducible exact notify_rx start _
    | with_reducible apply arm
    | split
  all_goals
    intro flag
    simp only [t] at flag
    simp_all only [Bool.or_true,not_true_eq_false]

theorem capture (h : TxProgrammed d) (cfg : Ena.Config) (m : Ram)
    (safe : ∀ x ∈ barEvents cfg m, x.offset ≠ Reg.devCtl) :
    TxProgrammed (DmaRun.captureStep cfg d m).nic := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => TxProgrammed t.nic) _ _ h
  intro t prev x hx
  exact capture_one prev x (safe x hx)

private theorem one (h : TxProgrammed s.nic) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => TxProgrammed t.nic) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q eq
  apply Upon.input
  rintro ⟨id,frame⟩ _
  apply Upon.some
  refine ⟨?_,h.latch,h.stopped⟩
  intro next got
  obtain rfl := Option.some.inj got
  exact h.queue q eq

private theorem notify_tx (h : TxProgrammed s.nic) (tail : Nat) :
    TxProgrammed (ioNotify s true tail).nic := by
  simp only [ioNotify,Id.run,pure,ite_true]
  split
  · split
    · exact h
    split
    · exact Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => TxProgrammed t.nic)
        (fun _ p => one p) h _
    · exact h
  · exact h

theorem transmit (h : TxProgrammed s.nic) (i : Ena.Input) :
    TxProgrammed (serviceTx s i).nic := by
  have pre : TxProgrammed (DmaRun.fetch s i).nic := by
    dsimp only [DmaRun.fetch]
    split
    · exact h
    split
    · rename_i tail _ _
      let t := withCtrl s {s.nic.ctrl with txTail := none}
      exact notify_tx (s := t) ⟨h.queue,h.latch,fun _ => rfl⟩ tail
    · exact h
  change TxProgrammed (completeTx (DmaRun.fetch s i) i.txReady).nic
  rcases DmaRun.completion_state (DmaRun.fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩
  · rw [eq]
    exact pre
  · rw [eq]
    exact ⟨pre.queue,pre.latch,pre.stopped⟩

theorem prepare (h : TxProgrammed (serviceControl (DmaRun.captureStep cfg d m) i).nic) :
    TxProgrammed (prepareService cfg d m i (barEvents cfg m)).nic := by
  let ctl := serviceControl (DmaRun.captureStep cfg d m) i
  have fixup : (prepareService cfg d m i (barEvents cfg m)).nic = (finishRx ctl i).nic :=
    (DmaRun.repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  rw [fixup]
  exact h.rx (DmaRun.finish_receive ctl i).dev

theorem io (h : TxProgrammed (serviceControl (DmaRun.captureStep cfg d m) i).nic) :
    TxProgrammed (applyBar0Writes cfg d m i).nic :=
  (prepare h).transmit i

theorem async (h : TxProgrammed d) (cfg : Ena.Config) (m : Ram) (f : Option ByteArray)
    (i : Ena.Input) : TxProgrammed (deliverAsyncRx cfg d m f i).nic := by
  have changed := (RunService.async cfg d m f i).other
  rw [← changed] at h
  exact ⟨h.queue,h.latch,h.stopped⟩

end Kernel.Proofs.Direct.EgressRun.TxProgrammed
