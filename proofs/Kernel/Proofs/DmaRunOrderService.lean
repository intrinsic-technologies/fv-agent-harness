import Kernel.Proofs.DmaRunOrderAdmin
import Kernel.Proofs.DmaRunAdminOpen

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}

omit [Kernel.Proofs.NetworkConfig] in
private theorem clear_regs (s : Kernel.Proofs.Checked.Ena.Step cfg m) (offs : List Nat) :
    (offs.foldl (fun a off => setReg a off 0) s).nic = s.nic := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = s.nic) _ _ rfl
  intro a h off _
  rw [setReg,RunService.field_nic,h]

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.reset_event (h : PastReset s.nic) (v : Nat) :
    PastReset (reset s v).nic := by
  simp only [reset]
  split
  · rw [setReg,RunService.field_nic,clear_regs]
    split <;> exact ⟨(fun h => by cases h),(fun h => by cases h),fun h => (h rfl).elim⟩
  split
  · rw [setReg,RunService.field_nic]
    split <;> exact ⟨fun _ => rfl,(fun h => by cases h),fun h => (h rfl).elim⟩
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.receive (h : PastReset s.nic) (v : Nat) :
    PastReset (ioNotify s false v).nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first | with_reducible exact h | split
  exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem PastReset.event (h : PastReset s.nic) (x : MmioWriteEvent) :
    PastReset (handle s x).nic := by
  have armed : PastReset (setReg s x.offset sentinel.toNat).nic := by
    rw [setReg,RunService.field_nic]
    exact h
  simp only [handle]
  split
  · exact armed.reset_event _
  repeat' first | with_reducible exact armed | with_reducible exact armed.receive _ | split
  all_goals exact armed

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.read (h : PastReset s.nic) (i : Ena.Input) :
    PastReset (NicBar.readPhase s i).nic := by
  simp only [NicBar.readPhase]
  split
  · split
    · simp only [readless]
      split
      · simp only [RunService.field_nic]
        exact h
      · exact h
    · exact h
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.dispatch (h : PastReset s.nic) (i : Ena.Input) :
    PastReset (NicBar.adminPhase s i).nic := by
  simp only [NicBar.adminPhase]
  split
  · split
    · exact PastReset.notify (s := withCtrl s {s.nic.ctrl with adminTail := none}) h i _
    · exact h
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.events (h : PastReset s.nic) (i : Ena.Input) :
    PastReset (NicBar.eventSuffix s i).nic := by
  have offer : PastReset (NicBar.offerEvent s i).nic := by
    simp only [NicBar.offerEvent]
    repeat' split
    all_goals exact h
  unfold NicBar.eventSuffix
  rcases send_effect (NicBar.offerEvent s i) i with same | ⟨_,_,same⟩
  · rw [same]; exact offer
  · rw [same]; exact offer

omit [Kernel.Proofs.NetworkConfig] in
theorem PastReset.control (h : PastReset s.nic) (i : Ena.Input) :
    PastReset (serviceControl s i).nic := by
  rw [NicBar.control_split]
  exact ((h.read i).dispatch i).events i

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.receive_frame (h : PastReset d) (rx : RxFrame d z) : PastReset z := by
  change PastReset (core z)
  rw [rx.same]
  exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem no_tx (old : s.nic.tx = none) (i : Ena.Input) :
    (serviceTx s i).nic.tx = none := by
  have pre : (fetch s i).nic.tx = none := by
    unfold fetch
    split
    · exact old
    split
    · simp only [ioNotify,Id.run,pure,queue,ite_true,withCtrl,old]
    · exact old
  change (completeTx (fetch s i) i.txReady).nic.tx = none
  rcases completion_state (fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩ <;> rw [eq] <;> exact pre

omit [Kernel.Proofs.NetworkConfig] in
private theorem PastReset.transmit (h : PastReset s.nic) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) : PastReset (serviceTx s i).nic := by
  have same := tx_stable s dma i
  have keep : PastReset (nonTx (serviceTx s i).nic) := by
    rw [same]
    exact ⟨h.1,h.2.1,fun bad => (bad rfl).elim⟩
  refine ⟨keep.1,keep.2.1,?_⟩
  intro live
  have eq := congrArg (fun a => a.ctrl.txCqDestroyed) same
  exact eq.trans (h.2.2 (fun absent => live (no_tx (s := s) absent i)))

omit [Kernel.Proofs.NetworkConfig] in
theorem PastReset.service (h : PastReset d) (i : Ena.Input) (f : Option ByteArray)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (m : Ram) :
    let io := applyBar0Writes cfg d m i
    PastReset (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic := by
  let s := captureStep cfg d m
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have start : PastReset s.nic := by
    apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => PastReset t.nic) _ _ h
    exact fun _ ht x _ => ht.event x
  have after : PastReset rx.nic := (start.control i).receive_frame (finish_receive ctl i).dev
  have fix : pre.nic = rx.nic :=
    (repaired rx [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have ready : PastReset pre.nic := by rw [fix]; exact after
  have out : PastReset io.nic := ready.transmit i dma
  exact out.receive_frame (async_frame cfg io.nic io.ram f i)

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
private theorem past_step (e : PlatformEnv) (x : PlatformState) (prev : List StepObs)
    (h : PastReset x.nic.dev) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    PastReset (match Kernel.Proofs.Checked.Platform.step e x with
    | .next z o => (z,prev ++ [o])
    | .halted z => (z,prev)
    | .failed _ z => (z,prev)).1.nic.dev := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  unfold Kernel.Proofs.Checked.Platform.step
  generalize cpuStep e x = r
  rcases r with ⟨_ | (t | ⟨_ | _,_⟩ | _),_⟩
  · exact h
  · exact h.service (e.nicInput x.stepNum) (e.rxFrames x.stepNum) dma t.external
  all_goals exact h

theorem PastReset.later {sig : SignalSchedule} {j k : Nat}
    (h : PastReset (traceWith e sig b j).nic.dev) (hb : Booted pin w e b) (le : j ≤ k) :
    PastReset (traceWith e sig b k).nic.dev := by
  induction le with
  | refl => exact h
  | @step k _ ih =>
    have dma := (config hb sig k).1
    change PastReset (runWith e sig b k).1.nic.dev at ih
    change (raiseSignal (sig k) (runWith e sig b k).1).nic.cfg.dma = c6iMetalLayout.nicDma at dma
    change PastReset (runWith e sig b (k+1)).1.nic.dev
    rw [runWith_succ]
    generalize runWith e sig b k = r at ih dma ⊢
    obtain ⟨z,prev⟩ := r
    apply past_step e (raiseSignal (sig k) z) prev _ dma
    rw [(raised_fields _ _).1]
    exact ih

end Kernel.Proofs.Direct.DmaRun
