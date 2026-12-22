import Kernel.Proofs.DmaRunOpen
import Kernel.Proofs.DmaRunAdminTail
import Kernel.Proofs.DmaRunTxStable
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunAsyncFrame
import Kernel.Proofs.DmaRun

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
private theorem AdminOpen.reset_event (h : AdminOpen s.nic) (v : Nat) :
    AdminOpen (reset s v).nic := by
  simp only [reset]
  split
  · rw [setReg,RunService.field_nic,clear_regs]
    split <;> exact fun _ => rfl
  split
  · rw [setReg,RunService.field_nic]
    split <;> exact fun _ => rfl
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem AdminOpen.receive (h : AdminOpen s.nic) (v : Nat) :
    AdminOpen (ioNotify s false v).nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first | with_reducible exact h | split
  exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminOpen.event (h : AdminOpen s.nic) (x : MmioWriteEvent) :
    AdminOpen (handle s x).nic := by
  have armed : AdminOpen (setReg s x.offset sentinel.toNat).nic := by
    rw [setReg,RunService.field_nic]
    exact h
  simp only [handle]
  split
  · exact armed.reset_event _
  repeat' first | with_reducible exact armed | with_reducible exact armed.receive _ | split
  all_goals first
    | exact armed
    | rename_i accepted
      simp at accepted
      exact fun _ => accepted.1

omit [Kernel.Proofs.NetworkConfig] in
private theorem AdminOpen.read (h : AdminOpen s.nic) (i : Ena.Input) :
    AdminOpen (NicBar.readPhase s i).nic := by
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
private theorem AdminOpen.dispatch (h : AdminOpen s.nic) (i : Ena.Input) :
    AdminOpen (NicBar.adminPhase s i).nic := by
  simp only [NicBar.adminPhase]
  split
  · split
    · intro pending
      exact (pending (admin_tail _ _ _)).elim
    · exact h
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem AdminOpen.events (h : AdminOpen s.nic) (i : Ena.Input) :
    AdminOpen (NicBar.eventSuffix s i).nic := by
  have offer : AdminOpen (NicBar.offerEvent s i).nic := by
    simp only [NicBar.offerEvent]
    repeat' split
    all_goals exact h
  unfold NicBar.eventSuffix
  rcases send_effect (NicBar.offerEvent s i) i with same | ⟨_,_,same⟩
  · rw [same]; exact offer
  · rw [same]; exact offer

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminOpen.control (h : AdminOpen s.nic) (i : Ena.Input) :
    AdminOpen (serviceControl s i).nic := by
  rw [NicBar.control_split]
  exact ((h.read i).dispatch i).events i

omit [Kernel.Proofs.NetworkConfig] in
private theorem AdminOpen.receive_frame (h : AdminOpen d) (rx : RxFrame d z) : AdminOpen z := by
  change AdminOpen (core z)
  rw [rx.same]
  exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminOpen.service (h : AdminOpen d) (i : Ena.Input) (f : Option ByteArray)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (m : Ram) :
    let io := applyBar0Writes cfg d m i
    AdminOpen (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic := by
  let s := captureStep cfg d m
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have start : AdminOpen s.nic := by
    apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => AdminOpen t.nic) _ _ h
    exact fun _ ht x _ => ht.event x
  have after : AdminOpen rx.nic := (start.control i).receive_frame (finish_receive ctl i).dev
  have fix : pre.nic = rx.nic :=
    (repaired rx [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have out : AdminOpen io.nic := by
    change AdminOpen (nonTx (serviceTx pre i).nic)
    rw [tx_stable pre dma i,fix]
    exact after
  exact out.receive_frame (async_frame cfg io.nic io.ram f i)

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
private theorem open_step (e : PlatformEnv) (x : PlatformState) (prev : List StepObs)
    (h : AdminOpen x.nic.dev) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    AdminOpen (match Kernel.Proofs.Checked.Platform.step e x with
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

theorem admin_open_at (hb : Booted pin w e b) (sig : SignalSchedule) (k : Nat) :
    AdminOpen (traceWith e sig b k).nic.dev := by
  induction k with
  | zero =>
    change AdminOpen b.nic.dev
    rw [(Service.boot hb).idle]
    exact fun _ => rfl
  | succ k ih =>
    have dma := (config hb sig k).1
    change AdminOpen (runWith e sig b k).1.nic.dev at ih
    change (raiseSignal (sig k) (runWith e sig b k).1).nic.cfg.dma = c6iMetalLayout.nicDma at dma
    change AdminOpen (runWith e sig b (k+1)).1.nic.dev
    rw [runWith_succ]
    generalize runWith e sig b k = r at ih dma ⊢
    obtain ⟨z,prev⟩ := r
    apply open_step e (raiseSignal (sig k) z) prev _ dma
    rw [(raised_fields _ _).1]
    exact ih

end Kernel.Proofs.Direct.DmaRun
