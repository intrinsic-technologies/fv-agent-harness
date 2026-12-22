import Kernel.Proofs.RunGuardPhysicalTeardownWedgeAdmin
import Kernel.Proofs.DmaRunAsyncFrame
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunServiceTargets

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}

namespace WedgeSafe

private theorem clear (s : Kernel.Proofs.Checked.Ena.Step cfg m) (offs : List Nat) :
    (offs.foldl (fun a off => setReg a off 0) s).nic = s.nic := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = s.nic) _ _ rfl
  intro a h off _
  rw [setReg,RunService.field_nic,h]

private theorem reset_event (h : WedgeSafe s.nic) (v : Nat) : WedgeSafe (reset s v).nic := by
  simp only [reset]
  split
  · rw [setReg,RunService.field_nic,clear]
    split <;> exact .inl rfl
  split
  · rw [setReg,RunService.field_nic]
    split <;> exact .inl rfl
  · exact h

private theorem posted (h : WedgeSafe s.nic) (v : Nat) : WedgeSafe (ioNotify s false v).nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  split
  · rename_i q eq
    have prev : s.nic.rx = some q := eq
    have kept (n : Nat) : WedgeSafe {s.nic with rx := some {q with posted := n}} := by
      rcases h with ok | tx | ⟨r,hr,off⟩
      · exact .inl ok
      · exact .inr (.inl tx)
      · obtain rfl := Option.some.inj (prev.symm.trans hr)
        exact .inr (.inr ⟨_,rfl,off⟩)
    repeat' first | with_reducible exact h | exact kept _ | split
  · exact h

private theorem event (h : WedgeSafe s.nic) (x : MmioWriteEvent) :
    WedgeSafe (handle s x).nic := by
  have armed : WedgeSafe (setReg s x.offset sentinel.toNat).nic := by
    rw [setReg,RunService.field_nic]
    exact h
  simp only [handle]
  split
  · exact armed.reset_event _
  repeat' first | with_reducible exact armed | with_reducible exact armed.posted _ | split
  all_goals exact armed

private theorem read (h : WedgeSafe s.nic) (i : Ena.Input) :
    WedgeSafe (NicBar.readPhase s i).nic := by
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

private theorem dispatch (h : WedgeSafe s.nic) (i : Ena.Input) :
    WedgeSafe (NicBar.adminPhase s i).nic := by
  simp only [NicBar.adminPhase]
  split
  · split
    · exact notify (s := withCtrl s {s.nic.ctrl with adminTail := none}) h i _
    · exact h
  · exact h

private theorem events (h : WedgeSafe s.nic) (i : Ena.Input) :
    WedgeSafe (NicBar.eventSuffix s i).nic := by
  have offer : WedgeSafe (NicBar.offerEvent s i).nic := by
    simp only [NicBar.offerEvent]
    repeat' split
    all_goals exact h
  unfold NicBar.eventSuffix
  rcases DmaRun.send_effect (NicBar.offerEvent s i) i with same | ⟨_,_,same⟩
  · rw [same]; exact offer
  · rw [same]; exact offer

theorem control (h : WedgeSafe s.nic) (i : Ena.Input) :
    WedgeSafe (serviceControl s i).nic := by
  rw [NicBar.control_split]
  exact ((h.read i).dispatch i).events i

private theorem rx (h : WedgeSafe d) (r : DmaRun.RxFrame d z) : WedgeSafe z := by
  rcases h with ok | tx | ⟨q,hq,off⟩
  · exact .inl ((congrArg (fun a => a.ctrl.wedged) r.same).trans ok)
  · have eq := congrArg Ena.Device.tx r.same
    change z.tx = d.tx at eq
    exact .inr (.inl (eq.symm ▸ tx))
  · obtain ⟨n,next⟩ := r.queue q hq
    exact .inr (.inr ⟨_,next,off⟩)

private theorem fetch_one (h : WedgeSafe s.nic) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => WedgeSafe t.nic) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q eq
  apply Upon.input
  rintro ⟨id,frame⟩ _
  apply Upon.some
  rcases h with ok | ⟨r,hr,off⟩ | rx
  · exact .inl ok
  · obtain rfl := Option.some.inj (eq.symm.trans hr)
    exact .inr (.inl ⟨_,rfl,off⟩)
  · exact .inr (.inr rx)

private theorem transmit (h : WedgeSafe s.nic) (v : Nat) :
    WedgeSafe (ioNotify s true v).nic := by
  simp only [ioNotify,Id.run,pure,ite_true]
  split
  · split
    · exact h
    split
    · exact Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => WedgeSafe t.nic)
        (fun _ ht => fetch_one ht) h _
    · exact h
  · exact h

private theorem tx (h : WedgeSafe s.nic) (i : Ena.Input) : WedgeSafe (serviceTx s i).nic := by
  have pre : WedgeSafe (DmaRun.fetch s i).nic := by
    dsimp only [DmaRun.fetch]
    split
    · exact h
    split
    · exact transmit (s := withCtrl s {s.nic.ctrl with txTail := none}) h _
    · exact h
  change WedgeSafe (completeTx (DmaRun.fetch s i) i.txReady).nic
  rcases DmaRun.completion_state (DmaRun.fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩
  · rw [eq]; exact pre
  · rw [eq]; exact pre

theorem service (h : WedgeSafe d) (cfg : Ena.Config) (m : Ram) (i : Ena.Input)
    (f : Option ByteArray) :
    let io := applyBar0Writes cfg d m i
    WedgeSafe (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic := by
  let s := DmaRun.captureStep cfg d m
  let ctl := serviceControl s i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have start : WedgeSafe s.nic := by
    apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => WedgeSafe t.nic) _ _ h
    exact fun _ ht x _ => ht.event x
  have ready : WedgeSafe pre.nic := by
    have fix : pre.nic = (finishRx ctl i).nic :=
      (DmaRun.repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
    rw [fix]
    exact (start.control i).rx (DmaRun.finish_receive ctl i).dev
  have out : WedgeSafe io.nic := ready.tx i
  exact out.rx (DmaRun.async_frame cfg io.nic io.ram f i)

private theorem step (e : PlatformEnv) (x : PlatformState) (prev : List StepObs)
    (h : WedgeSafe x.nic.dev) :
    WedgeSafe (match Kernel.Proofs.Checked.Platform.step e x with
    | .next z o => (z,prev ++ [o])
    | .halted z => (z,prev)
    | .failed _ z => (z,prev)).1.nic.dev := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  unfold Kernel.Proofs.Checked.Platform.step
  generalize cpuStep e x = r
  rcases r with ⟨_ | (t | ⟨_ | _,_⟩ | _),_⟩
  · exact h
  · exact h.service x.nic.cfg t.external (e.nicInput x.stepNum) (e.rxFrames x.stepNum)
  all_goals exact h

variable [Kernel.Proofs.NetworkConfig]

theorem reached {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    (hb : Booted pin w e b) (sig : SignalSchedule) (k : Nat) :
    WedgeSafe (traceWith e sig b k).nic.dev := by
  induction k with
  | zero =>
    change WedgeSafe b.nic.dev
    rw [(Service.boot hb).idle]
    exact .inl rfl
  | succ k ih =>
    change WedgeSafe (runWith e sig b k).1.nic.dev at ih
    change WedgeSafe (runWith e sig b (k+1)).1.nic.dev
    rw [runWith_succ]
    generalize runWith e sig b k = r at ih ⊢
    obtain ⟨z,prev⟩ := r
    apply step e (raiseSignal (sig k) z) prev
    rw [(raised_fields _ _).1]
    exact ih

end WedgeSafe
end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
