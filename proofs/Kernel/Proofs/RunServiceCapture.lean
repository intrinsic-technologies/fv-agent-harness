import Kernel.Proofs.RunServiceIo
import Kernel.Proofs.RunServiceRunning
import Kernel.Proofs.RunServicePosted

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Execution
open scoped Service
open Service.Shadow (Upon Stage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
openEnaInternals

variable {cfg : Ena.Config} {d z : Ena.Device} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {head : Nat} {i : Ena.Input} {v : BitVec 32} {P : History} {h r : Nat}
  {live : List RxCompletion}

private structure Queued (head : Nat) (n : Ram) (d : Ena.Device) : Prop where
  same : d.adminHead = head
  read : d.ctrl.readRequest = none
  command : ∀ tail, d.ctrl.adminTail = some tail → CommandAt head n tail

private theorem Queued.notify (a : Queued head n s.nic) (value : Nat) :
    Queued head n (ioNotify s false value).nic := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' split
  all_goals exact ⟨a.same,a.read,a.command⟩

private theorem Queued.handleEvent (a : Queued head n s.nic) (x : MmioWriteEvent)
    (reset : x.offset ≠ Reg.devCtl) (read : x.offset ≠ Reg.mmioRead)
    (publish : x.offset = Reg.aqDb → CommandAt head n x.value.toNat) :
    Queued head n (handle s x).nic := by
  let t := setReg s x.offset sentinel.toNat
  have pre : Queued head n t.nic := by
    simp only [t,setReg,field_nic]
    exact a
  have issue (eq : x.offset = Reg.aqDb) :
      Queued head n (withCtrl t {t.nic.ctrl with adminTail := some x.value.toNat}).nic := by
    refine ⟨pre.same,pre.read,?_⟩
    intro tail ht
    change some x.value.toNat = some tail at ht
    cases Option.some.inj ht
    exact publish eq
  simp only [handle,beq_iff_eq,ite_eq_right reset,ite_eq_right read]
  repeat' first
    | with_reducible exact pre
    | with_reducible apply issue
    | with_reducible exact pre.notify _
    | assumption
    | split
  all_goals exact ⟨pre.same,pre.read,pre.command⟩

theorem Programmed.capture (a : Programmed cfg d m)
    (reset : ∀ x ∈ barEvents cfg m, x.offset ≠ Reg.devCtl)
    (read : ∀ x ∈ barEvents cfg m, x.offset ≠ Reg.mmioRead)
    (publish : ∀ x ∈ barEvents cfg m, x.offset = Reg.aqDb →
      CommandAt d.adminHead m x.value.toNat) :
    Programmed cfg (handled cfg d m).nic (handled cfg d m).ram := by
  have ctrl : Queued d.adminHead m (handled cfg d m).nic := by
    apply List.foldlRecOn (motive := fun s : Kernel.Proofs.Checked.Ena.Step cfg m => Queued d.adminHead m s.nic)
      _ _ ⟨rfl,a.read,a.command⟩
    intro t pre x hx
    exact pre.handleEvent x (reset x hx) (read x hx) (publish x hx)
  have regs := EgressRun.capture_config d reset
  refine ⟨a.admin.keep regs,a.aenq.keep regs,a.tx.capture cfg m reset,ctrl.read,?_⟩
  intro tail hit
  rw [ctrl.same]
  exact (ctrl.command tail hit).frame
    ((DmaRun.capture_inputs cfg d m).2.mono fun _ hp => .inl hp)

theorem Programmed.rxDoor (a : Programmed cfg d m) (idle : barEvents cfg m = [])
    (v : BitVec 32) :
    let z := handled cfg d (NicBar.store m Reg.rxSqDb v)
    Programmed cfg z.nic z.ram := by
  let u := NicBar.store m Reg.rxSqDb v
  have fr : Frame NicBar.ControlMem m u := NicBar.control_store m v (by unfold NicBar.OtherWord; decide)
  have before : Programmed cfg d u :=
    a.frame (fr.mono fun _ hp => .inl hp)
      (fun _ => (store_dma m (off := Reg.rxSqDb) (by decide) v).mono fun _ hp => aq_dma hp)
  have only : ∀ x ∈ barEvents cfg u, x.offset = Reg.rxSqDb := by
    unfold u
    rw [NicBar.events_store idle (by decide)]
    intro x hit
    split at hit
    · contradiction
    · rw [List.mem_singleton.mp hit]
  apply before.capture
  · intro x hx
    rw [only x hx]
    decide
  · intro x hx
    rw [only x hx]
    decide
  · intro x hx bad
    rw [only x hx] at bad
    contradiction

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k : Nat} {t : BusCpu} {o : StepObs}

theorem Running.capture (a : Running e sig b k h live x) (edge : Edge e sig k x y o)
    (bus : BusStep e (raiseSignal (sig k) x) t) (safe : Preserves e sig k x y o) :
    let z := handled x.nic.cfg x.nic.dev t.external.ram
    Programmed x.nic.cfg z.nic z.ram := by
  have eq : barEvents x.nic.cfg t.external.ram = o.mmioWrites := by
    have recorded := (PlatformStepResult.next.inj (bus.retire.symm.trans edge)).2
    rw [← recorded]
    change _ = barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram
    rw [(raised_fields _ _).1]
  apply (a.programmed.frame (safe.register.cpu bus.ram)
    (fun busy => safe.pending busy _ bus.ram)).capture
  · rw [eq]
    exact safe.register.1
  · rw [eq]
    exact safe.read
  · rw [eq]
    exact fun u hu hit => safe.publish u hu hit _ bus.ram

private theorem Queued.submitOne (a : Queued head n s.nic) :
    Upon (fun u : Kernel.Proofs.Checked.Ena.Step cfg m => Queued head n u.nic) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨_,_⟩ _
  exact .some ⟨a.same,a.read,a.command⟩

private theorem Queued.transmit (a : Queued head n s.nic) (i : Ena.Input) :
    Queued head n (serviceTx s i).nic := by
  have pre : Queued head n (DmaRun.fetch s i).nic := by
    dsimp only [DmaRun.fetch]
    split
    · exact a
    split
    · simp only [ioNotify,Id.run,pure,ite_true]
      split
      · split
        · exact ⟨a.same,a.read,a.command⟩
        split
        · exact Upon.loop (a := withCtrl s {s.nic.ctrl with txTail := none})
            (P := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => Queued head n u.nic)
            (fun _ p => submitOne p) ⟨a.same,a.read,a.command⟩ _
        · exact ⟨a.same,a.read,a.command⟩
      · exact ⟨a.same,a.read,a.command⟩
    · exact a
  change Queued head n (completeTx (DmaRun.fetch s i) i.txReady).nic
  rcases DmaRun.completion_state (DmaRun.fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩ <;>
    rw [eq] <;> exact ⟨pre.same,pre.read,pre.command⟩

private theorem Queued.io (a : Queued head n (serviceControl (handled cfg d m) i).nic) :
    Queued head n (applyBar0Writes cfg d m i).nic := by
  let ctl := serviceControl (handled cfg d m) i
  have core : Queued head n (DmaRun.core ctl.nic) := ⟨a.same,a.read,a.command⟩
  rw [← (DmaRun.finish_receive ctl i).dev.same] at core
  have fixed : (prepareService cfg d m i (barEvents cfg m)).nic = (finishRx ctl i).nic :=
    (DmaRun.repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  apply Queued.transmit (s := prepareService cfg d m i (barEvents cfg m))
  rw [fixed]
  exact ⟨core.same,core.read,core.command⟩

private theorem repairRegisters (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let u := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl Service.Shadow.repair s
    Frame NicBar.ConfigBytes s.ram u.ram := by
  apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => Frame NicBar.ConfigBytes s.ram u.ram)
    _ _ (.refl _)
  intro t pre off mem
  have words : ∀ j ∈ [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail], NicBar.OtherWord j :=
    by unfold NicBar.OtherWord; decide
  exact pre.trans ((NicBar.control_repair t (words off mem)).mono fun _ => Or.inl)

private theorem serviceRegisters (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (i : Ena.Input) (f : Option ByteArray) :
    let io := applyBar0Writes cfg d m i
    Frame NicBar.ConfigBytes (handled cfg d m).ram (deliverAsyncRx cfg io.nic io.ram f i).ram := by
  let a := handled cfg d m
  let rx := finishRx (serviceControl a i) i
  let t := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have ctl : Frame NicBar.ConfigBytes a.ram rx.ram :=
    (Service.Shadow.deferred a i).bar.mono fun _ hp => EgressRun.config_rest cfg hp
  have tx : Frame NicBar.ConfigBytes t.ram io.ram :=
    ((Stage.refl t).tx i).bar.mono fun _ hp => (EgressRun.config_rest cfg hp).1
  have last := Service.Shadow.autonomous cfg io.nic io.ram f i
  exact ((ctl.trans (repairRegisters rx)).trans tx).trans
    (last.bar.mono fun _ hp => (EgressRun.config_rest cfg hp).1)

theorem Programmed.afterService (a : Programmed cfg (handled cfg d m).nic (handled cfg d m).ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (ids : RxId (handled cfg d m).nic) (targets : DmaRun.ServiceTargets cfg d m i) :
    let io := applyBar0Writes cfg d m i
    let rx := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    Programmed cfg rx.nic rx.ram := by
  let u := handled cfg d m
  let c := serviceControl u i
  let io := applyBar0Writes cfg d m i
  let rx := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
  have guard : ControlSafe u i := a.control ids i
  have head : Queued c.nic.adminHead u.ram c.nic :=
    ⟨rfl,guard.post.effect.read.trans a.read,guard.post.command a.command⟩
  have done : Queued c.nic.adminHead u.ram io.nic := head.io
  have changed := (async cfg io.nic io.ram f i).other
  rw [← changed] at done
  have final : Queued c.nic.adminHead u.ram rx.nic := ⟨done.same,done.read,done.command⟩
  have regs := serviceRegisters cfg d m i f
  have tx : EgressRun.TxProgrammed io.nic :=
    EgressRun.TxProgrammed.io (d := d) guard.programmedTx
  refine ⟨a.admin.keep regs,a.aenq.keep regs,tx.async cfg io.ram f i,final.read,?_⟩
  intro tail hit
  change CommandAt rx.nic.adminHead rx.ram tail
  rw [final.same]
  apply (final.command tail hit).frame
  intro p hp
  exact ((DmaRun.service_inputs dma targets f).2 p (.inl hp)).trans
    ((DmaRun.capture_inputs cfg d m).2 p (.inl hp)).symm

theorem Owned.service (start : Owned P h live r (handled cfg d m))
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (programmed : Programmed cfg (handled cfg d m).nic (handled cfg d m).ram) :
    let io := applyBar0Writes cfg d m i
    let rx := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    Programmed cfg rx.nic rx.ram :=
  programmed.afterService dma i f start.ring.rxReady.cqId (start.targets dma i programmed)

end Kernel.Proofs.Direct.RunService
