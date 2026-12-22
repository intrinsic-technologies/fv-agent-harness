import Kernel.Proofs.NicBarControlWords

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped Service
open Service.Shadow (Stage Rest)
open NicBar (ConfigBytes OtherWord AdminRegs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {off : Nat} {d : Ena.Device} {p : Addr}

theorem config_rest (cfg : Ena.Config) (hp : ConfigBytes p) : Rest cfg p := by
  unfold ConfigBytes Window at hp
  constructor
  · unfold Ena.Config.bar0Range
    rw [Service.bar_base]
    change 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000
    omega
  · rw [Service.Shadow.in_tail,Service.bar_base]
    change ¬ (0xa8000030 ≤ p.toNat ∧ p.toNat < 0xa8000034)
    omega

theorem trigger_other (hit : off ∈ triggers) : OtherWord off := by
  have all : ∀ k ∈ triggers, OtherWord k := by unfold OtherWord; decide
  exact all off hit

private theorem handle_config (s : Kernel.Proofs.Checked.Ena.Step cfg m) (x : MmioWriteEvent)
    (hit : x.offset ∈ triggers) (ok : x.offset ≠ Reg.devCtl) :
    Frame ConfigBytes s.ram (handle s x).ram := by
  let a := setReg s x.offset sentinel.toNat
  have after : Stage a (handle s x) := by
    simp only [handle,beq_iff_eq,ite_eq_right ok]
    repeat' first
      | with_reducible exact Stage.refl a
      | with_reducible exact (Stage.refl a).ctrl _
      | with_reducible exact (Stage.refl a).notify _ _
      | with_reducible apply Stage.branch
      | split
  exact ((NicBar.control_write s sentinel.toNat (trigger_other hit)).mono
    (fun _ => Or.inl)).trans (after.bar.mono fun _ hp => (config_rest cfg hp).1)

def captured (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :=
  (barEvents cfg m).foldl handle (beginStep cfg d m)

theorem capture_config (d : Ena.Device)
    (safe : ∀ x ∈ barEvents cfg m, x.offset ≠ Reg.devCtl) :
    Frame ConfigBytes m (captured cfg d m).ram := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => Frame ConfigBytes m t.ram)
    _ _ (.refl _)
  intro s h x hx
  have hit : x.offset ∈ triggers := by
    obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp hx
    rw [Service.Shadow.captured_at eq]
    exact hk
  exact h.trans (handle_config s x hit (safe x hx))

private theorem repair_config (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let t := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl Service.Shadow.repair s
    Frame ConfigBytes s.ram t.ram := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => Frame ConfigBytes s.ram t.ram)
    _ _ (.refl _)
  intro t prev off mem
  have words : ∀ k ∈ [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail], OtherWord k :=
    by unfold OtherWord; decide
  exact prev.trans ((NicBar.control_repair t (words off mem)).mono fun _ => Or.inl)

theorem service_config (d : Ena.Device) (i : Ena.Input) (f : Option ByteArray)
    (safe : ∀ x ∈ barEvents cfg m, x.offset ≠ Reg.devCtl) :
    let io := applyBar0Writes cfg d m i
    Frame ConfigBytes m (deliverAsyncRx cfg io.nic io.ram f i).ram := by
  let a := captured cfg d m
  let rx := finishRx (serviceControl a i) i
  let z := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have start : Frame ConfigBytes m a.ram := capture_config d safe
  have ctl : Frame ConfigBytes a.ram rx.ram :=
    (Service.Shadow.deferred a i).bar.mono fun _ hp => config_rest cfg hp
  have tx : Frame ConfigBytes z.ram io.ram :=
    ((Stage.refl z).tx i).bar.mono fun _ hp => (config_rest cfg hp).1
  have last := Service.Shadow.autonomous cfg io.nic io.ram f i
  exact (((start.trans ctl).trans (repair_config rx)).trans tx).trans
    (last.bar.mono fun _ hp => (config_rest cfg hp).1)

def Registered (x : PlatformState) : Prop := AdminRegs x.nic.cfg x.cpu.external

def RegisterStep (e : PlatformEnv) (sig : SignalSchedule) : Check := fun k x _ o =>
  (∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.devCtl) ∧
    ∃ r, retiredMemory e (raiseSignal (sig k) x) = some r ∧ Frame ConfigBytes x.cpu.external r

variable {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat} {x y : PlatformState}
  {o : StepObs} {K : Check}

theorem RegisterStep.cpu (checked : RegisterStep e sig k x y o) {r : Ram}
    (retired : retiredMemory e (raiseSignal (sig k) x) = some r) :
    Frame ConfigBytes x.cpu.external r := by
  obtain ⟨u,ret,frame⟩ := checked.2
  rw [Option.some.inj (retired.symm.trans ret)]
  exact frame

theorem RegisterStep.frame (checked : RegisterStep e sig k x y o) (step : Edge e sig k x y o) :
    Frame ConfigBytes x.cpu.external y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  let a := raiseSignal (sig k) x
  exact (checked.cpu bus.ram).trans
    (service_config a.nic.dev (e.nicInput a.stepNum) (e.rxFrames a.stepNum) checked.1)

theorem Registered.edge (h : Registered x) (step : Edge e sig k x y o)
    (checked : RegisterStep e sig k x y o) : Registered y := by
  unfold Registered
  rw [step.timing.2.2.1]
  exact AdminRegs.keep h (checked.frame step)

theorem Registered.through (h : Registered x) (path : Span e sig K k x j y)
    (checked : ∀ {l a b r}, K l a b r → RegisterStep e sig l a b r) : Registered y :=
  path.fold (fun _ z => Registered z) h (fun _ _ _ _ pre edge ok => pre.edge edge (checked ok))

end Kernel.Proofs.Direct.EgressRun

namespace Kernel.Proofs.Direct.NicBar
open Kernel.Spec.Platform Kernel.Spec.Execution EgressRun
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat} {x y : PlatformState}
  {o : StepObs} {K : Check}

theorem AenqRegs.edge (h : AenqRegs x.nic.cfg x.cpu.external) (step : Edge e sig k x y o)
    (checked : RegisterStep e sig k x y o) : AenqRegs y.nic.cfg y.cpu.external := by
  rw [step.timing.2.2.1]
  exact h.keep (checked.frame step)

end Kernel.Proofs.Direct.NicBar
