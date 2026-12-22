import Kernel.Proofs.RunServicePreserves
import Kernel.Proofs.DmaRunServiceTargets
import Kernel.Proofs.RunServiceAdmin

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h r : Nat} {live : List RxCompletion} {P : History} {d : Ena.Device}

theorem Stable.event (a : Stable s t) (e : MmioWriteEvent) (trigger : e.offset ∈ triggers)
    (safe : e.offset ≠ Reg.devCtl ∧ e.offset ≠ Reg.rxSqDb) : Stable s (handle t e) := by
  have acknowledged := a.reg sentinel.toNat (Service.Shadow.trigger_bound trigger).1
  simp only [handle,beq_iff_eq,ite_eq_right safe.1,ite_eq_right safe.2]
  repeat' first
    | with_reducible exact acknowledged
    | with_reducible apply Stable.branch
    | with_reducible apply Stable.ctrl
    | rfl
    | exact id
    | split

theorem ordinary (d : Ena.Device) (events : Ordinary (barEvents cfg m)) :
    Stable (beginStep cfg d m) (handled cfg d m) := by
  unfold handled
  apply List.foldlRecOn (motive := Stable (beginStep cfg d m)) _ _ (.refl _)
  intro t prev e mem
  apply prev.event e _ (events e mem)
  obtain ⟨k,hk,cap⟩ := List.mem_filterMap.mp mem
  rw [Service.Shadow.captured_at cap]
  exact hk

theorem Enabled.finish (a : Enabled s.nic) (i : Ena.Input) : Enabled (finishRx s i).nic := by
  simp only [finishRx]
  split
  · split
    · rw [cq_nic]
      exact a
    · exact a
  · exact a

theorem Enabled.asynchronous (a : Enabled d) (cfg : Ena.Config) (m : Ram) (f : Option ByteArray)
    (i : Ena.Input) : Enabled (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i).nic := by
  have eq := (async cfg d m f i).other
  exact ⟨(congrArg Ena.Device.resetting eq).trans a.1,
    (congrArg (fun x : Ena.Device => x.ctrl.rss) eq).trans a.2⟩

theorem Owned.stable (a : Owned P h live r s) (b : Stable s t) : Owned P h live r t := by
  obtain ⟨same,inv⟩ := b.applyRing a.ring
  exact ⟨inv,b.enabled a.enabled,same.trans a.count⟩

theorem Owned.safe (start : Owned P h live r (handled cfg d m)) (i : Ena.Input)
    (programmed : Programmed cfg (handled cfg d m).nic (handled cfg d m).ram) :
    IoSafe cfg d m i :=
  (Programmed.control (s := handled cfg d m) programmed start.ring.rxReady.cqId i).io

theorem Owned.targets (start : Owned P h live r (handled cfg d m))
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (i : Ena.Input)
    (programmed : Programmed cfg (handled cfg d m).nic (handled cfg d m).ram) :
    DmaRun.ServiceTargets cfg d m i := by
  have safe := (start.safe i programmed).control
  have after := start.stable ((Stable.refl _).control dma i safe)
  exact .ofControl dma safe.targets safe.programmedTx.geometry after.ring.programmed

theorem Owned.io (start : Owned P h live r (handled cfg d m))
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (i : Ena.Input) (safe : IoSafe cfg d m i) :
    ∃ tail, Owned P h (live ++ tail) r (applyBar0Writes cfg d m i) := by
  let u := serviceControl (handled cfg d m) i
  have before : Owned P h live r u := start.stable ((Stable.refl _).control dma i safe.control)
  obtain ⟨eq,tail,ring⟩ := Ring.finish (s := u) before.ring dma i
  have done : Owned P h (live ++ tail) r (finishRx u i) :=
    ⟨ring,Enabled.finish (s := u) before.enabled i,eq.trans before.count⟩
  have body := done.stable ((Stable.refl _).repair.transmit dma i safe.tx)
  exact ⟨tail,body.ring,body.enabled,body.count⟩

end Kernel.Proofs.Direct.RunService
