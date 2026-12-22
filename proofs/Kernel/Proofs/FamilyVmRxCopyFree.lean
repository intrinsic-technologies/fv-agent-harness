import Kernel.Proofs.RunService
import Kernel.Proofs.RunServiceOwners

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {P : History} {h : Nat} {live : List RxCompletion} {c : RxCompletion}

private theorem Before.ordinaryEvent (pre : Before d s) (ev : MmioWriteEvent)
    (safe : ev.offset ≠ Reg.devCtl ∧ ev.offset ≠ Reg.rxSqDb) :
    Before d (handle s ev) := by
  have ack : Before d (setReg s ev.offset sentinel.toNat) :=
    pre.scalar _ _ _ (c := .other) trivial
  simp only [handle,beq_iff_eq,ite_eq_right safe.1,ite_eq_right safe.2]
  repeat' first
    | with_reducible exact ack
    | with_reducible apply Before.branch
    | with_reducible apply Before.ctrl
    | rfl
    | split

theorem Ring.midFree (inv : Ring P h live d n) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (events : ∀ ev ∈ barEvents cfg m, ev.offset ≠ Reg.devCtl ∧ ev.offset ≠ Reg.rxSqDb)
    (used : c ∈ live) (i : Ena.Input) :
    (applyBar0Writes cfg d m i).nic.rxPoolHasId c.id = false := by
  have pre : Before d ((barEvents cfg m).foldl handle (beginStep cfg d m)) := by
    apply List.foldlRecOn (motive := Before d) _ _ (Before.init cfg d m)
    exact fun _ prior ev hit => prior.ordinaryEvent ev (events _ hit)
  have deferred := (pre.control i).finish dma i inv.rxReady
  have done := (deferred.repair [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).transmit i
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨entry,mem,eq⟩ := List.any_eq_true.mp hit
  exact inv.disjoint (List.mem_append_left _ used)
    (List.mem_map.mpr ⟨entry,done.progress.subset mem,beq_iff_eq.mp eq⟩)

end Kernel.Proofs.Direct.RunService
