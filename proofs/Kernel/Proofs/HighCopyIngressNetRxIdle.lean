import Kernel.Proofs.HighCopyIngressNetRxClear
import Kernel.Proofs.EgressRunDebt
import Kernel.Proofs.EgressRunBar
import Kernel.Proofs.DmaRunHistory
import Kernel.Proofs.DmaRunTxStable

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open Direct.EgressRun (captured prepared)
open scoped Kernel.Proofs.Direct.Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem RxIdle.online (up : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k))
    (history : DmaRun.History (traceWith e sig b) (obsWith e sig b) k)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k)) :
    RxIdle (traceWith e sig b k).nic.dev := by
  refine ⟨⟨?_,?_⟩,history.read,?_,history.groups⟩
  · rcases DmaRun.pending_or_fetched debt.valid with empty | ⟨_,_,hit⟩
    · exact empty
    obtain ⟨_,_,_,_,_,_,_,off,_⟩ := debt.fetched hit
    exact (up off).elim
  · intro t live
    rcases DmaRun.debt_at_tail debt.valid live with ⟨_,zero⟩ | ⟨_,_,_,u⟩
    · exact zero
    obtain ⟨_,prior,_⟩ := debt.unfetched u.owed
    exact (up prior.2.1).elim
  · cases eq : (traceWith e sig b k).nic.dev.ctrl.adminTail with
    | none => rfl
    | some t =>
      obtain ⟨_,owed,_⟩ := history.admin t eq
      exact (up owed.1).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem RxIdle.service (old : RxIdle d) (i : Ena.Input) (f : Option ByteArray)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (events : ∀ u ∈ barEvents cfg m, u.offset = Reg.rxSqDb) :
    let io := applyBar0Writes cfg d m i
    RxIdle (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic ∧ io.txFrames = [] := by
  let io := applyBar0Writes cfg d m i
  let t := prepared cfg d m i
  have same := (old.beforeFetch i events).2
  obtain ⟨clear,silent⟩ := (old.toRxClear.view same).service (s := t) i
  let a := captured cfg d m
  let b := serviceControl a i
  let view := fun x : Ena.Device => (x.ctrl.readRequest,x.ctrl.adminTail,x.ctrl.groups)
  have before : view a.nic = view d := by
    have cut := DmaRun.data_doors (beginStep cfg d m) _ (fun u hu => .inr (events u hu))
    have eq := congrArg view cut
    exact eq
  have read : a.nic.ctrl.readRequest = none := (congrArg Prod.fst before).trans old.read
  have admin : a.nic.ctrl.adminTail = none := (congrArg (fun x => x.2.1) before).trans old.admin
  have groups : a.nic.ctrl.groups = 0 := (congrArg (fun x => x.2.2) before).trans old.groups
  have ctl : view b.nic = view a.nic := by
    change view (serviceControl a i).nic = _
    rcases DmaRun.quiet_control a i read admin (.inl groups) with eq | ⟨_,_,eq⟩ <;>
      rw [eq] <;> rfl
  have repaired : t.nic = (finishRx b i).nic :=
    (DmaRun.repaired (finishRx b i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have mid : view t.nic = view b.nic := by
    rw [repaired]
    have eq := congrArg view (DmaRun.finish_receive b i).dev.same
    exact eq
  have tx : view io.nic = view t.nic := by
    have eq := congrArg view (DmaRun.tx_stable t dma i)
    exact eq
  have rest := DmaRun.async_frame cfg io.nic io.ram f i
  have final : view (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic = view d :=
    (congrArg view rest.same).trans (tx.trans (mid.trans (ctl.trans before)))
  refine ⟨⟨clear.view (EgressRun.rx_view rest),(congrArg Prod.fst final).trans old.read,
    (congrArg (fun x => x.2.1) final).trans old.admin,
    (congrArg (fun x => x.2.2) final).trans old.groups⟩,?_⟩
  change (serviceTx t i).txFrames.reverse = []
  rw [silent]
  exact congrArg List.reverse (EgressRun.prepare_frames ..)

omit [Kernel.Proofs.NetworkConfig] in
theorem RxIdle.edge (old : RxIdle a.nic.dev) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k a c o) (events : ∀ u ∈ o.mmioWrites, u.offset = Reg.rxSqDb) :
    RxIdle c.nic.dev ∧ o.txFrames = [] := by
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp edge
  let x := raiseSignal (sig k) a
  have eq : x.nic = a.nic := (raised_fields _ _).1
  have current : RxIdle x.nic.dev := by rw [eq]; exact old
  exact current.service (cfg := x.nic.cfg) (m := t.external.ram) (e.nicInput x.stepNum)
    (e.rxFrames x.stepNum) (by rw [eq,dma]) events

end Kernel.Proofs.Direct.SlotModel.NetRow
