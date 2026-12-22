import Kernel.Proofs.DmaRunKernel
import Kernel.Proofs.DmaRunPollIssue
import Kernel.Proofs.MacLogState

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {t : BusCpu} {m : Ram} {c : DestroyCommand} {d z : Ena.Device}

theorem bar_flag {off : Nat} (bound : off + 4 ≤ 0x2000) (v : BitVec 32) :
    ramReadU32 (NicBar.store m off v) MacLog.flag = ramReadU32 m MacLog.flag := by
  apply MacLog.flag_frame
  intro i
  have lo := (MacLog.flag_bss i).2
  apply memStore_getElem?_of_ne
  intro j hj eq
  have same := congrArg BitVec.toNat eq
  rw [← BitVec.ofNat_add,addr_nat (by omega)] at same
  omega

theorem progress_pending (h : Progress d z) (p : Pending c d)
    {tail : Nat} (live : z.ctrl.adminTail = some tail) : Pending c z := by
  have view := h.pending tail live
  have head := congrArg Ena.Device.adminHead view
  exact ⟨(congrArg (fun x => x.resetting) view).trans p.idle,
    (congrArg (fun x => x.resetFinished) view).trans p.finished,
    (congrArg (fun x => x.ctrl.disabled) view).trans p.disabled,
    (congrArg (fun x => x.ctrl.failed) view).trans p.clean,head.trans p.head,
    (congrArg (fun x => x.ctrl.adminTail) view).trans p.tail,
    (congrArg (fun x => x.ctrl.txSqDestroyed) view).trans p.sq,
    fun eq => (congrArg (fun x => x.ctrl.txCqDestroyed) view).trans (p.cq eq)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem History.destroy (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (armed : barEvents (traceWith e sig b k).nic.cfg (traceWith e sig b k).cpu.external = [])
    (ip : (traceWith e sig b k).cpu.RIP = 0x209e14)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (down : ramReadU32 (traceWith e sig b k).cpu.external 0x62a9d8 = 0)
    (empty : (traceWith e sig b k).nic.dev.ctrl.adminTail = none)
    (ready : Pending c (post (traceWith e sig b k).nic.dev c))
    (data : NetRun.Destroy.Bytes c (traceWith e sig b k).cpu.external)
    (write : t.external.ram = NicBar.store (traceWith e sig b k).cpu.external
      Reg.aqDb (BitVec.ofNat 32 (c.index + 1)))
    (prior : NoUserReply (traceWith e sig b) (obsWith e sig b) k)
    (current : let x := traceWith e sig b k
               LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) k c.index ∧
    History (traceWith e sig b) (obsWith e sig b) (k+1) ∧
    (traceWith e sig b k).nic.dev.adminHead ≤ (traceWith e sig b (k+1)).nic.dev.adminHead := by
  let d := (traceWith e sig b k).nic.dev
  have index : d.adminHead = c.index := ready.head
  have head : 11 ≤ d.adminHead := by rw [index]; cases c <;> decide
  have sq : c = .cq → d.ctrl.txSqDestroyed = true := by
    intro eq
    have same : d.ctrl.txSqDestroyed = (c == .cq) := ready.sq
    rw [same,eq]
    rfl
  have events : (obsWith e sig b k).mmioWrites = [bell c] :=
    NetRun.doorbell step armed (by decide : Reg.aqDb ∈ triggers) write (by cases c <;> decide)
  have all : ∀ x ∈ (obsWith e sig b k).mmioWrites, Door x := by
    rw [events]
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact .inr (.inr rfl)
  rw [events_at step] at events
  let x := traceWith e sig b k
  let a := captureStep x.nic.cfg d t.external.ram
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    unfold x
    rw [RunIngress.trace_cfg]
    exact (entry hb).dma
  have safe : ∀ ev ∈ barEvents x.nic.cfg t.external.ram, ev.offset ≠ Reg.devCtl := by
    rw [events]
    intro ev mem
    rw [List.mem_singleton.mp mem]
    exact show Reg.aqDb ≠ Reg.devCtl by decide
  have input : Frame InputByte x.cpu.external t.external.ram := by
    rw [write]
    exact NetRun.bar_preserves (by decide) _
  have reg : Frame NicBar.ConfigBytes x.cpu.external t.external.ram := by
    rw [write]
    exact (NicBar.control_store _ _ (EgressRun.trigger_other (off := Reg.aqDb) (by decide))).mono fun _ => Or.inl
  have captured : a.nic = d ∨ a.nic = post d c := by
    simp only [a,captureStep,x,events,List.foldl_cons,List.foldl_nil]
    cases wedge : d.ctrl.wedged with
    | false => exact .inr (admin_handle _ c ready.idle empty wedge)
    | true => exact .inl (admin_wedged _ c wedge)
  have launch : a.nic.ctrl.adminTail ≠ none → a.nic = post d c := by
    intro live
    exact captured.resolve_left (fun eq => live ((congrArg (fun v => v.ctrl.adminTail) eq).trans empty))
  have layout : LivePoll x.nic.cfg a.nic a.ram := by
    refine LivePoll.frame ?_ (capture_inputs x.nic.cfg d t.external.ram).2
      (EgressRun.capture_config d safe)
    rcases captured with same | issued
    · rw [same]
      exact current.frame input reg
    · rw [issued]
      exact (current.frame input reg).issued index (data.frame input)
  have pending : TeardownPending a := by
    intro tail live
    have issued := launch (by simp [live])
    have postReady : Pending c a.nic := by rw [issued]; exact ready
    have bytes := data.frame (input.trans (capture_inputs x.nic.cfg d t.external.ram).2)
    exact TeardownAt.ofOwed a dma layout.program.admin postReady.head
      (Option.some.inj (live.symm.trans postReady.tail)) (postReady.owed dma bytes)
      layout.program.tx.stopped
  have targets : let u := steppedWith e sig b k
                 ServiceTargets u.nic.cfg u.nic.dev t.external.ram (e.nicInput u.stepNum) := by
    let u := steppedWith e sig b k
    have hw := (layout.service (d := d) dma (e.nicInput u.stepNum) (e.rxFrames u.stepNum) safe).1
    dsimp only
    rw [show (steppedWith e sig b k).nic = x.nic from (raised_fields _ _).1]
    exact hw
  have fields : EventHeld d a.nic ∧ a.nic.ctrl.readRequest = none ∧
      a.nic.adminHead = d.adminHead := by
    rcases captured with same | same <;> rw [same] <;>
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.read,rfl⟩
  have run := runtime_at (z := a.nic) hb step fields.2.1 (fields.1.groups.trans h.groups)
    pending (show Doors x.nic.cfg d t.external.ram a.nic from rfl)
  have offline : ramReadU32 (traceWith e sig b (k+1)).cpu.external 0x62a9d8 = 0 := by
    rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).1]
    apply (online_flag (config hb sig k).1 e t).trans
    rw [write]
    exact (bar_flag (by decide : Reg.aqDb + 4 ≤ 0x2000) _).trans down
  have retained : ∀ tail, (traceWith e sig b (k+1)).nic.dev.ctrl.adminTail = some tail →
      Pending c (traceWith e sig b (k+1)).nic.dev := by
    intro tail live
    have old : a.nic.ctrl.adminTail = some tail :=
      (congrArg (fun v => v.ctrl.adminTail) (run.prog.pending tail live)).symm.trans live
    have issued := launch (by simp [old])
    exact progress_pending run.prog (by rw [issued]; exact ready) live
  obtain ⟨cmd,admin⟩ := NetRun.Destroy.published hb step armed ip priv down sq data write prior
    (fun tail live => ⟨retained tail live,offline,
      h.clear hb step all pending targets head tail live c⟩) targets
  exact ⟨cmd,h.finish hb step priv head all pending fields.1 run admin,
    Nat.le_trans (Nat.le_of_eq fields.2.2.symm) run.head⟩

end Kernel.Proofs.Direct.DmaRun
