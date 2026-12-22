import Kernel.Proofs.DmaRunAdminHead
import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunHistory
import Kernel.Proofs.DmaRunTxStable
import Kernel.Proofs.FlowCertEventControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {k : Nat} {t : BusCpu} {i : Fin 16} {I : Invariant}

theorem History.user_head_at (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (empty : (obsWith e sig b k).mmioWrites = []) :
    (traceWith e sig b k).nic.dev.adminHead ≤ (traceWith e sig b (k+1)).nic.dev.adminHead := by
  let a := steppedWith e sig b k
  let i := e.nicInput a.stepNum
  let m := t.external.ram
  let s := beginStep a.nic.cfg a.nic.dev m
  let u := NicBar.adminPhase s i
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let pre := prepareService a.nic.cfg a.nic.dev m i []
  let io := applyBar0Writes a.nic.cfg a.nic.dev m i
  have eq : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  rw [events_at step] at empty
  have quiet : barEvents a.nic.cfg m = [] := by rw [eq]; exact empty
  have read : s.nic.ctrl.readRequest = none := by
    change a.nic.dev.ctrl.readRequest = none
    rw [eq,h.read]
  have rd : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,read]
  have start : a.nic.dev.adminHead ≤ u.nic.adminHead := by
    simp only [u,NicBar.adminPhase]
    split
    · rename_i tail _
      split
      · rcases notify_growth (withCtrl s {s.nic.ctrl with adminTail := none}) i tail with same | lt
        · rw [same]
          exact Nat.le_refl _
        · exact Nat.le_of_lt lt
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  have control : ctl.nic.adminHead = u.nic.adminHead := by
    unfold ctl
    rw [NicBar.control_split,rd]
    have same := congrArg Ena.Device.adminHead (FlowCert.eventSuffix_nic u i)
    exact same
  have receive : rx.nic.adminHead = ctl.nic.adminHead := by
    have same := congrArg Ena.Device.adminHead (finish_receive ctl i).dev.same
    exact same
  have repair : pre.nic = rx.nic :=
    (repaired rx [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have tx : io.nic.adminHead = pre.nic.adminHead := by
    unfold io applyBar0Writes
    rw [quiet]
    have same := congrArg Ena.Device.adminHead (tx_stable pre (config hb sig k).1 i)
    exact same
  have out := async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i
  have last : (traceWith e sig b (k+1)).nic.dev.adminHead = io.nic.adminHead := by
    rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).1]
    have same := congrArg Ena.Device.adminHead out.same
    exact same
  rw [last,tx,repair,receive,control,← eq]
  exact start

end Kernel.Proofs.Direct.DmaRun
