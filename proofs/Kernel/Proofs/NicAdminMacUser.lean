import Kernel.Proofs.NicAdminMacOffline
import Kernel.Proofs.UserRunBind
import Kernel.Proofs.EgressRunMac
import Kernel.Proofs.RunMacDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b a : PlatformState} {i : Fin 16} {t : BusCpu}

structure Record (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  protect : MacLog.Protected (stores e sig b k)
  write : Action w (traceWith e sig b) (stores e sig b) k
  guard : Guard w (stores e sig b) k (traceWith e sig b k)
    (traceWith e sig b (k+1)) (obsWith e sig b k)
  after : MacLog.At w e sig b (k+1)

theorem Record.checked (hw : valid w) (hist : MacLog.At w e sig b k)
    (step : Checks w e sig b k) : Record w e sig b k :=
  ⟨step.protect,step.write,step.guard,step.advance hw hist⟩

def Continuing (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop :=
  Complete w (stores e sig b) k ∨
    (Stopped (traceWith e sig b k).nic.dev ∧
      ramReadU32 (traceWith e sig b k).cpu.external flag = 0)

theorem Continuing.adopted (ok : EgressRun.Adopted w e sig b k) :
    Continuing w e sig b k := .inl ok.complete

omit [Kernel.Proofs.NetworkConfig] in
theorem Continuing.advance (pre : Continuing w e sig b k)
    (step : Success e sig b k) (empty : (obsWith e sig b k).mmioWrites = [])
    (write : Action w (traceWith e sig b) (stores e sig b) k)
    (off : ramReadU32 (traceWith e sig b k).cpu.external flag = 0 →
      ramReadU32 (traceWith e sig b (k+1)).cpu.external flag = 0) :
    Guard w (stores e sig b) k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k) ∧ Continuing w e sig b (k+1) := by
  rcases pre with all | ⟨stopped,down⟩
  · exact ⟨.complete all,.inl fun j => write.keep (all j)⟩
  obtain ⟨next,quiet⟩ := stopped.edge step empty
  exact ⟨.inactive (RunMac.silentAt quiet quiet.before down)
    (RunMac.silentAt quiet quiet.after (off down)),.inr ⟨next,off down⟩⟩

theorem Continuing.kernel (pre : Continuing w e sig b k)
    (hw : valid w) (hist : MacLog.At w e sig b k)
    (cpu : RunMac.BeforeStore e (steppedWith e sig b k))
    (empty : (obsWith e sig b k).mmioWrites = []) :
    Checks w e sig b k ∧ Continuing w e sig b (k+1) := by
  have step : Success e sig b k := next_actual cpu.cpu.retires
  have same : ramReadU32 (traceWith e sig b (k+1)).cpu.external flag =
      ramReadU32 (traceWith e sig b k).cpu.external flag := by
    apply flag_frame
    intro j
    apply cpu.cpu.unchangedRead step hist.dma hist.bar _ (select.empty.mpr (cpu.skip.flag j))
    intro hit
    unfold NicMemory at hit
    rw [nic_addr hw] at hit
    have bounds := flag_bss j
    unfold inBSS at bounds
    change DeviceSafe (flagAddr j) at hit
    unfold DeviceSafe at hit
    omega
  have pair := pre.advance step empty (.empty cpu.skip.bytes) (fun down => same.trans down)
  exact ⟨.empty cpu.cpu cpu.protect cpu.skip.bytes pair.1,pair.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem filter_code (j : Fin 24) : c6iMetalLayout.kernelCode.contains (filterAddr j) := by
  have all : ∀ u : Fin 24, c6iMetalLayout.kernelCode.contains (filterAddr u) := by decide
  exact all j

omit [Kernel.Proofs.NetworkConfig] in
theorem user_protected (hw : valid w) (bound : UserRun.StoreBound i e a) :
    MacLog.Protected (storesAt e a) :=
  fun j _ hit => bound.excludes hit (UserRun.stable_away hw (.inl (filter_code j))).1

theorem user_history (hist : MacLog.At w e sig b k) (step : Success e sig b k)
    (frame : Frame (UserRun.Stable i) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (skip : Untouched (stores e sig b k))
    (guard : Guard w (stores e sig b) k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) : MacLog.At w e sig b (k+1) := by
  have cfgEq := step.timing.2.2.1
  have cells : ∀ u : Fin 6, c6iMetalLayout.kernelCode.contains (addr u) := by decide
  have slice : Frame (fun p => ∃ j, p = filterAddr j)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external := by
    apply frame.mono
    rintro _ ⟨j,rfl⟩
    exact .inl (filter_code j)
  have act : Action w (traceWith e sig b) (stores e sig b) k := .empty skip
  refine ⟨(congrArg (·.dma) cfgEq).trans hist.dma,(congrArg (·.mmioBase) cfgEq).trans hist.bar,
    (slice.read_slice MacLog.cfg 24 (fun j lt => ⟨⟨j,lt⟩,rfl⟩)).trans hist.config,
    ?_,fun active j => act.keep (guard.after active j)⟩
  intro j
  unfold Seen
  rw [writes.succ,select.empty.mpr (skip j),List.append_nil,frame _ (.inl (cells j))]
  exact hist.cell j

theorem Continuing.user (pre : Continuing w e sig b k) (hw : valid w)
    (hist : MacLog.At w e sig b k)
    (ret : UserRun.Retired w e sig k (traceWith e sig b k) i t)
    (bar : barEvents (traceWith e sig b k).nic.cfg (traceWith e sig b k).cpu.external = []) :
    Record w e sig b k ∧ Continuing w e sig b (k+1) := by
  have step : Success e sig b k := next_actual ⟨_,_,ret.step.retire⟩
  obtain ⟨eq,obs,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) ret.step.retire
  have fr : Frame (UserRun.Stable i) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := by
    rw [eq]
    exact UserRun.stable hw ret.writes ret.step hist.dma hist.bar
  have empty := UserRun.mmio_empty (e := e) hw bar ret.writes
  have flags : ∀ u : Fin 4, c6iMetalLayout.kernelCode.contains (flagAddr u) := by decide
  have none := (ret.stores.mac hw).bytes
  have pair := pre.advance step (by rw [obs]; exact empty) (.empty none)
    (fun down => (flag_frame fun j => fr _ (.inl (flags j))).trans down)
  exact ⟨⟨user_protected hw ret.stores,.empty none,pair.1,
    user_history hist step fr none pair.1⟩,pair.2⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
