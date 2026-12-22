import Kernel.Proofs.ProcessOutReleaseLiveSweep
import Kernel.Proofs.ProcessOutReleasePeers
import Kernel.Proofs.ProcessOutRemoveSurvive
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Release.Live
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen)
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.FsRecovery.Close (ReleaseP)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

omit [Kernel.Proofs.NetworkConfig] in
theorem ofIntact (raw : InodePutIntact) (q : Sample) : Put := by
  intro x i words s dest hi hw inv st low pc sp arg ret
  have cert := raw hi hw inv st low pc sp arg ret
  obtain ⟨y,hy,_⟩ := terminal cert q
  apply cert.mono
  rintro p (hp | ⟨u,must,hp⟩)
  · exact .inl (.inl (.inl hp))
  have live := must y hy
  rw [hy.2] at live
  apply PutKeptIntact.surviving hi u.isLt st (bp := x.regs[5])
  · exact Or.imp_left (fun root => by rw [root]; rfl) live
  · rcases hp with h | h <;> unfold Window at h ⊢ <;> omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {j n l t num : Nat} {ip : Addr} {i : Fin 16}

def Finish (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (t : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ m d, j < m ∧ m ≤ t ∧ s m = d ∧
    Assembly.Slice.AnswerStop w e sig b j i m d ∧ Along s (j+1) m ∧
    ∀ v, v ≠ i → Frame (ProcessSwitch.IssueBytes v) (s j).cpu.external d.cpu.external

def Before (s : TraceStates) (j l : Nat) : Prop :=
  ∀ k, j ≤ k → k < l →
    Frame (fun p => FsRun.Metadata p ∨ c6iMetalLayout.ramfsPool.contains p)
      (s k).cpu.external (s (k+1)).cpu.external

theorem dispatch (route : Route) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = num) (small : num < 34)
    (lt : j < t) (user : (traceWith e sig b t).cpu.CPL = 3)
    (handler : ∀ {l c}, j < l → l ≤ t → traceWith e sig b l = c → CoveredPrefix e sig b l →
      Before (traceWith e sig b) (j+1) l →
      Routed w e sig b j i ip num l c → Finish w e sig b j i t) :
    Finish w e sig b j i t := by
  obtain ⟨k,y,path,hi,out⟩ := KeyHandoff.before_user (route call nr small)
    rfl ent.here.covered (fun h => h.1.2.1) lt user
  obtain ⟨cov,actual,ticks⟩ := path.traced rfl ent.here.covered
  refine handler (SlotModel.FaultDispatch.RolesCut.span_le path) hi actual cov ?_ out
  obtain ⟨_,_,pre,src,hist,_⟩ := out
  have pid := pre.trans (hist.map (Q := PidStep w e sig) fun _ _ _ _ _ h => .inr h)
  have steps := (pid.traced rfl ent.here.covered).2.2
  rintro r lo upper p (metadata | pool)
  · exact (ticks r lo upper).2 p metadata
  · exact dispatchPool src.selected.ready.world (steps r lo upper).dispatch p pool

theorem follow {x : View} {Q : View → Prop} {cost : Nat} {U : Fin 4 → Prop}
    (raw : InodePutIntact) (call : IssuedCall w e sig b j i n ip)
    (lt : j < l) (le : l ≤ t) (actual : traceWith e sig b l = c)
    (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b t).cpu.CPL = 3)
    (before : Before (traceWith e sig b) (j+1) l)
    (sel : SlotModel.Selected w e i c)
    (cert : Cert (Widen (ReleaseP U)) Avoid.OtherSite (cost + 14) x Q)
    (mt : Matches x (view c))
    (unique : ∀ {z r}, Q z → Q r → z.ram = r.ram)
    (stop : ∀ {m d}, j+1+1 ≤ m → Span e sig (Avoid.Step (ReleaseP U) w e sig) l c m d →
      SlotModel.Ready w e d → SlotModel.KernelState d → SlotModel.Kept c d →
      SlotModel.DataKept c d → ∀ z, Q z → Matches z (view d) →
      Assembly.Slice.AnswerStop w e sig b j i m d ∧
      ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
        (traceWith e sig b j).cpu.external d.cpu.external) :
    Finish w e sig b j i t := by
  let P := Kept (Widen (ReleaseP U)) Q
  have inp (p : Addr) (hp : P p) : Inputs p := by
    rcases hp with hp | ⟨_,_,hp⟩
    · exact Widen.input (fun _ h => ReleaseP.input h) p hp
    · exact inodeInput (area hp)
  let q : Sample := ⟨c.cpu.oracle,0⟩
  have plan := Avoid.followOther (i := l) (sig := sig) inp (SlotModel.kernelHandler call.env)
    sel.ready sel.kernel (cert (ofIntact raw q) q) mt
  obtain ⟨m,d,path,hi,_,lo,rd,kd,kp,dk,_,z,result,mz⟩ :=
    KeyHandoff.before_user plan.history.toPrefix actual cov (fun h => h.1.1.kernel.priv.1) le user
  have span : Span e sig (Avoid.Step (ReleaseP U) w e sig) l c m d := by
    apply path.map
    intro _ _ _ _ _ hit
    obtain ⟨⟨log,skip⟩,_⟩ := hit
    exact ⟨log.mono fun _ hp => .inl (.inl hp),skip⟩
  obtain ⟨_,atM,ticks⟩ := path.traced actual cov
  obtain ⟨answer,held⟩ := stop (by omega) span rd kd kp dk z result mz
  refine ⟨m,d,by omega,hi,atM,answer,?_,fun v ne =>
    (held v ne).mono fun _ hp => ProcessSwitch.IssueBytes.held hp⟩
  intro u live k lower upper
  rw [atM,generation_read,size_read] at live
  have endLive : Needed d.cpu.external u := by
    rcases live with root | gen | len
    · exact .inl root
    · exact .inr (.inl gen)
    exact .inr (.inr (fun zero => by rw [zero] at len; exact (by decide : ¬ 0 < (0#64).toNat) len))
  have required : ∀ y, Q y → Needed y.ram u := by
    intro y hy
    rw [unique hy result]
    exact needed (mz.mem.mono fun _ hp => inodeInput (area hp)) endLive
  by_cases early : k < l
  · refine (before k lower early).mono ?_
    rintro p (hp | hp)
    · have table := area hp
      exact .inl (.inr ⟨table.1,by unfold Window at table; omega⟩)
    · exact .inr hp
  have hit := ticks k (by omega) upper
  rintro p (hp | hp)
  · exact hit.1.1.frame p (.inr ⟨u,required,hp⟩)
  · exact PutKeptIntact.poolStep sel.ready.world hit p hp

end Kernel.Proofs.Direct.ProcessOutside.Release.Live
