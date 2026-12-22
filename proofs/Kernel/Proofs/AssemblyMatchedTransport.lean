import Kernel.Proofs.AssemblyMatchedVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {d k : Nat} {poll H : Invariant}

theorem MatchedCases.step (h : MatchedCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d)
    (lo : d ≤ k) (cov : CoveredPrefix e sig b (k+1)) : GuardStep w e sig b k :=
  (h.facts hb first lo cov).1

theorem MatchedCases.boundary (h : MatchedCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d)
    (lo : d ≤ k) (cov : CoveredPrefix e sig b k) : Boundary w e sig b k := by
  by_cases next : CoveredPrefix e sig b (k+1)
  · exact (h.step hb first lo next).boundary
  have user := gap_at_user (Classical.byContradiction fun bad =>
    next (covered_succ_iff.mpr ⟨cov,bad⟩))
  rcases (h.user hb cov user).hit with ⟨p,slot,src⟩ | ⟨priv,_,_⟩
  · have chk : UserRun.Step w e sig b k (traceWith e sig b k) slot :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    exact Boundary.ofUser p src.user chk.checked.attempt
  rw [priv] at user
  contradiction

theorem MatchedCases.afterFirst (h : MatchedCases poll H)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d)
    (launch : Registry.Launch (traceWith e sig b) d)
    (lo : d ≤ k) (cov : CoveredPrefix e sig b k) : Obligation w e sig b k := by
  have funds := h.balance hb first lo cov
  have edge := h.boundary hb first lo cov
  refine ⟨fun init => launch.first.unique init ▸ launch.topology,funds.frames,funds.bytes,
    emissions funds.prior,edge.copy,?_,fun _ => edge.access,?_⟩
  · intro user
    obtain ⟨slot,u⟩ := edge.user user
    obtain ⟨_,ch⟩ := u.system.channels
    refine ⟨⟨slot,u.cpu.ready.slot.active,u.runnable,u.cpu.ready.slot.confined,u.current⟩,?_,
      ch.topology,u.system.roles.identities⟩
    intro active
    have eq : slot = 0 := Option.some.inj (u.cpu.ready.slot.active.symm.trans active)
    subst slot
    exact u.system.roles.active_service active u.runnable u.current
  intro next
  have step := h.step hb first lo next
  refine ⟨step.frameCharge,step.byteCharge,step.authority ?_,?_,step.denied,step.quiet,
    fun _ => ⟨step.stores,step.rx⟩⟩
  · exact fun t le ok => (h.step hb first (Nat.le_trans lo le) ok).down
  intro evt mem
  obtain ⟨p,j,f,post⟩ := step.bell (List.ne_nil_of_mem mem)
  exact publication post.valid post.request post.size post.quiet post.source evt mem

theorem MatchedCases.intervals (net : MatchedCases poll H)
    (hb : Booted pin w e b) : TransportIntervals w e sig b := by
  refine ⟨fun n _ path => earlyOfSafe hb (earlySafe hb) n path,
    fun _ first => RoleLoader.Budget.first hb first,?_,?_⟩
  · intro _ _ le cov first _ reg _ _
    exact net.afterFirst hb first reg le cov
  intro i j m l n up entry sp le cov first _ reg _ _ _ _ src _
  have before : i ≤ l := Nat.not_lt.mp fun lt =>
    first.2 l lt src.user.cpu.ready.slot.user.cpl
  exact net.afterFirst hb first reg (Nat.le_trans before le) cov

theorem MatchedCases.networkIsolation (net : MatchedCases poll H) :
    Kernel.Proofs.Checked.selectedNetworkTransportIsolation :=
  transportOfIntervals fun hb => net.intervals hb

end Kernel.Proofs.Direct.NetRun.DenialVisit
