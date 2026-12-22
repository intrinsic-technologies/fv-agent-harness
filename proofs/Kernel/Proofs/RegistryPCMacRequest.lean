import Kernel.Proofs.NicAdminMacSchedule
import Kernel.Proofs.FsRecoverySliceHorizon
import Kernel.Proofs.AssemblySliceInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.NicAdmin.Mac (Continuing Record)
open Direct.Assembly.Slice (Request)
open Direct.SlotModel.FsRecovery.Slice (ready_at_cut)
open Direct.SlotModel.Schedule (change_to_user_logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i j l m : Nat} {up : Bool} {srcIP srcSP entry sp : Addr}

theorem requestPlan (hb : Booted pin w e b)
    (src : Assembly.User w e sig b i x 0)
    (init : Assembly.Slice.Launch w e sig b i x up srcIP srcSP entry sp)
    (req : Request w e sig b up i x m j)
    (pre : Continuing w e sig b (j+1)) (hist : MacLog.At w e sig b (j+1)) :
    Resume.PrefixPlan e sig (fun t a c o =>
      Assembly.Tick w e sig b t a c o ∧ MacLog.Checks w e sig b t) (j+1)
      (traceWith e sig b (j+1)) (fun t c => c.cpu.CPL = 3 ∧
        Continuing w e sig b t ∧ MacLog.At w e sig b t) := by
  apply (pre.issuedGetpid hb hist req.call.issued req.call.number).bind
  rintro k a ⟨p,mode,atK⟩
  have q := ready_at_cut src.cpu init req p
  have pick := p.queued
  have plan := change_to_user_logged (k := k) (sig := sig) (ip := entry) (sp := sp)
    hb.2.1 pick.selected pick.answer.toAtSchedule q.current q.peer.owned q.runnable
    q.peer.context q.peer.ipLow q.peer.spLow
  apply (mode.visit hb atK p plan.toPrefix).weaken
  rintro l c ⟨visit,last,atL⟩
  exact ⟨(q.finish visit).pending.active.slot.user.cpl,last,atL⟩

theorem requestChecks (hb : Booted pin w e b)
    (src : Assembly.User w e sig b i x 0)
    (init : Assembly.Slice.Launch w e sig b i x up srcIP srcSP entry sp)
    (req : Request w e sig b up i x m j)
    (pre : Continuing w e sig b (j+1)) (hist : MacLog.At w e sig b (j+1))
    (lo : j+1 ≤ l)
    (priv : ∀ t, j+1 ≤ t → t < l → (traceWith e sig b t).cpu.CPL = 0) :
    ∀ t, j+1 ≤ t → t < l → MacLog.Checks w e sig b t := by
  have plan := requestPlan hb src init req pre hist
  have checked := plan.traceThrough (b₀ := b) rfl req.call.issued.covered lo
    (fun t a d _ post => by
      have bad := (priv t a d).symm.trans post.1
      contradiction)
  exact fun t a d => (checked.2.2 t a d).2.2

theorem requestRecords (hb : Booted pin w e b)
    (src : Assembly.User w e sig b i x 0)
    (init : Assembly.Slice.Launch w e sig b i x up srcIP srcSP entry sp)
    (req : Request w e sig b up i x m j)
    (pre : Continuing w e sig b i) (hist : MacLog.At w e sig b i)
    (lo : j+1 ≤ l)
    (priv : ∀ t, j+1 ≤ t → t < l → (traceWith e sig b t).cpu.CPL = 0) :
    ∀ t, i ≤ t → t < l → Record w e sig b t := by
  obtain ⟨mode,atJ,early⟩ := pre.userSpan hb.1 hist req.call.trace.start.covered
    init.out.state req.call.trace.history
  have checks := requestChecks hb src init req mode atJ lo priv
  have atT (t : Nat) (low : j+1 ≤ t) (high : t ≤ l) : MacLog.At w e sig b t := by
    induction low with
    | refl => exact atJ
    | @step u a ih =>
      exact (checks u a high).advance hb.1 (ih (Nat.le_of_succ_le high))
  intro t a d
  rcases Nat.lt_or_ge t (j+1) with before | after
  · exact early t a before
  · exact .checked hb.1 (atT t after (Nat.le_of_lt d)) (checks t after d)

theorem selectedRecords {n : Nat} (hb : Booted pin w e b)
    (boot : Assembly.Startup RunGuardCold.FirstStop w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i)
    (pre : Continuing w e sig b i) (hist : MacLog.At w e sig b i)
    (code : Assembly.Slice.Program (traceWith e sig b i)) (lo : i ≤ n) :
    (∀ t, i ≤ t → t ≤ n → Record w e sig b t) ∨
      ∃ up m j entry sp l, Request w e sig b up i (traceWith e sig b i) m j ∧ l ≤ n ∧
        Assembly.Slice.ReturnedAt w e sig b up j (Assembly.Slice.callerPC (traceWith e sig b i))
          entry sp l (traceWith e sig b l) := by
  obtain ⟨cur,chosen,history,inv⟩ := Assembly.Slice.fromStartup hb boot first
  obtain ⟨up,_,_,entry,sp,init⟩ := Assembly.Slice.launchOfFirst chosen.2
  rcases Assembly.Slice.request chosen.1 cur init code lo with ⟨path,_⟩ | ⟨m,j,bound,req⟩
  · have early := (pre.userSpan hb.1 hist cur.covered rfl path.history).2.2
    exact .inl fun t low high => early t low (Nat.lt_succ_of_le high)
  obtain ⟨atJ,full⟩ := Assembly.Slice.userPrefix req.call.trace history inv
  obtain ⟨_,_,l,low,high,_,path,last⟩ :=
    req.window chosen.1 cur init code ⟨atJ,full⟩ bound
  rcases Nat.lt_or_eq_of_le high with lt | rfl
  · exact .inr ⟨up,m,j,entry,sp,l,req,Nat.le_of_lt_succ lt,
      last.resolve_left (Nat.ne_of_lt lt)⟩
  have steps := (path.traced (b₀ := b) rfl req.call.issued.covered).2.2
  exact .inl fun t a d => requestRecords hb chosen.1 init req pre hist low
    (fun u h k => (steps u h k).kernel) t a (Nat.lt_succ_of_le d)

end Kernel.Proofs.Registry.Wipe
