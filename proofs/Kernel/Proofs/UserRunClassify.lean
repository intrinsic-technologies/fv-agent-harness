import Kernel.Proofs.UserRunPreserve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def Destination (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16) (d : PlatformState) : Prop :=
  AtUser w sig (k+1) i d ∨ AtTrap w sig (k+1) i d ∨ ∃ n ip, Issued w e sig b k c i n ip d

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c d : PlatformState} {i : Fin 16} {t u : BusCpu}

theorem Retired.normalDestination
    (r : Retired w e sig k c i (normalExit (input e (raiseSignal (sig k) c)) t))
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : AtUser w sig k i c)
    (out : UserInstr.PathExit i (fetchInput (input e (raiseSignal (sig k) c))) (.ok ()) t) :
    let a := raiseSignal (sig k) c
    Destination w e sig b k c i (complete e a (normalExit (input e a) t)).1 := by
  have post := out.2.1 rfl
  have ok := out.1.1
  cases ok with
  | ok effect _ _ cs ctrl =>
    rcases effect.control with user | ⟨kernel,_⟩
    · exact .inl (r.user (at_prefix p) src post ctrl user (cs user) (out.1.2 trivial user))
    cases post.kernel kernel with
    | syscall n ip cpu _ _ =>
      subst t
      exact .inr (.inr ⟨n,ip,Retired.issued (n := n) (ip := ip) r p src⟩)
    | int1 n ip cpu =>
      subst t
      exact .inr (.inl (Retired.arrivedInt1 (n := n) (ip := ip) r (at_prefix p) src ctrl))

theorem CanFetch.destination (pass : CanFetch e (raiseSignal (sig k) c))
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : AtUser w sig k i c)
    (decode : @UserInstr.PathReplay (bindAt e (raiseSignal (sig k) c)) i
      (fetchInput (input e (raiseSignal (sig k) c))))
    (r : Retired w e sig k c i u) :
    Destination w e sig b k c i (complete e (raiseSignal (sig k) c) u).1 := by
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  have h := src.ready.toSource.raise (sig k)
  obtain ⟨_,t,f,post⟩ := pathFetched decode
  have exit := f.post.1
  cases exit with
  | gap tag =>
    have first := pass.actual
    exact (RunSecurity.noGap r.step (raw_gap h.slot.user.cpl h.slot.user.cs tag
      (step_external first.1 first.2 f.run))).elim
  | ok _ _ _ _ _ =>
    have eq := RunSecurity.bus_unique r.step (fetch_normal pass f).2
    subst u
    exact r.normalDestination p src post
  | fault _ _ _ _ stack _ _ _ _ _ ctrl =>
    have thrown := pass.raised h p.boot.2.1 f
    obtain ⟨_,ret,trap,_⟩ := thrown.arrived (at_prefix p) src (post.2.2 trivial) ctrl stack
    rw [RunSecurity.bus_unique r.step ret.step]
    exact .inr (.inl trap)

theorem Retired.destination (r : Retired w e sig k c i t)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : AtUser w sig k i c)
    (decode : CanFetch e (raiseSignal (sig k) c) →
      @UserInstr.PathReplay (bindAt e (raiseSignal (sig k) c)) i
        (fetchInput (input e (raiseSignal (sig k) c))))
    (free : t.Event_Blocked.NMI_BLOCKED = false) :
    Destination w e sig b k c i (complete e (raiseSignal (sig k) c) t).1 := by
  have h := src.ready.toSource.raise (sig k)
  rcases h.start p.boot.2.1 with take | pass | debug | ⟨gap,_⟩
  · have entry := h.delivered p.boot.2.1 take
    rw [RunSecurity.bus_unique r.step entry.step] at free
    change true = false at free
    contradiction
  · exact pass.destination p src (decode pass) r
  · obtain ⟨_,ret,trap,_⟩ := debug.arrived src (at_prefix p)
    rw [RunSecurity.bus_unique r.step ret.step]
    exact .inr (.inl trap)
  · exact (RunSecurity.noGap r.step gap).elim

end Kernel.Proofs.Direct.UserRun
