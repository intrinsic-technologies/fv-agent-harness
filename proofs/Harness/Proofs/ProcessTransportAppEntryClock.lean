import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportAppEntryJournal
import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

abbrev WalkTarget (pc : BitVec 64) : Prop :=
  JournalTarget pc ∧ pc.toNat < 0x100004c6e

structure ClockRules [zone : SiteScope] (r : KernelRun) (k t : Nat) (visit : Nat → Slot.CPU → Prop)
    (halt : Prop) (interval : Nat → Nat → Prop) : Prop where
  join : ∀ {n l m}, interval n l → interval l m → interval n m
  walk : ∀ {n s u}, visit n s → ProtectedWalk s u → WalkTarget u.RIP →
    halt ∨ ∃ m, n ≤ m ∧ visit m u ∧ interval n m
  sample : ∀ {n i j d s x vs}, visit n s → Launch.Machine.Frame s i (d+6) vs →
    Pushed s x 0x164 (pcAt j) → CertStep s x →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) →
    pcAt j ≠ pcAt 0x27b → WalkTarget (pcAt j) →
    ProtectedOffset j → Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat →
    halt ∨ ∃ m a b u value, n < m ∧ visit m u ∧ interval n m ∧
      ClockCall s x a j ∧ Clock.Response a b value ∧
      ClockBack (physicalEnv r k t) s a b u j (d+6) vs value

variable {r : KernelRun} {k t : Nat}

theorem wireClockRules (cfg : FilterConfig) (z : Socket) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) (dispatch : Dispatches r k t) :
    ClockRules r k t (fun n s => Linked r k n t cfg z s) (WireFromTls r t)
      (fun n m => NoSend r (k+n) (k+m)) := by
  have sim : Simulates r k t :=
    fun {_ _} edge => cut.simulates view forms edge
  refine ⟨fun a b => a.join b,fun link path _ => link.walkQuiet cut sim path.walk,?_⟩
  intro n i j d s x vs link frame call enter target safe _ _ _ _
  obtain ⟨a,req⟩ := certClockCall frame call enter
  rcases link.walkQuiet cut sim req.cert with done | ⟨l,le,mid,first⟩
  · exact .inl done
  rcases mid.clockQuiet cut view dispatch req with done | ⟨q,b,value,lt,resumed,edge,resp,clock⟩
  · exact .inl done
  obtain ⟨u,back⟩ := req.resume frame edge resp target safe
  rcases resumed.walkQuiet cut sim back.cert with done | ⟨m,later,last,tail⟩
  · exact .inl done
  exact .inr ⟨m,a,b,u,value,by omega,last,(first.join clock).join tail,req.toClockCall,
    resp,back.toClockBack⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
