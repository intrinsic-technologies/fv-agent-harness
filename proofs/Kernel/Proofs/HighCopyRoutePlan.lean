import Kernel.Proofs.HighCopyRouteScheduled
import Kernel.Proofs.HighCopyRouteRx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCopy (packet_at)
open Direct.RunService (Reading Held)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {pkt : RxCompletion} {va cap : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {base b a c : PlatformState} {h k i u n : Nat} {live : List RxCompletion}

def RxReading (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState)
    (h : Nat) (pkt : RxCompletion) (live : List RxCompletion) (b : PlatformState) :
    Resume.Post :=
  fun i c => (Reading e sig base h pkt live i c ∧ Frame (Held pkt) b.cpu.external c.cpu.external) ∧
    Direct.HighCert.Backing b.cpu.external c.cpu.external

abbrev RxMarked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (b : PlatformState) (va cap : Addr) :=
  Route.HighCert.Marked (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) w e sig b
    (RxReading e sig base h pkt live b) (RxEntry pkt va cap (view b))

theorem rxMarkedPolicy (active : Reading e sig base h pkt live k b) :
    Direct.HighCert.Policy e sig
      (SlotModel.HighCert.Trace (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) w e sig)
      (RxWindow pkt cap) (RxReading e sig base h pkt live b) :=
  SlotModel.HighCert.policyBacking b.cpu.external
    (rxPolicy (w := w) (e := e) (sig := sig) (base := base) (h := h) (live := live)
      (va := va) (cap := cap) (packet_at active))

def RxVisit (pkt : RxCompletion) (va cap : Addr) (m : Ram) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i a c o => RxCheck pkt va cap m w e sig i a c o ∧ RunControl a ∧
    ∀ {boot art j}, traceWith e sig boot i = a →
      Transport.request lm art (traceWith e sig boot) j i 35 →
      va = regRdi (traceWith e sig boot j).cpu → cap = regRsi (traceWith e sig boot j).cpu →
      Transport.receiveCopy lm art (traceWith e sig boot) i
        (fun t => storesAt e (steppedWith e sig boot t)) (CoveredPrefix e sig boot)

theorem rxVisit {o : StepObs} (mark : RxMarked w e sig base h pkt live b va cap i a c o)
    (handler : KernelHandler w e sig)
    (active : Reading e sig base h pkt live k b) (tree : UserState.Tree b.cpu.external 0)
    (copy : ∀ {y}, RxEntry pkt va cap (view b) y →
      Route.HighCert.Checked w (RxWindow pkt cap) (RxJournal pkt va cap b.cpu.external) True n y
        (RxResult pkt va cap y)) :
    RxVisit pkt va cap b.cpu.external w e sig i a c o := by
  refine ⟨mark.1,mark.2.1,?_⟩
  intro boot art j atI req dest size
  by_cases eq : a.cpu.RIP = lm.rxCopyEntryPc
  · obtain ⟨⟨⟨now,held⟩,backing⟩,result⟩ := mark.2.2 eq
    have call : RxCall w e sig base h pkt live b va cap i a := ⟨now,held,backing,result⟩
    have path := call.resume (n := n) handler active tree (fun entry => (copy entry).plain)
    exact (call.atCall tree).transport tree (packet_at active) atI req dest size path (fun out => out.sp)
  · intro _ hit
    exact (eq (atI ▸ hit)).elim

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
