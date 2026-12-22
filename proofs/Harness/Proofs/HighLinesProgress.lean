import Harness.Proofs.HighLinesTrace
import Harness.Proofs.ProcessTransportAppReadRoute
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu

structure Ordinary (A : Journal) : Prop where
  walk : ∀ {s u : Slot.CPU} {n : Nat} {z : Socket},
    A.visit n z s → CertWalk s u → SameTransport s u → A.dest u.RIP →
    A.cut n ∨ ∃ m, n ≤ m ∧ (n = m → s = u) ∧ A.visit m z u ∧ A.span n m []

def ReadTrace (A : Journal) : Prop :=
  ∀ {n z s}, A.visit n z s → A.ready z s → Secure.Point s 0x178d 11 [pcAt 0x2368] →
    gpr s 7 = Secure.inBuf → gpr s 6 = 16384 → WritableRange s Secure.inBuf 16384 →
    A.cut n ∨ ∃ m y u bs, n < m ∧ A.visit m y u ∧ (bs ≠ [] → A.ready y u) ∧ y.prior = z.prior ∧
      A.span n m [bs] ∧ AppRead.Result s u bs

def PhysicalReads : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k t : Nat} {cfg : FilterConfig},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    Main.bootKey r k ≠ none → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    GetLineTrace (cursorOnly r k t cfg) ∧ TakeTrace (cursorOnly r k t cfg)

variable {A : Journal} {r : KernelRun} {k n t m i l : Nat} {cfg : FilterConfig}
  {s u : Slot.CPU} {z : Socket} {xs ys : List Bytes}

theorem Journal.prepend (A : Journal) (a : A.span i l []) (b : A.span l m xs) :
    A.span i m xs := A.join a b (.inl (by simp))

theorem Journal.append (A : Journal) (a : A.span i l xs) (b : A.span l m []) :
    A.span i m xs := by simpa using A.join a b (.inr rfl)

theorem Ordinary.run (o : Ordinary A) (v : A.visit n z s)
    (walk : CertWalk s u) (dest : A.dest u.RIP) (same : SameTransport s u) :
    A.cut n ∨ ∃ m, n ≤ m ∧ A.visit m z u ∧ A.span n m [] ∧ (n = m → s = u) := by
  rcases o.walk v walk same dest with cut | ⟨m,le,stuck,next,span⟩
  · exact .inl cut
  exact .inr ⟨m,le,next,span,stuck⟩

theorem Visit.later (v : Visit r k n t cfg z s) (view : ViewAt r k t)
    (link : Linked r k m t cfg z u) (le : n ≤ m) (same : SameTransport s u)
    (quiet : NoSend r (k+n) (k+m)) :
    Visit r k m t cfg z u := by
  obtain ⟨peer,on⟩ := v.online
  refine ⟨⟨peer,on.preserve view link same⟩,?_⟩
  exact v.eligible.preserve le same (.ofNoSend quiet)

theorem Visit.first (v : Visit r k n t cfg z s) (h : Horizon r k t) :
    FirstUser r.state k := by
  obtain ⟨_,on⟩ := v.online
  rw [h.first]
  rcases (_root_.Harness.Proofs.ProcessCut.start r t).2 with ok | ⟨_,none⟩
  · exact ok
  · exact False.elim (none _ on.link.bound on.link.user.1)

theorem ordinary (h : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t) :
    Ordinary (cursorOnly r k t cfg) := by
  constructor
  intro s u n z v walk same _
  change Visit r k n t cfg z s at v
  obtain ⟨_,on⟩ := v.online
  suffices WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u ∧ NoSend r (k+n) (k+m) ∧ (n = m → s = u) by
    rcases this with done | ⟨m,le,link,quiet,stuck⟩
    · exact .inl done
    exact .inr ⟨m,le,stuck,v.later view link le same quiet,trivial⟩
  have start := on.link
  clear on v same
  cases walk with
  | nil => exact .inr ⟨n,Nat.le_refl _,start,.empty,fun _ => rfl⟩
  | cons edge rest =>
    have sim : Simulates r k t :=
      fun {_ _} step => h.simulates view forms step
    rcases start.stepQuiet h sim edge with done | ⟨j,lt,next,q⟩
    · exact .inl done
    rcases next.walkQuiet h sim rest with done | ⟨m,le,link,q'⟩
    · exact .inl done
    exact .inr ⟨m,by omega,link,q.join q',fun eq => False.elim (by omega)⟩

theorem readTrace {ed : JobChannel.Controller.Edition} (app : AppRead.Walk)
    (pin : PinnedRun r ed) (h : Horizon r k t) (view : ViewAt r k t)
    (tls : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none)
    (forms : ExecutesForms r t) (dispatch : Dispatches r k t) (returns : SendReturns r t) :
    ReadTrace (cursorOnly r k t cfg) := by
  intro n z s v can p ptr len space
  change Visit r k n t cfg z s at v
  obtain ⟨peer,on⟩ := v.online
  rcases app pin h (v.first h) view tls key forms dispatch returns on can p ptr len space
    with cut | ⟨m,y,q,u,bs,lt,next,eligible,resume,prior,result⟩
  · exact .inl cut
  exact .inr ⟨m,y,u,bs,lt,⟨⟨q,next⟩,eligible⟩,resume,prior,trivial,result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
