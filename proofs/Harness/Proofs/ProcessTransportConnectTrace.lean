import Harness.Proofs.ProcessScrubClean
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceRandom
import Harness.Proofs.ProcessTransportPollTraceSpec
import Harness.Proofs.ProcessTransportSendTraceSpec
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessServiceCallsClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall CertQuiet ServiceQuiet
  protectedCleanThrough serviceCleanThrough)
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

abbrev During (r : KernelRun) (k t i j : Nat) :=
  ServiceTrace.During (Regular r k t) i j

abbrev Cut (r : KernelRun) (k t i : Nat) :=
  During r k t i t ∧ ¬ AtCall r t

structure Here (r : KernelRun) (k t start i : Nat) (cfg : FilterConfig)
    (z : Socket) (s : Slot.CPU) : Prop extends Boundary r i s where
  lo : k ≤ i
  bound : i ≤ t
  reach : Reach cfg z
  prior : During r k t start i
  since : start ≤ i
  clean : CleanLow r start i

variable {r : KernelRun} {k t start i j o : Nat} {s u a : Slot.CPU}
  {cfg : FilterConfig} {z y : Socket}

theorem Here.beginAt (lo : k ≤ i) (hi : i ≤ t) (b : Boundary r i s)
    (reach : Reach cfg z) : Here r k t i i cfg z s :=
  ⟨b,lo,hi,reach,(fun _ l h => False.elim (by omega)),Nat.le_refl _,fun _ l h => False.elim (by omega)⟩

theorem Here.model (h : Here r k t start i cfg z s) (reach : Reach cfg y) :
    Here r k t start i cfg y s := ⟨h.toBoundary,h.lo,h.bound,reach,h.prior,h.since,h.clean⟩

theorem Here.extend (h : Here r k t start i cfg z s) (tail : During r k t i j) :
    During r k t start j := by
  intro l left right
  rcases Nat.lt_or_ge l i with lt | le
  · exact h.prior l left lt
  · exact tail l le right

theorem Here.stop (h : Here r k t start i cfg z s) (tail : Cut r k t i) :
    Cut r k t start := ⟨h.extend tail.1,tail.2⟩

theorem Here.stopLow (h : Here r k t start i cfg z s) (tail : LowCut r k t i) :
    LowCut r k t start :=
  ⟨h.stop tail.1,h.clean.low.join tail.2⟩

theorem Here.next (h : Here r k t start i cfg z s) (lo : i ≤ j) (hi : j ≤ t)
    (tail : During r k t i j) (after : Boundary r j u) (reach : Reach cfg y)
    (clean : CleanLow r i j) :
    Here r k t start j cfg y u :=
  ⟨after,Nat.le_trans h.lo lo,hi,reach,h.extend tail,Nat.le_trans h.since lo,h.clean.join clean⟩

theorem Here.backed (link : Here r k t start i cfg z s)
    (run : ServiceTrace.Run r k t) : Slot.Backed s.external.ram := by
  have lo := link.lo
  have hi := link.bound
  have live := run.view.backed 0 i lo (by omega) link.user
  intro x valid
  have h := link.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans h
  have ok := live _ (Kernel.Spec.PageTable.userByteAddress_in_slot (link.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

theorem Here.walk (h : Here r k t start i cfg z s) (run : ServiceTrace.Run r k t)
    (walk : CertQuiet) (path : ProtectedWalk s u) (ip : u.RIP = pcAt o)
    (low : o < 0x4c6e := by decide) :
    LowCut r k t start ∨ ∃ j, i ≤ j ∧ Here r k t start j cfg z u := by
  rcases protectedCleanThrough ServiceTrace.advanceThrough walk run.horizon run.view run.forms
      path h.lo h.bound h.toBoundary
      (fun {_} b => TlsEntrySp.Observation.offset b ip low) with done | ⟨l,il,lt,tail,after⟩
  · exact .inl (h.stopLow ⟨⟨fun j a b => (done.1 j a b).1,done.2⟩,
      fun j a b user => ((done.1 j a b).2 user).1⟩)
  exact .inr ⟨l,il,h.next il lt (fun j a b => (tail j a b).1) after h.reach
    (fun j a b => (tail j a b).2)⟩

theorem Here.service (h : Here r k t start i cfg z s) (run : ServiceTrace.Run r k t)
    (go : ServiceQuiet) (step : ServiceStep s u) (write : ProtectedWrite s u)
    (src : s.RIP.toNat < 0x100004c6e) (miss : s.RIP ≠ pcAt 0x90) (ip : u.RIP = pcAt o)
    (dst : ProtectedOffset o := by decide) (low : o < 0x4c6e := by decide) :
    LowCut r k t start ∨ ∃ j, i < j ∧ Here r k t start j cfg z u := by
  have target : ProtectedTarget u := by
    unfold ProtectedTarget
    rw [ip]
    exact ⟨dst.1,dst.2.1,fun eq => False.elim (dst.2.2 eq)⟩
  rcases serviceCleanThrough ServiceTrace.advanceThrough go run.horizon run.view run.forms
      step target write src miss h.lo h.bound h.toBoundary
      (fun {_} b => TlsEntrySp.Observation.offset b ip low) with done | ⟨l,il,lt,tail,ord,after⟩
  · exact .inl (h.stopLow ⟨⟨fun j a b => (done.1 j a b).1,done.2⟩,
      fun j a b user => ((done.1 j a b).2 user).1⟩)
  exact .inr ⟨l,ord,h.next il lt (fun j a b => (tail j a b).1) after h.reach
    (fun j a b => (tail j a b).2)⟩

theorem Here.random {d : Nat} {vs : List Word}
    (h : Here r k t start i cfg z a) (dispatch : ServiceTrace.Dispatch)
    (run : ServiceTrace.Run r k t) (req : RandomRequest s a d vs)
    (high : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) :
    LowCut r k t start ∨ ∃ j b u, i < j ∧ Here r k t start j cfg z b ∧
      RandomBack (physicalEnv r k t) s a b u d vs ∧ ProtectedWalk b u := by
  rcases req.traceUntilReturn dispatch run high h.lo h.bound h.toBoundary with
    done | ⟨l,il,lt,tail,ord,b,v,after,back,path,clean⟩
  · exact .inl (h.stopLow done)
  exact .inr ⟨l,b,v,ord,h.next il lt tail after h.reach clean,back,path⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
