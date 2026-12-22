import Harness.Proofs.ProcessTransportBioTraceEnqueue
import Harness.Proofs.ProcessTransportBioTraceBranches
import Harness.Proofs.ProcessTransportBioTraceCall

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure TraceInputs : Prop where
  helper : ServiceTrace.AdvanceThrough ∧ CertQuiet
  save : StablePush
  copy : StableCopyCallApart
  stores : ProtectedPacketStores
  push : TracePushOnline
  poll : TracePollOnlineAbove

variable {r : KernelRun} {k a i j t cut used : Nat} {cfg : FilterConfig}
    {root s u : Slot.CPU} {z y : Socket} {peer : Peer} {bs rest : Bytes}
    {vs : List Word} {ptr : Word}

def TraceLater (r : KernelRun) (k a i t : Nat) (cfg : FilterConfig) (z : Socket)
    (root : Slot.CPU) (cut : Nat) (ptr : Word) (bs rest : Bytes) (vs : List Word) : Prop :=
  TraceCut r k a t ∨ ∃ l u y peer used, i ≤ l ∧ TraceAt r k a l t cut u ∧ SameOffer z y ∧
    (Ended root u cfg y peer cut ptr bs rest used ∨
      (i < l ∧ Checking root u cfg y peer cut ptr bs rest used 36 vs 0xca6))

theorem TraceLater.earlier (h : TraceLater r k a j t cfg z root cut ptr bs rest vs)
    (ij : i ≤ j) : TraceLater r k a i t cfg z root cut ptr bs rest vs := by
  rcases h with done | ⟨l,v,z',p,n,le,atL,same,exit|⟨lt,loop⟩⟩
  · exact .inl done
  · exact .inr ⟨l,v,z',p,n,Nat.le_trans ij le,atL,same,.inl exit⟩
  · exact .inr ⟨l,v,z',p,n,Nat.le_trans ij le,atL,same,.inr ⟨Nat.lt_of_le_of_lt ij lt,loop⟩⟩

private theorem afterNested (h : TraceAt r k a j t cut s) (lt : i < j)
    (run : ServiceTrace.Run r k t) (inputs : TraceInputs) (same : SameOffer z y)
    (top : stackTop root = pcAt 0x166c) (walk : SenderWalk 0 s u)
    (away : s.RIP ≠ pcAt ServiceSite.post)
    (result : Ended root u cfg y peer cut ptr bs rest used ∨
      Checking root u cfg y peer cut ptr bs rest used 36 vs 0xca6) :
    TraceLater r k a i t cfg z root cut ptr bs rest vs := by
  have low : u.RIP.toNat < 0x100004c6e := by
    rcases result with exit|more
    · rw [exit.out.rip,top]; decide
    · rw [more.work.here.ip]; decide
  rcases h.walk run inputs.helper (walk.mono (Nat.zero_le _)) away (fun dest => TlsEntrySp.Observation.low dest low) with done | ⟨l,le,next⟩
  · exact .inl done
  have later := Nat.lt_of_lt_of_le lt le
  exact .inr ⟨l,u,y,peer,used,Nat.le_of_lt later,next,same,
    result.imp_right (fun check => ⟨later,check⟩)⟩

theorem Head.traceIteration (h : Head root s cfg z peer cut ptr bs rest used 36 vs)
    (run : ServiceTrace.Run r k t) (inputs : TraceInputs) (here : TraceAt r k a i t cut s)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    TraceLater r k a i t cfg z root cut ptr bs rest vs := by
  obtain ⟨b,w,before⟩ := h.protectEnqueue (k := 34) inputs.copy inputs.stores room
  rcases here.walk run inputs.helper w (by rw [h.work.here.ip]; decide)
      (fun dest => TlsEntrySp.Observation.offset dest before.work.here.ip) with done | ⟨l,le,atStore⟩
  · exact .inl done
  rcases before.trace run inputs.helper inputs.save inputs.push atStore room with
    done | ⟨m,u,y,p,lt,next,same,resume⟩
  · exact .inl done
  obtain ⟨v,leave,result⟩ := before.protectResume resume
  exact afterNested next (Nat.lt_of_le_of_lt le lt) run inputs
    ((SameOffer.copy z _).trans same) h.work.top leave (by rw [resume.pos.ip]; decide) result

theorem Checking.traceIteration (h : Checking root s cfg z peer cut ptr bs rest used 36 vs 0xca6)
    (run : ServiceTrace.Run r k t) (inputs : TraceInputs) (here : TraceAt r k a i t cut s)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    TraceLater r k a i t cfg z root cut ptr bs rest vs := by
  obtain ⟨b,w,choice⟩ := h.protectBranch
  have low : b.RIP.toNat < 0x100004c6e := by
    rcases choice with ⟨_,full⟩ | ⟨_,more⟩ | exit
    · rw [full.work.here.ip]; decide
    · rw [more.work.here.ip]; decide
    · rw [exit.out.rip,h.work.top]; decide
  rcases here.walk run inputs.helper (w.mono (Nat.zero_le _)) (by rw [h.work.here.ip]; decide)
      (fun dest => TlsEntrySp.Observation.low dest low) with done | ⟨l,le,branch⟩
  · exact .inl done
  rcases choice with ⟨_,full⟩ | ⟨_,more⟩ | exit
  · rcases full.tracePoll run inputs.helper inputs.save inputs.poll branch room with
      done | ⟨m,u,y,p,lt,next,same,resume⟩
    · exact .inl done
    obtain ⟨v,leave,result⟩ := full.protectResume resume
    exact afterNested next (Nat.lt_of_le_of_lt le lt) run inputs same h.work.top leave
      (by rw [resume.pos.ip]; decide) result
  · exact (more.traceIteration run inputs branch room).earlier le
  · exact .inr ⟨l,b,z,peer,used,le,branch,.refl _,.inl exit⟩

def TraceThrough (r : KernelRun) (k a i t : Nat) (cfg : FilterConfig) (z : Socket)
    (root : Slot.CPU) (cut : Nat) (ptr : Word) (bs rest : Bytes) : Prop :=
  TraceCut r k a t ∨ ∃ l u y peer used, i ≤ l ∧ TraceAt r k a l t cut u ∧ SameOffer z y ∧
    Ended root u cfg y peer cut ptr bs rest used

theorem TraceLater.through (first : TraceLater r k a i t cfg z root cut ptr bs rest vs)
    (run : ServiceTrace.Run r k t) (inputs : TraceInputs)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr root).toNat) :
    TraceThrough r k a i t cfg z root cut ptr bs rest := by
  suffices go : ∀ fuel m y, t ≤ m+fuel → i ≤ m → SameOffer z y →
      TraceLater r k a m t cfg y root cut ptr bs rest vs →
      TraceThrough r k a i t cfg z root cut ptr bs rest from
    go t i z (by omega) (Nat.le_refl _) (.refl _) first
  intro fuel
  induction fuel with
  | zero =>
    intro m y bound le same later
    rcases later with done | ⟨l,u,x,p,n,ml,next,more,exit|⟨lt,_⟩⟩
    · exact .inl done
    · exact .inr ⟨l,u,x,p,n,Nat.le_trans le ml,next,same.trans more,exit⟩
    · have := next.bound
      omega
  | succ fuel ih =>
    intro m y bound le same later
    rcases later with done | ⟨l,u,x,p,n,ml,next,more,exit|⟨lt,check⟩⟩
    · exact .inl done
    · exact .inr ⟨l,u,x,p,n,Nat.le_trans le ml,next,same.trans more,exit⟩
    · exact ih l x (by omega) (Nat.le_trans le ml) (same.trans more)
        (check.traceIteration run inputs next room)

theorem Sending.traceThrough (h : Bio.Sending s cfg z peer cut ptr bs rest 0)
    (frame : Launch.Machine.Frame s 0xc22 43 (pcAt 0x166c :: vs))
    (below : (stackPtr s).toNat ≤ cut) (pointer : gpr s 7 = ptr)
    (len : (gpr s 6).toNat = bs.length)
    (run : ServiceTrace.Run r k t) (inputs : TraceInputs) (here : TraceAt r k a i t cut s)
    (room : Launch.Machine.srcEnd + 344 ≤ (stackPtr s).toNat) :
    TraceThrough r k a i t cfg z s cut ptr bs rest := by
  obtain ⟨b,w,result⟩ := h.protectStart (n := 36) frame below pointer len inputs.save room
  have low : b.RIP.toNat < 0x100004c6e := by
    rcases result with exit | head
    · rw [exit.out.rip,frame.bank.top]; decide
    · rw [head.work.here.ip]; decide
  rcases here.walk run inputs.helper w (by rw [frame.rip]; decide)
      (fun dest => TlsEntrySp.Observation.low dest low) with done | ⟨l,le,next⟩
  · exact .inl done
  rcases result with exit | head
  · exact .inr ⟨l,b,z,peer,0,le,next,.refl _,exit.ended⟩
  · exact ((head.traceIteration run inputs next room).earlier le).through run inputs room

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
